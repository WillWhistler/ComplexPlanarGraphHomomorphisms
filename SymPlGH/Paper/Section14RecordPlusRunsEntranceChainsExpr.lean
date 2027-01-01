module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshOpt
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceOccTrace
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# The chains of occurrences of a written content, step by step (Lemma 14.40, (R3))

For a node `Q` of the program of the expansion and an expression `c` with the ports `W` at its target, three
properties of the occurrences of `Q` in `c` are carried through the steps that write the contents of the entrance:
`ChTgt c W Q`, every occurrence of `Q` is chained in `c` to an occurrence at the target (`FreshRep` with nothing
inherited); `ChOne c Q`, any two occurrences of `Q` are chained in `c`; `ChNone c Q`, `Q` has no occurrence in `c`.

* A local tensor with its legs has no occurrence; a cup has all its occurrences at its target.
* A juxtaposition keeps `ChTgt` (`chTgt_tensor`), and keeps `ChOne` of a factor when the other has no occurrence.
* A rotation keeps `ChTgt` (`chTgt_rot`), and keeps `ChOne` when `Q` occurs in none of the rotated ports.
* A closing keeps `ChTgt` when `Q` occurs neither in the closed ports nor in the bend (`chTgt_close`); it gives
  `ChOne` when `Q` occurs at no kept port and every occurrence at the target in the closed ports, and every
  occurrence in the bend, is chained to one occurrence (`chOne_close`). An occurrence at a kept port of the target
  is chained, through the identities of the closing, to the target of the closing (`close_kept_step`); an
  occurrence at a closed port meets the bend (`close_cap_first`, `close_cap_second`).
* A closing of a juxtaposition `x ⊗ ∪` at the junction keeps `ChTgt` (`chTgt_closeCup`): the second half of the cup
  stays at the target, and the bend meets the first half.

The leaves of the contents lie on ports of nodes of a given set (`LeavesInN`); an occurrence of a flattened node then
lies in the port of a node of the set (`LeavesInN.occ`), and in a program of leaves and duals two occurrences at one
leaf are the same (`LeavesInN.occ_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## The three properties -/

variable (Cat ws) in
/-- **Every occurrence of `Q` chained to the target** of `c`, whose ports are `W`. -/
def ChTgt (c : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) : Prop :=
  FreshRep (Cat := Cat) (ws := ws) c (fun _ => False) W Q

variable (Cat ws) in
/-- **Any two occurrences of `Q` in `c` chained.** -/
def ChOne (c : CExpr P.R.signature) (Q : ℕ) : Prop :=
  ∀ B B', OccAtO Cat ws c 0 Q B → OccAtO Cat ws c 0 Q B' → ChainO Cat ws c 0 Q B B'

variable (Cat ws) in
/-- **No occurrence of `Q` in `c`.** -/
def ChNone (c : CExpr P.R.signature) (Q : ℕ) : Prop := ∀ B, ¬ OccAtO Cat ws c 0 Q B

theorem ChNone.tgt {c : CExpr P.R.signature} {Q : ℕ} (h : ChNone Cat ws c Q) (W : List (ℕ × Bool)) :
    ChTgt Cat ws c W Q := fun B hB => absurd hB (h B)

theorem ChNone.one {c : CExpr P.R.signature} {Q : ℕ} (h : ChNone Cat ws c Q) : ChOne Cat ws c Q :=
  fun B _ hB => absurd hB (h B)

theorem chTgt_iff_freshRep {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {Inh : OccBlock → Prop}
    (h : FreshRep (Cat := Cat) (ws := ws) c Inh W Q) (hI : ∀ B, ¬ Inh B) : ChTgt Cat ws c W Q :=
  h.mono fun B hB => hI B hB

/-- An occurrence read from the leaf `o` is one read from `0`, moved. -/
theorem occAtO_shift_back {c : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws c o Q B) :
    ∃ B₀, OccAtO Cat ws c 0 Q B₀ ∧ B = shiftB o B₀ := by
  have hle : o ≤ B.leaf := by
    obtain ⟨e, he, h1, -⟩ := h
    have := (leavesFrom_range c o e he).1
    rw [h1] at this; exact this
  refine ⟨⟨B.leaf - o, B.port, B.off, B.rev⟩, (OccAtO.offset_iff c o Q _).mp ?_, ?_⟩
  · show OccAtO Cat ws c o Q ⟨B.leaf - o + o, B.port, B.off, B.rev⟩
    rw [Nat.sub_add_cancel hle]; exact h
  · show B = ⟨B.leaf - o + o, B.port, B.off, B.rev⟩
    rw [Nat.sub_add_cancel hle]

/-! ## Juxtapositions -/

theorem chTgt_tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (h₁ : ChTgt Cat ws f W₁ Q) (h₂ : ChTgt Cat ws g W₂ Q) : ChTgt Cat ws (.tensor f g) (W₁ ++ W₂) Q :=
  chTgt_iff_freshRep (FreshRep.tensor hl h₁ h₂) (by
    rintro B (h | ⟨_, h, _⟩) <;> exact h)

theorem chNone_tensor {f g : CExpr P.R.signature} {Q : ℕ} (h₁ : ChNone Cat ws f Q) (h₂ : ChNone Cat ws g Q) :
    ChNone Cat ws (.tensor f g) Q := by
  intro B hB
  rcases hB.of_tensor with h | h
  · exact h₁ B h
  · rw [Nat.zero_add] at h
    obtain ⟨B₀, h0, -⟩ := occAtO_shift_back h
    exact h₂ B₀ h0

theorem chOne_tensor_left {f g : CExpr P.R.signature} {Q : ℕ} (h₁ : ChOne Cat ws f Q) (h₂ : ChNone Cat ws g Q) :
    ChOne Cat ws (.tensor f g) Q := by
  have only : ∀ B, OccAtO Cat ws (.tensor f g) 0 Q B → OccAtO Cat ws f 0 Q B := by
    intro B hB
    rcases hB.of_tensor with h | h
    · exact h
    · rw [Nat.zero_add] at h
      obtain ⟨B₀, h0, -⟩ := occAtO_shift_back h
      exact absurd h0 (h₂ B₀)
  intro B B' hB hB'
  exact (h₁ B B' (only B hB) (only B' hB')).tensor_left

theorem chOne_tensor_right {f g : CExpr P.R.signature} {Q : ℕ} (h₁ : ChNone Cat ws f Q) (h₂ : ChOne Cat ws g Q) :
    ChOne Cat ws (.tensor f g) Q := by
  have only : ∀ B, OccAtO Cat ws (.tensor f g) 0 Q B →
      ∃ B₀, OccAtO Cat ws g 0 Q B₀ ∧ B = shiftB (leafCount f) B₀ := by
    intro B hB
    rcases hB.of_tensor with h | h
    · exact absurd h (h₁ B)
    · rw [Nat.zero_add] at h
      exact occAtO_shift_back h
  intro B B' hB hB'
  obtain ⟨B₀, h0, rfl⟩ := only B hB
  obtain ⟨B₀', h0', rfl⟩ := only B' hB'
  exact ChainO.tensor_right (by rw [Nat.zero_add]; exact ChainO.offset (h₂ B₀ B₀' h0 h0'))

/-! ## Cups and local tensors -/

/-- The occurrences of a cup stand at the first half of its target. -/
theorem cup_tgt_first {w : ℕ × Bool} {Q : ℕ} {B : OccBlock} (hB : OccAtO Cat ws (.cup w) 0 Q B) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.cup w) [w, dualP w] Q B [] w [dualP w] (B.off, B.rev) := by
  obtain ⟨-, hk, hbl⟩ := occAtO_single (Cat := Cat) (ws := ws) (d := .cup w) rfl hB
  have hlen : (lts 0 (Cat.plen ws w)).length = Cat.plen ws w := length_lts 0 _
  refine ⟨rfl, hk, hB, fun p hp' => ?_⟩
  have hlt := runOccPos_lt Cat ws Q hk hp'
  rw [show Cat.pLen ws ([] : List (ℕ × Bool)) = 0 from rfl, Nat.zero_add, tgtL_cup, hbl,
    List.getElem?_append_left (by rw [hlen]; exact hlt), lts_getElem?, if_pos hlt]

/-- The occurrences of a cup stand, read backwards, at the second half of its target. -/
theorem cup_tgt_second {w : ℕ × Bool} {Q : ℕ} {B : OccBlock} (hB : OccAtO Cat ws (.cup w) 0 Q B) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.cup w) [w, dualP w] Q B [w] (dualP w) []
      (Cat.flipK ws Q w (B.off, B.rev)) := by
  obtain ⟨-, hk, hbl⟩ := occAtO_single (Cat := Cat) (ws := ws) (d := .cup w) rfl hB
  have hle := occ_le Cat ws hk
  set m := Cat.plen ws w
  have hlen : (lts 0 m).length = m := length_lts 0 _
  have hk' := flipK_mem Cat ws hk
  refine ⟨rfl, hk', hB, fun p hp' => ?_⟩
  have hlt := runOccPos_lt Cat ws Q hk' hp'
  rw [plen_dualP] at hlt
  rw [tgtL_cup, hbl, pLen_single, List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
    lts_rev_getElem?, if_pos hlt]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  simp only [PlusCatalogue.occPos, PlusCatalogue.flipK] at hlt ⊢
  cases hb : B.rev <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
    omega

/-- **A cup has all its occurrences at its target.** -/
theorem chTgt_cup (w : ℕ × Bool) (Q : ℕ) : ChTgt Cat ws (.cup w) [w, dualP w] Q :=
  fun B hB => .inr ⟨[], w, [dualP w], (B.off, B.rev), B, cup_tgt_first hB, Relation.EqvGen.refl _⟩

/-! ## Rotations -/

theorem chTgt_rot {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C)
    (h : ChTgt Cat ws x (Y ++ C) Q) : ChTgt Cat ws (Cat.rotE ws x Y C) (C ++ Y) Q :=
  chTgt_iff_freshRep (FreshRep.rotE hQ hsrc hm h) (by rintro B ⟨_, h, _⟩; exact h)

/-- A leaf on one port without occurrences of `Q` carries none. -/
theorem noOcc_leaf {d : CExpr P.R.signature} {o Q : ℕ} {w : ℕ × Bool} (hl : leavesFrom d o = [(o, d)])
    (hp : leafPorts (Cat.plusProgram ws) d = [(0, w)]) (hw : portOccs (Cat.plusProgram ws) Q w = [])
    (B : OccBlock) : ¬ OccAtO Cat ws d o Q B := by
  intro h
  obtain ⟨hk, -⟩ := OccAtO.of_leaf hl hp h
  rw [hw] at hk; simp at hk

theorem noOcc_idPorts {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {ps : List (ℕ × Bool)}
    (hps : ∀ w ∈ ps, portOccs (Cat.plusProgram ws) Q w = []) (o : ℕ) (B : OccBlock) :
    ¬ OccAtO Cat ws (Cat.idPorts ws ps) o Q B := by
  intro h
  obtain ⟨i, R, hR, hk, -⟩ := idPorts_blocks hQ ps o B h
  have hmem : R.2.1 ∈ ps := by
    have := runs_port (idRuns_ports ps o) hR
    exact List.mem_of_getElem? this
  rw [hps _ hmem] at hk; simp at hk

/-- **A rotation by one port keeps all occurrences of `Q` on one chain** when `Q` occurs in none of its ports. -/
theorem chOne_rot1 {x : CExpr P.R.signature} {y : ℕ × Bool} {C : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q)
    (hy : ∀ b, portOccs (Cat.plusProgram ws) Q (y.1, b) = [])
    (hC : ∀ w ∈ C, portOccs (Cat.plusProgram ws) Q w = [])
    (h : ChOne Cat ws x Q) : ChOne Cat ws (Cat.rotE ws x [y] C) Q := by
  have hy0 : portOccs (Cat.plusProgram ws) Q y = [] := by rw [show y = (y.1, y.2) from rfl]; exact hy y.2
  have hyd : portOccs (Cat.plusProgram ws) Q (dualP y) = [] := hy _
  have only : ∀ B, OccAtO Cat ws (Cat.rotE ws x [y] C) 0 Q B →
      ∃ B₀, OccAtO Cat ws x 0 Q B₀ ∧ B = shiftB (Cat.rotD ws [y]) B₀ := by
    intro B hB
    rcases rotE_zones hB with h | h | h | h | h | h
    · exact absurd h (noOcc_leaf (d := .cup (dualP y)) rfl rfl hyd B)
    · exact absurd h (noOcc_leaf (d := .identity (dualP y)) rfl rfl hyd B)
    · exact occAtO_shift_back h
    · exact absurd h (noOcc_leaf (d := .identity y) rfl rfl hy0 B)
    · exact absurd h (noOcc_leaf (d := .cap y) rfl rfl hy0 B)
    · exact absurd h (noOcc_idPorts hQ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hC w hw
        · simp only [List.mem_singleton] at hw; subst hw; exact hy0) _ B)
  intro B B' hB hB'
  obtain ⟨B₀, h0, rfl⟩ := only B hB
  obtain ⟨B₀', h0', rfl⟩ := only B' hB'
  exact chainO_rot_x (ChainO.offset (h B₀ B₀' h0 h0'))

/-! ## Closings: the kept ports and the bend -/

section Close

variable {x : CExpr P.R.signature} {A M B : List (ℕ × Bool)} {y : ℕ × Bool} {Q : ℕ}

/-- **An occurrence at a kept port of the target is chained to the target of the closing.** -/
theorem close_kept_step (hM : Cat.pLen ws M = 2 * Cat.plen ws y) {L R : List (ℕ × Bool)} {w : ℕ × Bool}
    {kd : ℕ × Bool} {TB : OccBlock} (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB L w R kd)
    (hreg : (∃ a, A = L ++ w :: a) ∨ (∃ L'', L = A ++ M ++ L'' ∧ B = L'' ++ w :: R)) :
    ∃ L' w' R' kd' TB', TgtBlockAt (Cat := Cat) (ws := ws) (.comp x (Cat.capStepM ws A y B)) (A ++ B) Q TB' L' w' R' kd' ∧
      ChainO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB TB' := by
  set lx := leafCount x
  set lA := leafCount (Cat.idPorts ws A)
  set Rs := idRuns A lx ++ idRuns B (lx + lA + 1) with hRs
  have htgt : tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 = Cat.runsLetters ws Rs := by
    show tgtL (Cat.plusProgram ws) (Cat.capStepM ws A y B) (0 + lx) = _
    rw [Nat.zero_add]
    simp only [tgtL, PlusCatalogue.runTgt_capStepM, List.map_append]
    rw [← tgtL, ← tgtL, tgtL_idPorts_runs, tgtL_idPorts_runs, hRs]
    simp only [PlusCatalogue.runsLetters, List.flatMap_append]
    rfl
  have hports : Rs.map (·.2.1) = A ++ B := by rw [hRs, List.map_append, idRuns_ports, idRuns_ports]
  have hocc : ∀ R ∈ Rs, RunLeaf Cat ws (.comp x (Cat.capStepM ws A y B)) 0 R := by
    intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · exact RunLeaf.comp_right (RunLeaf.tensor_left (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR))
    · refine RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_right ?_))
      rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR
  have hA : (idRuns A lx).length = A.length := length_idRuns _ _
  have hS := srcLs_capStepM Cat ws A y B lx
  have hcp : (tgtL (Cat.plusProgram ws) x 0, srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) lx) ∈
      compPairs (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 := by
    simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl
  have hlA : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) lx).length = Cat.pLen ws A :=
    length_tgtL_idPorts' Cat ws A lx
  obtain ⟨hW, hk, hTB, hlet⟩ := ht
  have hTB' : OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB := hTB.comp_left
  rcases hreg with ⟨a, hAe⟩ | ⟨L'', hL, hBe⟩
  · -- a port of `A`
    have hi : L.length < Rs.length := by rw [hRs, List.length_append, hA, hAe]; simp; omega
    have hRi := List.getElem?_eq_getElem hi
    have hpi : Rs[L.length].2.1 = w := by
      have := runs_port hports hRi
      rw [List.getElem?_append_left (by rw [hAe]; simp), hAe] at this
      have e : (L ++ w :: a)[L.length]? = some w := by simp
      exact Option.some.inj (this.symm.trans e)
    have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q Rs[L.length].2.1 := by rw [hpi]; exact hk
    have htb := tgtBlock_runs htgt hports hocc hRi hkR
    refine ⟨_, _, _, _, _, htb, Relation.EqvGen.rel _ _ ⟨hTB', htb.2.2.1, ?_⟩⟩
    refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
    have hRA : (idRuns A lx)[L.length]? = some Rs[L.length] := by
      rw [← List.getElem?_eq_getElem hi, hRs, List.getElem?_append_left (by rw [hA, hAe]; simp)]
    have h1 := runsLetters_at hRA hkR hp
    have hAt : ((idRuns A lx).map (·.2.1)).take L.length = L := by rw [idRuns_ports, hAe]; simp
    rw [hAt, ← tgtL_idPorts_runs] at h1
    rw [hS, List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
    exact h1
  · -- a port of `B`
    have hi : A.length + L''.length < Rs.length := by
      rw [hRs, List.length_append, hA, length_idRuns, hBe]; simp
    have hRi := List.getElem?_eq_getElem hi
    have hpi : Rs[A.length + L''.length].2.1 = w := by
      have := runs_port hports hRi
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hBe] at this
      have e : (L'' ++ w :: R)[L''.length]? = some w := by simp
      exact Option.some.inj (this.symm.trans e)
    have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q Rs[A.length + L''.length].2.1 := by rw [hpi]; exact hk
    have htb := tgtBlock_runs htgt hports hocc hRi hkR
    refine ⟨_, _, _, _, _, htb, Relation.EqvGen.rel _ _ ⟨hTB', htb.2.2.1, ?_⟩⟩
    refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
    have hRB : (idRuns B (lx + lA + 1))[L''.length]? = some Rs[A.length + L''.length] := by
      rw [← List.getElem?_eq_getElem hi, hRs, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left]
    have h1 := runsLetters_at hRB hkR hp
    have hBt : ((idRuns B (lx + lA + 1)).map (·.2.1)).take L''.length = L'' := by
      rw [idRuns_ports, hBe]; simp
    rw [hBt, ← tgtL_idPorts_runs] at h1
    rw [hS, hL, pLen_append, pLen_append, hM, List.getElem?_append_right (by
      simp only [List.length_append, List.length_reverse, length_lts, hlA, PlusCatalogue.plen]; omega)]
    simp only [List.length_append, List.length_reverse, length_lts, hlA]
    rw [show Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws L'' + Cat.occPos ws Q kd p -
      (Cat.pLen ws A + (Cat.plen ws y + Cat.plen ws y)) = Cat.pLen ws L'' + Cat.occPos ws Q kd p by
        unfold PlusCatalogue.plen; omega]
    exact h1

/-- The source letters of the bend of a closing, at the closed places. -/
theorem close_src_bend (j : ℕ) (hj : j < 2 * Cat.plen ws y) :
    (srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x))[Cat.pLen ws A + j]? =
      some (leafCount x + leafCount (Cat.idPorts ws A),
        if j < Cat.plen ws y then Cat.plen ws y - 1 - j else j - Cat.plen ws y) := by
  have hS := srcLs_capStepM Cat ws A y B (leafCount x)
  have hlA : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).length = Cat.pLen ws A :=
    length_tgtL_idPorts' Cat ws A _
  rw [hS, List.append_assoc, List.getElem?_append_right (by omega), hlA, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp only [List.length_append, List.length_reverse, length_lts]; omega)]
  by_cases hjm : j < Cat.plen ws y
  · rw [List.getElem?_append_left (by simp only [List.length_reverse, length_lts]; omega), lts_rev_getElem?,
      ite_t hjm, ite_t hjm]
  · rw [List.getElem?_append_right (by simp only [List.length_reverse, length_lts]; omega)]
    simp only [List.length_reverse, length_lts]
    rw [lts_getElem?, ite_t (by omega), ite_f hjm]

theorem blockLetter_capBlock (kd : ℕ × Bool) (p : ℕ) :
    blockLetter (Cat.plusProgram ws) Q (capBlock (Cat := Cat) (ws := ws) x A kd) p =
      (leafCount x + leafCount (Cat.idPorts ws A), Cat.occPos ws Q kd p) := by
  simp only [blockLetter, capBlock, PlusCatalogue.occPos, PlusCatalogue.qLen, Nat.zero_add]
  rfl

theorem occAtO_capBlock' {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q y) :
    OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q (capBlock (Cat := Cat) (ws := ws) x A kd) := by
  refine OccAtO.comp_right (OccAtO.tensor_right (OccAtO.tensor_left ?_))
  rw [Nat.zero_add]
  exact occAtO_run Cat ws (R := (leafCount x + leafCount (Cat.idPorts ws A), y, false)) (d := CExpr.cap y)
    (by simp [leavesFrom]) (by simp [leafPorts_cap]) hk

/-- **An occurrence at the first closed port meets the bend**, read from the other end. -/
theorem close_cap_first {u : ℕ × Bool} {R' : List (ℕ × Bool)} (hu : Cat.plen ws u = Cat.plen ws y)
    (hM : M = u :: R') (hMl : Cat.pLen ws M = 2 * Cat.plen ws y) {R : List (ℕ × Bool)} {kd : ℕ × Bool}
    {TB : OccBlock} (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB A u R kd)
    {kd' : ℕ × Bool} (hk' : kd' ∈ portOccs (Cat.plusProgram ws) Q y)
    (hflip : ∀ p < Cat.qLen ws Q, Cat.occPos ws Q kd' p = Cat.plen ws y - 1 - Cat.occPos ws Q kd p) :
    StepO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB (capBlock (Cat := Cat) (ws := ws) x A kd') := by
  obtain ⟨-, hk, -, hlet⟩ := ht
  have hcp : (tgtL (Cat.plusProgram ws) x 0, srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x)) ∈
      compPairs (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 := by
    simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl
  refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws A + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
  have hlt := runOccPos_lt Cat ws Q hk hp
  rw [hu] at hlt
  rw [close_src_bend (x := x) (B := B) _ (by omega), ite_t hlt, blockLetter_capBlock, hflip p hp]

/-- **An occurrence at the second closed port meets the bend** at the same letters. -/
theorem close_cap_second {u v : ℕ × Bool} (hu : Cat.plen ws u = Cat.plen ws y) (hv : Cat.plen ws v = Cat.plen ws y)
    (hM : M = [u, v]) {R : List (ℕ × Bool)} {kd : ℕ × Bool}
    {TB : OccBlock} (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB (A ++ [u]) v R kd)
    (hk' : kd ∈ portOccs (Cat.plusProgram ws) Q y) :
    StepO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB (capBlock (Cat := Cat) (ws := ws) x A kd) := by
  obtain ⟨-, hk, -, hlet⟩ := ht
  have hcp : (tgtL (Cat.plusProgram ws) x 0, srcLs (Cat.plusProgram ws) (Cat.capStepM ws A y B) (leafCount x)) ∈
      compPairs (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 := by
    simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl
  refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws (A ++ [u]) + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
  have hlt := runOccPos_lt Cat ws Q hk hp
  rw [hv] at hlt
  rw [pLen_append, pLen_single, Nat.add_assoc, close_src_bend (x := x) (B := B) _ (by omega),
    ite_f (by omega), blockLetter_capBlock, hu, Nat.add_sub_cancel_left]

/-- The occurrences of the identities and of the bend of a closing. -/
theorem close_zones {B' : OccBlock} (h : OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q B')
    (hQ : 0 < Cat.qLen ws Q) :
    OccAtO Cat ws x 0 Q B' ∨ OccAtO Cat ws (Cat.idPorts ws A) (leafCount x) Q B' ∨
      (∃ kd, kd ∈ portOccs (Cat.plusProgram ws) Q y ∧ B' = capBlock (Cat := Cat) (ws := ws) x A kd) ∨
      OccAtO Cat ws (Cat.idPorts ws B) (leafCount x + leafCount (Cat.idPorts ws A) + 1) Q B' := by
  rcases h.of_comp with h0 | h0
  · exact .inl h0
  rw [Nat.zero_add] at h0
  rcases h0.of_tensor with h0 | h0
  · exact .inr (.inl h0)
  rcases h0.of_tensor with h0 | h0
  · obtain ⟨hk, hBe⟩ := OccAtO.of_leaf (d := CExpr.cap y) rfl rfl h0
    refine .inr (.inr (.inl ⟨(B'.off, B'.rev), hk, ?_⟩))
    rw [hBe]; rfl
  · exact .inr (.inr (.inr h0))

/-- **A closing keeps the occurrences chained to the target** when `Q` occurs in no target block at the closed
ports and not in the bend. -/
theorem chTgt_close (hQ : 0 < Cat.qLen ws Q) (hM : Cat.pLen ws M = 2 * Cat.plen ws y)
    (h : ChTgt Cat ws x (A ++ M ++ B) Q)
    (hcl : ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB L w R kd →
      (∃ L' R', L = A ++ L' ∧ M = L' ++ w :: R') → False)
    (hy : portOccs (Cat.plusProgram ws) Q y = []) :
    ChTgt Cat ws (.comp x (Cat.capStepM ws A y B)) (A ++ B) Q := by
  have := FreshRep.close (Inh := fun _ => False) hQ h (fun L w R kd TB ht hm => absurd hm (fun hm => hcl L w R kd TB ht hm)) hM
  refine chTgt_iff_freshRep this ?_
  rintro B' (h' | ⟨kd', hk', -⟩)
  · exact h'
  · rw [hy] at hk'; simp at hk'

/-- No target block at a closed port where `Q` does not occur. -/
theorem noTgt_closed (hMQ : ∀ w ∈ M, portOccs (Cat.plusProgram ws) Q w = []) :
    ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB L w R kd →
      (∃ L' R', L = A ++ L' ∧ M = L' ++ w :: R') → False := by
  rintro L w R kd TB ⟨-, hk, -⟩ ⟨L', R', -, hM'⟩
  have : w ∈ M := by rw [hM']; simp
  rw [hMQ w this] at hk; simp at hk

/-- **A closing puts all occurrences of `Q` on one chain** when `Q` occurs at no kept port of the target and every
target block at the closed ports and every occurrence in the bend is chained to one occurrence `H`. -/
theorem chOne_close (hQ : 0 < Cat.qLen ws Q) (h : ChTgt Cat ws x (A ++ M ++ B) Q)
    (hAB : ∀ w ∈ A ++ B, portOccs (Cat.plusProgram ws) Q w = []) (H : OccBlock)
    (hT : ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q TB L w R kd →
      (∃ L' R', L = A ++ L' ∧ M = L' ++ w :: R') → ChainO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB H)
    (hC : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q y,
      ChainO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q (capBlock (Cat := Cat) (ws := ws) x A kd) H) :
    ChOne Cat ws (.comp x (Cat.capStepM ws A y B)) Q := by
  have toH : ∀ B', OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q B' →
      ChainO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q B' H := by
    intro B' hB'
    rcases close_zones hB' hQ with h0 | h0 | ⟨kd, hk, rfl⟩ | h0
    · rcases h B' h0 with ⟨_, hF, _⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
      · exact hF.elim
      have hW := ht.1
      have hk := ht.2.1
      rcases three_split hW with ⟨a, hAe⟩ | hMid | ⟨L'', hL, hBe⟩
      · exact absurd hk (by rw [hAB w (by rw [hAe]; simp)]; simp)
      · exact hch.comp_left.trans _ _ _ (hT L w R kd TB ht hMid)
      · exact absurd hk (by rw [hAB w (by rw [hBe]; simp)]; simp)
    · exact absurd h0 (noOcc_idPorts hQ (fun w hw => hAB w (List.mem_append_left _ hw)) _ B')
    · exact hC kd hk
    · exact absurd h0 (noOcc_idPorts hQ (fun w hw => hAB w (List.mem_append_right _ hw)) _ B')
  intro B₁ B₂ h₁ h₂
  exact (toH B₁ h₁).trans _ _ _ (Relation.EqvGen.symm _ _ (toH B₂ h₂))

/-- **A closing keeps all occurrences of `Q` on one chain** when `Q` occurs neither at a kept port nor in the
bend. -/
theorem chOne_close_keep (hQ : 0 < Cat.qLen ws Q) (h : ChOne Cat ws x Q)
    (hAB : ∀ w ∈ A ++ B, portOccs (Cat.plusProgram ws) Q w = []) (hy : portOccs (Cat.plusProgram ws) Q y = []) :
    ChOne Cat ws (.comp x (Cat.capStepM ws A y B)) Q := by
  have only : ∀ B', OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q B' → OccAtO Cat ws x 0 Q B' := by
    intro B' hB'
    rcases close_zones hB' hQ with h0 | h0 | ⟨kd, hk, -⟩ | h0
    · exact h0
    · exact absurd h0 (noOcc_idPorts hQ (fun w hw => hAB w (List.mem_append_left _ hw)) _ B')
    · rw [hy] at hk; simp at hk
    · exact absurd h0 (noOcc_idPorts hQ (fun w hw => hAB w (List.mem_append_right _ hw)) _ B')
  intro B₁ B₂ h₁ h₂
  exact (h B₁ B₂ (only B₁ h₁) (only B₂ h₂)).comp_left

end Close

/-! ## A closing of a juxtaposition with a cup, at the junction -/

/-- **An occurrence at the target of the right factor of a juxtaposition stands at its target**, moved. -/
theorem tgtBlock_tensor_right {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁) {L w R kd TB}
    (ht : TgtBlockAt (Cat := Cat) (ws := ws) g W₂ Q TB L w R kd) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.tensor f g) (W₁ ++ W₂) Q (shiftB (leafCount f) TB) (W₁ ++ L) w R kd := by
  obtain ⟨hW, hk, hTB, hlet⟩ := ht
  refine ⟨by rw [hW]; simp, hk,
    OccAtO.tensor_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB), fun p hp => ?_⟩
  have h1 := hlet p hp
  rw [tgtL_tensor, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl,
    Nat.add_sub_cancel_left, Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, h1]
  rfl

/-- **An occurrence at the target of the left factor of a juxtaposition stands at its target.** -/
theorem tgtBlock_tensor_left {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ} {L w R kd TB}
    (ht : TgtBlockAt (Cat := Cat) (ws := ws) f W₁ Q TB L w R kd) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.tensor f g) (W₁ ++ W₂) Q TB L w (R ++ W₂) kd := by
  obtain ⟨hW, hk, hTB, hlet⟩ := ht
  refine ⟨by rw [hW]; simp, hk, hTB.tensor_left, fun p hp => ?_⟩
  have h1 := hlet p hp
  rw [tgtL_tensor, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
  exact h1

/-- A port of `A ++ [u]` is the last one or a port of `A`. -/
theorem last_split_chain {α : Type} {A L R : List α} {u w : α} (h : A ++ [u] = L ++ w :: R) :
    (L = A ∧ w = u ∧ R = []) ∨ ∃ a, A = L ++ w :: a := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hL, hu⟩ | ⟨c', hA, hw⟩
  · cases a' with
    | nil => simp only [List.append_nil, List.nil_append, List.cons.injEq] at hL hu; exact .inl ⟨hL, hu.1.symm, hu.2.symm⟩
    | cons a0 a1 => simp at hu
  · cases c' with
    | nil => simp only [List.append_nil, List.nil_append, List.cons.injEq] at hA hw; exact .inl ⟨hA.symm, hw.1, hw.2⟩
    | cons c0 c1 =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      exact .inr ⟨c1, hA⟩

section CloseCup

variable {x : CExpr P.R.signature} {A : List (ℕ × Bool)} {u w' : ℕ × Bool} {Q : ℕ}

/-- **The closing of `x ⊗ ∪` at the junction keeps the occurrences chained to the target**: the closing pairs the
last port `u` of `x` with the first half of the cup on `w'`; when the occurrences of `Q` in the bend are those of the
first half of the cup, every occurrence is chained, through the second half of the cup, to the target. -/
theorem chTgt_closeCup (hQ : 0 < Cat.qLen ws Q) (hx : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws (A ++ [u]))
    (hu : Cat.plen ws u = Cat.plen ws (u.1, true)) (hw : Cat.plen ws w' = Cat.plen ws (u.1, true))
    (hu2 : u.2 = false)
    (hyw : ∀ kd, kd ∈ portOccs (Cat.plusProgram ws) Q (u.1, true) → kd ∈ portOccs (Cat.plusProgram ws) Q w')
    (h : ChTgt Cat ws x (A ++ [u]) Q) :
    ChTgt Cat ws (.comp (.tensor x (.cup w')) (Cat.capStepM ws A (u.1, true) [dualP w'])) (A ++ [dualP w']) Q := by
  set y : ℕ × Bool := (u.1, true)
  set c : CExpr P.R.signature := .tensor x (.cup w')
  set X := CExpr.comp c (Cat.capStepM ws A y [dualP w'])
  have hW : A ++ [u] ++ [w', dualP w'] = A ++ [u, w'] ++ [dualP w'] := by simp
  have hM : Cat.pLen ws [u, w'] = 2 * Cat.plen ws y := by
    simp only [PlusCatalogue.pLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  -- the occurrences of the cup, moved into `c`
  have cupT2 : ∀ B₀, OccAtO Cat ws (.cup w') 0 Q B₀ →
      TgtBlockAt (Cat := Cat) (ws := ws) c (A ++ [u, w'] ++ [dualP w']) Q (shiftB (leafCount x) B₀)
        (A ++ [u, w']) (dualP w') [] (Cat.flipK ws Q w' (B₀.off, B₀.rev)) := by
    intro B₀ hB₀
    have := tgtBlock_tensor_right (f := x) hx (cup_tgt_second hB₀)
    rw [hW] at this
    simpa using this
  have cupT1 : ∀ B₀, OccAtO Cat ws (.cup w') 0 Q B₀ →
      TgtBlockAt (Cat := Cat) (ws := ws) c (A ++ [u, w'] ++ [dualP w']) Q (shiftB (leafCount x) B₀)
        (A ++ [u]) w' [dualP w'] (B₀.off, B₀.rev) := by
    intro B₀ hB₀
    have := tgtBlock_tensor_right (f := x) hx (cup_tgt_first hB₀)
    rw [hW] at this
    simpa using this
  -- an occurrence of the cup is chained to the target
  have cupOK : ∀ B₀, OccAtO Cat ws (.cup w') 0 Q B₀ →
      ∃ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) X (A ++ [dualP w']) Q TB L w R kd ∧
        ChainO Cat ws X 0 Q (shiftB (leafCount x) B₀) TB := by
    intro B₀ hB₀
    exact close_kept_step hM (cupT2 B₀ hB₀) (.inr ⟨[], by simp, by simp⟩)
  -- an occurrence of the bend is chained to the target
  have capOK : ∀ kd ∈ portOccs (Cat.plusProgram ws) Q y,
      ∃ L w R kd' TB, TgtBlockAt (Cat := Cat) (ws := ws) X (A ++ [dualP w']) Q TB L w R kd' ∧
        ChainO Cat ws X 0 Q (capBlock (Cat := Cat) (ws := ws) c A kd) TB := by
    intro kd hk
    have hkw := hyw kd hk
    -- the occurrence of the cup at the same letters
    set B₀ : OccBlock := ⟨0, 0, kd.1, kd.2⟩
    have hB₀ : OccAtO Cat ws (.cup w') 0 Q B₀ := ⟨(0, .cup w'), by simp [leavesFrom], rfl, (0, w'), by simp [leafPorts],
      rfl, hkw⟩
    have st := close_cap_second (x := c) (A := A) (B := [dualP w']) (u := u) (v := w') hu hw rfl (cupT1 B₀ hB₀) hk
    obtain ⟨L, w, R, kd', TB, ht, hch⟩ := cupOK B₀ hB₀
    refine ⟨L, w, R, kd', TB, ht, ?_⟩
    exact (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(cupT1 B₀ hB₀).2.2.1.comp_left,
      occAtO_capBlock' hk, st⟩)).trans _ _ _ hch
  intro B' hB'
  refine .inr ?_
  rcases close_zones hB' hQ with h0 | h0 | ⟨kd, hk, rfl⟩ | h0
  · rcases h0.of_tensor with h1 | h1
    · -- an occurrence of `x`
      rcases h B' h1 with ⟨_, hF, _⟩ | ⟨L, w, R, kd, TB, ht, hch⟩
      · exact hF.elim
      have ht' : TgtBlockAt (Cat := Cat) (ws := ws) c (A ++ [u, w'] ++ [dualP w']) Q TB L w (R ++ [w', dualP w']) kd := by
        have := tgtBlock_tensor_left (g := .cup w') (W₂ := [w', dualP w']) ht
        rw [hW] at this; exact this
      have hch' : ChainO Cat ws X 0 Q B' TB := hch.tensor_left.comp_left
      obtain ⟨hWe, hk, -, -⟩ := ht
      rcases last_split_chain hWe with ⟨rfl, rfl, rfl⟩ | ⟨a1, hA⟩
      · -- the last port meets the bend, then the cup
        have hk' := flipK_mem Cat ws hk
        have hu' : dualP w = y := by simp [dualP, hu2, y]
        rw [hu'] at hk'
        have st := close_cap_first (x := c) (B := [dualP w']) (M := [w, w']) (R' := [w']) hu rfl hM ht' hk' (by
          intro p hp
          have hle := occ_le Cat ws hk
          rw [← hu]
          obtain ⟨k1, k2⟩ := kd
          simp only [PlusCatalogue.occPos, PlusCatalogue.flipK] at hle ⊢
          cases k2 <;> simp <;> omega)
        obtain ⟨L₂, w₂, R₂, kd₂, TB₂, ht₂, hch₂⟩ := capOK _ hk'
        exact ⟨L₂, w₂, R₂, kd₂, TB₂, ht₂, hch'.trans _ _ _ ((Relation.EqvGen.rel _ _ ⟨ht'.2.2.1.comp_left,
          occAtO_capBlock' hk', st⟩).trans _ _ _ hch₂)⟩
      · obtain ⟨L₂, w₂, R₂, kd₂, TB₂, ht₂, hch₂⟩ := close_kept_step hM ht' (.inl ⟨a1, hA⟩)
        exact ⟨L₂, w₂, R₂, kd₂, TB₂, ht₂, hch'.trans _ _ _ hch₂⟩
    · -- an occurrence of the cup
      rw [Nat.zero_add] at h1
      obtain ⟨B₀, h0', rfl⟩ := occAtO_shift_back h1
      exact cupOK B₀ h0'
  · -- an identity on `A`
    obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B' h0
    set lx := leafCount c
    set lA := leafCount (Cat.idPorts ws A)
    set Rs := idRuns A lx ++ idRuns [dualP w'] (lx + lA + 1) with hRs
    have htgt : tgtL (Cat.plusProgram ws) X 0 = Cat.runsLetters ws Rs := by
      show tgtL (Cat.plusProgram ws) (Cat.capStepM ws A y [dualP w']) (0 + lx) = _
      rw [Nat.zero_add]
      simp only [tgtL, PlusCatalogue.runTgt_capStepM, List.map_append]
      rw [← tgtL, ← tgtL, tgtL_idPorts_runs, tgtL_idPorts_runs, hRs]
      simp only [PlusCatalogue.runsLetters, List.flatMap_append]
      rfl
    have hports : Rs.map (·.2.1) = A ++ [dualP w'] := by rw [hRs, List.map_append, idRuns_ports, idRuns_ports]
    have hocc : ∀ R ∈ Rs, RunLeaf Cat ws X 0 R := by
      intro R hR
      rcases List.mem_append.mp hR with hR | hR
      · exact RunLeaf.comp_right (RunLeaf.tensor_left (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR))
      · refine RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_right ?_))
        rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR
    have hR' : Rs[i]? = some R := by
      rw [hRs, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hR).1)]; exact hR
    refine ⟨_, _, _, _, _, tgtBlock_runs htgt hports hocc hR' hk, ?_⟩
    rw [← hBe]; exact Relation.EqvGen.refl _
  · exact capOK kd hk
  · -- the identity on the dual of `w'`
    obtain ⟨i, R, hR, hk, hBe⟩ := idPorts_blocks hQ _ _ B' h0
    set lx := leafCount c
    set lA := leafCount (Cat.idPorts ws A)
    set Rs := idRuns A lx ++ idRuns [dualP w'] (lx + lA + 1) with hRs
    have htgt : tgtL (Cat.plusProgram ws) X 0 = Cat.runsLetters ws Rs := by
      show tgtL (Cat.plusProgram ws) (Cat.capStepM ws A y [dualP w']) (0 + lx) = _
      rw [Nat.zero_add]
      simp only [tgtL, PlusCatalogue.runTgt_capStepM, List.map_append]
      rw [← tgtL, ← tgtL, tgtL_idPorts_runs, tgtL_idPorts_runs, hRs]
      simp only [PlusCatalogue.runsLetters, List.flatMap_append]
      rfl
    have hports : Rs.map (·.2.1) = A ++ [dualP w'] := by rw [hRs, List.map_append, idRuns_ports, idRuns_ports]
    have hocc : ∀ R ∈ Rs, RunLeaf Cat ws X 0 R := by
      intro R hR
      rcases List.mem_append.mp hR with hR | hR
      · exact RunLeaf.comp_right (RunLeaf.tensor_left (by rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR))
      · refine RunLeaf.comp_right (RunLeaf.tensor_right (RunLeaf.tensor_right ?_))
        rw [Nat.zero_add]; exact runLeaf_idRuns Cat ws _ _ hR
    have hA : (idRuns A lx).length = A.length := length_idRuns _ _
    have hR' : Rs[A.length + i]? = some R := by
      rw [hRs, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left]
      exact hR
    refine ⟨_, _, _, _, _, tgtBlock_runs htgt hports hocc hR' hk, ?_⟩
    rw [← hBe]; exact Relation.EqvGen.refl _

end CloseCup

/-! ## Leaves on ports of a set of nodes -/

section Leaves

variable (Cat ws) in
/-- **A port on the empty node, on a flattened node of the set `N`, or on the leaf of a letter.** -/
def PortInN (N : ℕ → Prop) (w : ℕ × Bool) : Prop :=
  w.1 = Cat.emptyAddr ws ∨ (∃ a, N a ∧ w.1 = Cat.flatAddr ws a) ∨ ∃ l ∈ Cat.letters, w.1 = Cat.leafAddr ws l

variable (Cat ws) in
/-- **A leaf on ports of nodes of `N`**, a marker on leaves of letters. -/
def LeafInN (N : ℕ → Prop) : CExpr P.R.signature → Prop
  | .identity w => PortInN Cat ws N w
  | .cup w => PortInN Cat ws N w
  | .cap w => PortInN Cat ws N w
  | .table _ s t => (∃ l ∈ Cat.letters, s.1 = Cat.leafAddr ws l) ∧ ∃ l ∈ Cat.letters, t.1 = Cat.leafAddr ws l
  | _ => True

variable (Cat ws) in
/-- **An expression whose leaves lie on ports of nodes of `N`.** -/
def LeavesInN (N : ℕ → Prop) (c : CExpr P.R.signature) : Prop := ∀ e ∈ leavesFrom c 0, LeafInN Cat ws N e.2

variable {N N' : ℕ → Prop}

theorem LeavesInN.of_offset {c : CExpr P.R.signature} {o : ℕ} (h : LeavesInN Cat ws N c) :
    ∀ e ∈ leavesFrom c o, LeafInN Cat ws N e.2 := by
  intro e he
  rw [leavesFrom_offset c o] at he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  exact h e0 he0

theorem LeavesInN.tensor {f g : CExpr P.R.signature} (hf : LeavesInN Cat ws N f) (hg : LeavesInN Cat ws N g) :
    LeavesInN Cat ws N (.tensor f g) := by
  intro e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf e he
  · exact hg.of_offset e he

theorem LeavesInN.comp {f g : CExpr P.R.signature} (hf : LeavesInN Cat ws N f) (hg : LeavesInN Cat ws N g) :
    LeavesInN Cat ws N (.comp f g) := by
  intro e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf e he
  · exact hg.of_offset e he

theorem LeavesInN.mono {c : CExpr P.R.signature} (h : LeavesInN Cat ws N c) (hN : ∀ a, N a → N' a) :
    LeavesInN Cat ws N' c := by
  rintro ⟨o, d⟩ he
  have := h _ he
  revert this
  cases d with
  | identity w | cup w | cap w =>
    rintro (h1 | ⟨a, ha, h1⟩ | h1)
    · exact .inl h1
    · exact .inr (.inl ⟨a, hN a ha, h1⟩)
    · exact .inr (.inr h1)
  | _ => exact id

theorem leavesInN_leaf {d : CExpr P.R.signature} (hl : leavesFrom d 0 = [(0, d)]) (h : LeafInN Cat ws N d) :
    LeavesInN Cat ws N d := by
  intro e he; rw [hl, List.mem_singleton] at he; subst he; exact h

theorem portInN_empty (b : Bool) : PortInN Cat ws N (Cat.emptyAddr ws, b) := Or.inl rfl

theorem leavesInN_identity {w : ℕ × Bool} (h : PortInN Cat ws N w) : LeavesInN Cat ws N (.identity w) :=
  leavesInN_leaf (d := .identity w) rfl h

theorem leavesInN_cup {w : ℕ × Bool} (h : PortInN Cat ws N w) : LeavesInN Cat ws N (.cup w) :=
  leavesInN_leaf (d := .cup w) rfl h

theorem leavesInN_cap {w : ℕ × Bool} (h : PortInN Cat ws N w) : LeavesInN Cat ws N (.cap w) :=
  leavesInN_leaf (d := .cap w) rfl h

theorem leavesInN_occ (k : Fin P.R.signature.coupons) : LeavesInN Cat ws N (.occ k) :=
  leavesInN_leaf (d := .occ k) rfl trivial

theorem portInN_node {a : ℕ} (ha : N a) (b : Bool) : PortInN Cat ws N (Cat.flatAddr ws a, b) :=
  Or.inr (Or.inl ⟨a, ha, rfl⟩)

theorem leavesInN_idPorts : ∀ ps : List (ℕ × Bool), (∀ w ∈ ps, PortInN Cat ws N w) →
    LeavesInN Cat ws N (Cat.idPorts ws ps)
  | [], _ => leavesInN_identity (portInN_empty false)
  | [w], h => leavesInN_identity (h w (by simp))
  | w :: v :: ps, h => (leavesInN_identity (h w (by simp))).tensor
      (leavesInN_idPorts (v :: ps) (fun w' hw' => h w' (by simp at hw' ⊢; tauto)))

theorem portInN_ports {items : List Item} (h : ∀ i b, Item.node i b ∈ items → N i) :
    ∀ w ∈ Cat.ports ws items, PortInN Cat ws N w := by
  intro w hw
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hw
  obtain ⟨it, hit, hw⟩ := hw
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hw
    subst hw
    exact portInN_node (h i b hit) b
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    exact Or.inr (Or.inr ⟨l, Cat.wl_listed a l hl, rfl⟩)

theorem leavesInN_readsAt (i : ℕ) : ∀ (off : ℕ) (v : Word), (∀ a ∈ v, a ∈ Cat.letters) →
    LeavesInN Cat ws N (Cat.readsAt ws (Cat.legTag ws i 0) off v)
  | off, [], _ => leavesInN_identity (portInN_empty false)
  | off, a :: v, h => by
    refine LeavesInN.tensor ?_ (leavesInN_readsAt i (off + 1) v (fun a' ha' => h a' (by simp [ha'])))
    intro e he
    simp [leavesFrom, PlusCatalogue.legTag] at he
    subst he
    have ha := h a (by simp)
    exact ⟨⟨a, ha, rfl⟩, ⟨a, ha, rfl⟩⟩

/-- **The leaves of a local tensor with its legs.** -/
theorem leavesInN_wrapOcc (i : ℕ) (k : Fin P.R.signature.coupons) (v : Word) (hv : ∀ a ∈ v, a ∈ Cat.letters) :
    LeavesInN Cat ws N (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v) :=
  (leavesInN_identity (portInN_empty false)).comp ((leavesInN_occ k).comp (leavesInN_readsAt i 0 v hv))

theorem leavesInN_rotE {x : CExpr P.R.signature} {y : ℕ × Bool} {C : List (ℕ × Bool)} (hx : LeavesInN Cat ws N x)
    (hy : PortInN Cat ws N y) (hC : ∀ w ∈ C, PortInN Cat ws N w) : LeavesInN Cat ws N (Cat.rotE ws x [y] C) := by
  have hyd : PortInN Cat ws N (dualP y) := hy
  have hCy : ∀ w ∈ C ++ [y], PortInN Cat ws N w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hC w hw
    · simp only [List.mem_singleton] at hw; subst hw; exact hy
  exact (leavesInN_cup hyd).comp (((leavesInN_identity hyd).tensor (hx.tensor (leavesInN_identity hy))).comp
    ((leavesInN_cap hy).tensor (leavesInN_idPorts _ hCy)))

theorem leavesInN_capStepM {A B : List (ℕ × Bool)} {y : ℕ × Bool} (hA : ∀ w ∈ A, PortInN Cat ws N w)
    (hy : PortInN Cat ws N y) (hB : ∀ w ∈ B, PortInN Cat ws N w) : LeavesInN Cat ws N (Cat.capStepM ws A y B) :=
  (leavesInN_idPorts A hA).tensor ((leavesInN_cap hy).tensor (leavesInN_idPorts B hB))

variable (hB : Backward ws) (hP : ProgramOfLeaves ws) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)

include hB hFR in
/-- **An occurrence of a flattened node lies in the port of a node of the set above it.** -/
theorem LeavesInN.occ {c : CExpr P.R.signature} (h : LeavesInN Cat ws N c) (hN : ∀ a, N a → a < ws.length) {q : ℕ}
    (hq : q < ws.length) (hL : 0 < Cat.flatLen ws q) {Bk : OccBlock}
    (hBk : OccAtO Cat ws c 0 (Cat.flatAddr ws q) Bk) :
    ∃ a b, N a ∧ ProgReach ws a q ∧ (Bk.off, Bk.rev) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, b) := by
  obtain ⟨⟨o, d⟩, he, -, bp, hbp, -, hk⟩ := hBk
  have hlq := length_word_flatAddr (Cat := Cat) hq
  have port : ∀ w, PortInN Cat ws N w → (Bk.off, Bk.rev) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w →
      ∃ a b, N a ∧ ProgReach ws a q ∧
        (Bk.off, Bk.rev) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, b) := by
    rintro ⟨P', b⟩ (h1 | ⟨a, ha, h1⟩ | ⟨l, hl, h1⟩) hk'
    · simp only at h1; subst h1
      rw [portOccs_empty (by rw [hlq]; exact hL)] at hk'; simp at hk'
    · simp only at h1; subst h1
      refine ⟨a, b, ha, ?_, hk'⟩
      by_contra hr
      rw [hFR ws hB a q (hN a ha) hq hr b] at hk'; simp at hk'
    · simp only at h1; subst h1
      rw [portOccs_leaf hl (Cat.flatAddr_lt ws q hq)] at hk'; simp at hk'
  have hok := h _ he
  revert hok hbp
  cases d with
  | identity w | cup w | cap w =>
    intro hbp hok
    have : bp = (0, w) := by simpa [leafPorts] using hbp
    subst this
    exact port w hok hk
  | table l s t =>
    intro hbp hok
    obtain ⟨⟨a, ha, hsa⟩, ⟨a', ha', hta⟩⟩ := hok
    simp only [leafPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbp
    exfalso
    rcases hbp with rfl | rfl
    · obtain ⟨P', b⟩ := s; simp only at hsa; subst hsa
      rw [portOccs_leaf ha (Cat.flatAddr_lt ws q hq)] at hk; simp at hk
    · obtain ⟨P', b⟩ := t; simp only at hta; subst hta
      rw [portOccs_leaf ha' (Cat.flatAddr_lt ws q hq)] at hk; simp at hk
  | _ => intro hbp; simp [leafPorts] at hbp

include hB hP hFC hFR in
/-- **In a program of leaves and duals a node occurs at most once in the port of a node.** -/
theorem portOccs_flat_eq {q : ℕ} (hq : q < ws.length) (hL : 0 < Cat.flatLen ws q) :
    ∀ a, a < ws.length → ∀ (b : Bool) (kd kd' : ℕ × Bool),
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, b) →
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, b) → kd = kd' := by
  have hlq := length_word_flatAddr (Cat := Cat) hq
  have forward : ∀ a, a < ws.length → ∀ kd kd' : ℕ × Bool,
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) →
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) → kd = kd' := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha kd kd' hk hk'
      by_cases haq : a = q
      · subst haq
        rw [self_occ hB hFC ha hL hk, self_occ hB hFC ha hL hk']
      · have hreach : ProgReach ws a q := by
          by_contra hr
          rw [hFR ws hB a q ha hq hr false] at hk; simp at hk
        rcases hP a ha with ⟨c, o, hc⟩ | ⟨j, hj, hd⟩
        · have hg : ws.getD a .empty = .letter c o := by rw [List.getD_eq_getElem _ _ ha, hc]
          have := (progReach_leaf_iff (fun l r h => by rw [hg] at h; cases h)
            (fun l h => by rw [hg] at h; cases h)).mp hreach
          exact absurd this.symm haq
        · have hg : ws.getD a .empty = .dual j := by rw [List.getD_eq_getElem _ _ ha, hd]
          have e := (hFC ws hB a ha q hq).2.1 j hg
          rw [e, if_neg haq, List.nil_append, portOccs_true_flip] at hk hk'
          obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
          obtain ⟨k0', hk0', rfl⟩ := List.mem_map.mp hk'
          rw [ih j hj (by omega) k0 k0' hk0 hk0']
  intro a ha b kd kd' hk hk'
  cases b
  · exact forward a ha kd kd' hk hk'
  · rw [portOccs_true_flip] at hk hk'
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
    obtain ⟨k0', hk0', rfl⟩ := List.mem_map.mp hk'
    rw [forward a ha k0 k0' hk0 hk0']

include hB hP hFC hFR in
/-- **Two occurrences of a flattened node at one leaf are the same**, in a program of leaves and duals. -/
theorem LeavesInN.occ_eq {c : CExpr P.R.signature} (h : LeavesInN Cat ws N c) (hN : ∀ a, N a → a < ws.length)
    {q : ℕ} (hq : q < ws.length) (hL : 0 < Cat.flatLen ws q) {B₁ B₂ : OccBlock}
    (h₁ : OccAtO Cat ws c 0 (Cat.flatAddr ws q) B₁) (h₂ : OccAtO Cat ws c 0 (Cat.flatAddr ws q) B₂)
    (hl : B₁.leaf = B₂.leaf) : B₁ = B₂ := by
  obtain ⟨⟨o, d⟩, he, h1, bp, hbp, h2, hk⟩ := h₁
  obtain ⟨e', he', h1', bp', hbp', h2', hk'⟩ := h₂
  have hee : (o, d) = e' := List.inj_on_of_nodup_map (by rw [leavesFrom_fst_range']; exact List.nodup_range') he he'
    (by rw [h1, h1', hl])
  subst hee
  have hok := h _ he
  have hlq := length_word_flatAddr (Cat := Cat) hq
  have port : ∀ w, PortInN Cat ws N w → bp.2 = w → bp'.2 = w → bp.1 = 0 → bp'.1 = 0 → B₁ = B₂ := by
    rintro ⟨P', b⟩ (h3 | ⟨a, ha, h3⟩ | ⟨l, hl', h3⟩) e1 e2 e3 e4
    · simp only at h3; subst h3
      rw [e1, portOccs_empty (by rw [hlq]; exact hL)] at hk; simp at hk
    · simp only at h3; subst h3
      rw [e1] at hk; rw [e2] at hk'
      have := portOccs_flat_eq hB hP hFC hFR hq hL a (hN a ha) b _ _ hk hk'
      obtain ⟨l₁, p₁, o₁, r₁⟩ := B₁
      obtain ⟨l₂, p₂, o₂, r₂⟩ := B₂
      simp only [Prod.mk.injEq] at this
      simp only at h1 h1' h2 h2' hl
      rw [OccBlock.mk.injEq]
      exact ⟨hl, by omega, this.1, this.2⟩
    · simp only at h3; subst h3
      rw [e1, portOccs_leaf hl' (Cat.flatAddr_lt ws q hq)] at hk; simp at hk
  revert hok hbp hbp'
  cases d with
  | identity w | cup w | cap w =>
    intro hbp hbp' hok
    have e1 : bp = (0, w) := by simpa [leafPorts] using hbp
    have e2 : bp' = (0, w) := by simpa [leafPorts] using hbp'
    exact port w hok (by rw [e1]) (by rw [e2]) (by rw [e1]) (by rw [e2])
  | table l s t =>
    intro hbp _ hok
    obtain ⟨⟨a, ha, hsa⟩, ⟨a', ha', hta⟩⟩ := hok
    simp only [leafPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbp
    exfalso
    rcases hbp with rfl | rfl
    · obtain ⟨P', b⟩ := s; simp only at hsa; subst hsa
      rw [portOccs_leaf ha (Cat.flatAddr_lt ws q hq)] at hk; simp at hk
    · obtain ⟨P', b⟩ := t; simp only at hta; subst hta
      rw [portOccs_leaf ha' (Cat.flatAddr_lt ws q hq)] at hk; simp at hk
  | _ => intro hbp; simp [leafPorts] at hbp

end Leaves

end SymPlGH.Paper.Section14Record
