module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters

/-!
# Occurrences at the target of an expression stand at its ports (Lemma 14.40, the occurrences)

`TgtCover c W Q`: every occurrence of `Q` in the expression `c` whose letters stand at places `j p` of the target of
`c`, the places of consecutive letters next to each other (`AdjPlaces`), is an occurrence at the target (`TgtBlockAt`)
for the ports `W`: it is the occurrence `kd` of `Q` in one port `w` of `W = L ++ w :: R`, letter by letter at those
places. It holds for an expression
with no letters at its target (`tgtCover_of_nil`) or without occurrences of `Q` (`tgtCover_of_none`), for an identity
on a port (`tgtCover_identity`), for the identities on a list of ports (`tgtCover_idPorts`), for a cup, whose letters
stand at the port and, read backwards, at its dual, all in one of the two (`tgtCover_cup`), and it passes to a composite from its second arm
(`TgtCover.comp`) and to a juxtaposition (`TgtCover.tensor`). The local tensors with their legs carry no occurrence
of a node of the program (`wrapOcc_noOcc`): their legs stand at the leaves of letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **Places of letters next to each other**: the places of consecutive letters are next to each other. -/
def AdjPlaces (n : ℕ) (j : ℕ → ℕ) : Prop := ∀ p, p + 1 < n → j (p + 1) = j p + 1 ∨ j (p + 1) + 1 = j p

/-- **The occurrences at the target of `c` stand at the ports `W`** (see the head of the file). -/
def TgtCover (c : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) : Prop :=
  ∀ B, OccAtO Cat ws c 0 Q B → 0 < Cat.qLen ws Q → ∀ j : ℕ → ℕ, AdjPlaces (Cat.qLen ws Q) j →
    (∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) c 0)[j p]? = some (blockLetter (Cat.plusProgram ws) Q B p)) →
    ∃ L w R kd, TgtBlockAt (Cat := Cat) (ws := ws) c W Q B L w R kd ∧
      ∀ p < Cat.qLen ws Q, Cat.pLen ws L + Cat.occPos ws Q kd p = j p

variable {Cat ws}

theorem tgtCover_of_nil {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (h : tgtL (Cat.plusProgram ws) c 0 = []) : TgtCover Cat ws c W Q := by
  intro B _ hQ j _ hj
  have := hj 0 hQ
  rw [h] at this
  simp at this

theorem tgtCover_of_none {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (h : ∀ B, ¬ OccAtO Cat ws c 0 Q B) : TgtCover Cat ws c W Q :=
  fun B hB => absurd hB (h B)

theorem AdjPlaces.sub {n : ℕ} {j : ℕ → ℕ} (h : AdjPlaces n j) (d : ℕ) (hd : ∀ p < n, d ≤ j p) :
    AdjPlaces n fun p => j p - d := by
  intro p hp
  have h1 := hd p (by omega); have h2 := hd (p + 1) hp
  show j (p + 1) - d = j p - d + 1 ∨ j (p + 1) - d + 1 = j p - d
  rcases h p hp with e | e
  · left; omega
  · right; omega

theorem tgtL_comp_zero (f g : CExpr P.R.signature) :
    tgtL (Cat.plusProgram ws) (.comp f g) 0 = (tgtL (Cat.plusProgram ws) g 0).map (shiftL (leafCount f)) := by
  rw [show tgtL (Cat.plusProgram ws) (.comp f g) 0 = tgtL (Cat.plusProgram ws) g (0 + leafCount f) from rfl,
    Nat.zero_add, tgtL_offset Cat ws]

theorem tgtL_tensor_zero (f g : CExpr P.R.signature) :
    tgtL (Cat.plusProgram ws) (.tensor f g) 0 =
      tgtL (Cat.plusProgram ws) f 0 ++ (tgtL (Cat.plusProgram ws) g 0).map (shiftL (leafCount f)) := by
  rw [show tgtL (Cat.plusProgram ws) (.tensor f g) 0 =
      tgtL (Cat.plusProgram ws) f 0 ++ tgtL (Cat.plusProgram ws) g (0 + leafCount f) by
    simp [tgtL, runTgt], Nat.zero_add, tgtL_offset Cat ws g]

theorem getElem?_map_shiftL_eq {l : List (ℕ × ℕ)} {o j : ℕ} {u : ℕ × ℕ}
    (h : (l.map (shiftL o))[j]? = some (shiftL o u)) : l[j]? = some u := by
  rw [List.getElem?_map] at h
  obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
  have : v = u := by
    obtain ⟨v1, v2⟩ := v; obtain ⟨u1, u2⟩ := u
    simp only [shiftL, Prod.mk.injEq] at e
    simp only [Prod.mk.injEq]; omega
  rw [hv, this]

theorem occAtO_leaf_range {c : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws c o Q B) :
    o ≤ B.leaf ∧ B.leaf < o + leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  rw [← h1]
  exact leavesFrom_range c o e he

/-- **A composite**: the occurrences at its target are those of its second arm. -/
theorem TgtCover.comp {f g : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} (h : TgtCover Cat ws g W Q) :
    TgtCover Cat ws (.comp f g) W Q := by
  intro B hB hQ j hadj hj
  have hB' := hB
  obtain ⟨e, he, h1, hrest⟩ := hB
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exfalso
    have hr := leavesFrom_range f 0 e he
    have hj0 := hj 0 hQ
    rw [tgtL_comp_zero] at hj0
    have hm := List.mem_of_getElem? hj0
    obtain ⟨v, -, hv⟩ := List.mem_map.mp hm
    have h2 : (blockLetter (Cat.plusProgram ws) Q B 0).1 = B.leaf := rfl
    rw [← hv] at h2
    simp only [shiftL] at h2
    omega
  · have hr := leavesFrom_range g (0 + leafCount f) e he
    set B' : OccBlock := ⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩
    have hBe : B = shiftB (leafCount f) B' := by
      show B = ⟨B.leaf - leafCount f + leafCount f, B.port, B.off, B.rev⟩
      rw [Nat.sub_add_cancel (by omega)]
    have hocc : OccAtO Cat ws g 0 Q B' := by
      rw [← OccAtO.offset_iff g (leafCount f) Q B', ← hBe]
      rw [Nat.zero_add] at he
      exact ⟨e, he, h1, hrest⟩
    have hj' : ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) g 0)[j p]? = some (blockLetter (Cat.plusProgram ws) Q B' p) := by
      intro p hp
      have := hj p hp
      rw [tgtL_comp_zero, hBe, blockLetter_shiftB] at this
      exact getElem?_map_shiftL_eq this
    obtain ⟨L, w, R, kd, ⟨hW, hk, -, hlet⟩, hpos⟩ := h B' hocc hQ j hadj hj'
    refine ⟨L, w, R, kd, ⟨hW, hk, hB', fun p hp' => ?_⟩, hpos⟩
    rw [tgtL_comp_zero, List.getElem?_map, hlet p hp', Option.map_some, hBe, blockLetter_shiftB]

/-- **A juxtaposition**: the occurrences at its target are those of its two factors, at the ports of each. -/
theorem TgtCover.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ} (hf : TgtCover Cat ws f W₁ Q)
    (hg : TgtCover Cat ws g W₂ Q) (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁) :
    TgtCover Cat ws (.tensor f g) (W₁ ++ W₂) Q := by
  intro B hB hQ j hadj hj
  have hB' := hB
  obtain ⟨e, he, h1, hrest⟩ := hB
  have hleaf : ∀ p, (blockLetter (Cat.plusProgram ws) Q B p).1 = B.leaf := fun _ => rfl
  simp only [leavesFrom, List.mem_append] at he
  simp only [tgtL_tensor_zero] at hj
  set n := (tgtL (Cat.plusProgram ws) f 0).length
  rcases he with he | he
  · have hr := leavesFrom_range f 0 e he
    have hjl : ∀ p < Cat.qLen ws Q, j p < n := by
      intro p hp
      by_contra hjl
      have h0 := hj p hp
      rw [List.getElem?_append_right (by omega)] at h0
      obtain ⟨v, -, hv⟩ := List.mem_map.mp (List.mem_of_getElem? h0)
      have := hleaf p
      rw [← hv] at this
      simp only [shiftL] at this
      omega
    have hj' : ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) f 0)[j p]? = some (blockLetter (Cat.plusProgram ws) Q B p) := by
      intro p hp; have := hj p hp; rwa [List.getElem?_append_left (hjl p hp)] at this
    obtain ⟨L, w, R, kd, ⟨hW, hk, -, hlet⟩, hpos⟩ := hf B ⟨e, he, h1, hrest⟩ hQ j hadj hj'
    refine ⟨L, w, R ++ W₂, kd, ⟨by rw [hW]; simp, hk, hB', fun p hp' => ?_⟩, hpos⟩
    have h0 := hlet p hp'
    rw [tgtL_tensor_zero, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1]
    exact h0
  · have hr := leavesFrom_range g (0 + leafCount f) e he
    have hjl : ∀ p < Cat.qLen ws Q, n ≤ j p := by
      intro p hp
      by_contra hjl
      have h0 := hj p hp
      rw [List.getElem?_append_left (by omega)] at h0
      have := tgtL_lt Cat ws f (List.mem_of_getElem? h0)
      rw [hleaf p] at this
      omega
    set B' : OccBlock := ⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩
    have hBe : B = shiftB (leafCount f) B' := by
      show B = ⟨B.leaf - leafCount f + leafCount f, B.port, B.off, B.rev⟩
      rw [Nat.sub_add_cancel (by omega)]
    have hocc : OccAtO Cat ws g 0 Q B' := by
      rw [← OccAtO.offset_iff g (leafCount f) Q B', ← hBe]
      rw [Nat.zero_add] at he
      exact ⟨e, he, h1, hrest⟩
    have hj' : ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) g 0)[j p - n]? = some (blockLetter (Cat.plusProgram ws) Q B' p) := by
      intro p hp
      have := hj p hp
      rw [List.getElem?_append_right (hjl p hp), hBe, blockLetter_shiftB] at this
      exact getElem?_map_shiftL_eq this
    obtain ⟨L, w, R, kd, ⟨hW, hk, -, hlet⟩, hpos⟩ := hg B' hocc hQ (fun p => j p - n) (hadj.sub n hjl) hj'
    refine ⟨W₁ ++ L, w, R, kd, ⟨by rw [hW]; simp, hk, hB', fun p hp' => ?_⟩, fun p hp' => ?_⟩
    · have h0 := hlet p hp'
      rw [tgtL_tensor_zero, pLen_append, ← hl, Nat.add_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, h0, Option.map_some, hBe,
        blockLetter_shiftB]
    · have e1 := hpos p hp'; have e2 := hjl p hp'
      rw [pLen_append, ← hl]; omega

theorem tgtL_identity (w : ℕ × Bool) :
    tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) 0 = lts 0 (Cat.plen ws w) :=
  lettersAt_fst_lts 0 _ false

theorem tgtL_cup (w : ℕ × Bool) :
    tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) w) 0 = lts 0 (Cat.plen ws w) ++ (lts 0 (Cat.plen ws w)).reverse := by
  simp only [tgtL, runTgt, List.map_append, List.map_reverse, lettersAt_fst_lts]
  rfl

theorem pLen_single (w : ℕ × Bool) : Cat.pLen ws [w] = Cat.plen ws w := by simp [PlusCatalogue.pLen]

/-- The occurrences at a leaf with one port. -/
theorem occAtO_single {d : CExpr P.R.signature} {w : ℕ × Bool} (hd : leafPorts (Cat.plusProgram ws) d = [(0, w)])
    {Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws d 0 Q B) :
    B = ⟨0, 0, B.off, B.rev⟩ ∧ (B.off, B.rev) ∈ portOccs (Cat.plusProgram ws) Q w ∧
      ∀ p, blockLetter (Cat.plusProgram ws) Q B p = (0, Cat.occPos ws Q (B.off, B.rev) p) := by
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := h
  have he' : e = (0, d) := by
    cases d <;> simp [leafPorts] at hd <;> simpa [leavesFrom] using he
  subst he'
  rw [hd, List.mem_singleton] at hbp
  subst hbp
  refine ⟨?_, hk, fun p => ?_⟩
  · obtain ⟨l, pt, o, rv⟩ := B
    simp only at h1 h2 ⊢
    rw [← h1, ← h2]
  · obtain ⟨l, pt, o, rv⟩ := B
    simp only at h1 h2 ⊢
    simp only [blockLetter, PlusCatalogue.occPos, PlusCatalogue.qLen, ← h1, ← h2, Nat.zero_add]

/-- **An identity on a port.** -/
theorem tgtCover_identity (w : ℕ × Bool) (Q : ℕ) : TgtCover Cat ws (.identity w) [w] Q := by
  intro B hB hQ j _ hj
  obtain ⟨-, hk, hbl⟩ := occAtO_single (Cat := Cat) (ws := ws) (d := .identity w) rfl hB
  refine ⟨[], w, [], (B.off, B.rev), ⟨rfl, hk, hB, fun p hp' => ?_⟩, fun p hp' => ?_⟩
  · rw [show Cat.pLen ws ([] : List (ℕ × Bool)) = 0 from rfl, Nat.zero_add, tgtL_identity, hbl, lts_getElem?,
      if_pos (runOccPos_lt Cat ws Q hk hp')]
  · have h0 := hj p hp'
    rw [tgtL_identity, hbl, lts_getElem?] at h0
    split_ifs at h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    simp [PlusCatalogue.pLen]; omega

theorem occPos_inj {Q : ℕ} {kd : ℕ × Bool} {p p' : ℕ} (hp : p < Cat.qLen ws Q) (hp' : p' < Cat.qLen ws Q)
    (h : Cat.occPos ws Q kd p = Cat.occPos ws Q kd p') : p = p' := by
  unfold PlusCatalogue.occPos at h; split at h <;> omega

/-- **A cup on a port**: its letters stand at the port and, read backwards, at its dual. -/
theorem tgtCover_cup (w : ℕ × Bool) (Q : ℕ) : TgtCover Cat ws (.cup w) [w, dualP w] Q := by
  intro B hB hQ j hadj hj
  obtain ⟨-, hk, hbl⟩ := occAtO_single (Cat := Cat) (ws := ws) (d := .cup w) rfl hB
  have hle := occ_le Cat ws hk
  set m := Cat.plen ws w
  have hlen : (lts 0 m).length = m := length_lts 0 _
  -- the letter at each place
  have first : ∀ p < Cat.qLen ws Q, j p < m → j p = Cat.occPos ws Q (B.off, B.rev) p := by
    intro p hp hjp
    have h0 := hj p hp
    rw [tgtL_cup, hbl, List.getElem?_append_left (by rw [hlen]; exact hjp), lts_getElem?, if_pos hjp] at h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    exact h0.2
  have second : ∀ p < Cat.qLen ws Q, m ≤ j p → m - 1 - (j p - m) = Cat.occPos ws Q (B.off, B.rev) p ∧ j p - m < m := by
    intro p hp hjp
    have h0 := hj p hp
    rw [tgtL_cup, hbl, List.getElem?_append_right (by rw [hlen]; exact hjp), hlen, lts_rev_getElem?] at h0
    split_ifs at h0 with h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    exact ⟨h0.2, h2⟩
  -- all the letters stand in one half
  have half : ∀ p < Cat.qLen ws Q, (j p < m ↔ j 0 < m) := by
    intro p hp
    induction p with
    | zero => exact Iff.rfl
    | succ p ih =>
      rw [← ih (by omega)]
      constructor
      · intro h1
        by_contra h2
        rcases hadj p hp with e | e
        · omega
        · have a1 := first (p + 1) hp h1
          have a2 := second p (by omega) (by omega)
          have := occPos_inj (Cat := Cat) (ws := ws) (by omega) hp (show Cat.occPos ws Q (B.off, B.rev) p = _ from by omega)
          omega
      · intro h1
        by_contra h2
        rcases hadj p hp with e | e
        · have a1 := first p (by omega) h1
          have a2 := second (p + 1) hp (by omega)
          have := occPos_inj (Cat := Cat) (ws := ws) (by omega) hp (show Cat.occPos ws Q (B.off, B.rev) p = _ from by omega)
          omega
        · omega
  by_cases hj1 : j 0 < m
  · refine ⟨[], w, [dualP w], (B.off, B.rev), ⟨rfl, hk, hB, fun p hp' => ?_⟩, fun p hp' => ?_⟩
    · have hlt := runOccPos_lt Cat ws Q hk hp'
      rw [show Cat.pLen ws ([] : List (ℕ × Bool)) = 0 from rfl, Nat.zero_add, tgtL_cup, hbl,
        List.getElem?_append_left (by rw [hlen]; exact hlt), lts_getElem?, if_pos hlt]
    · rw [first p hp' ((half p hp').mpr hj1)]; simp [PlusCatalogue.pLen]
  · have hk' := flipK_mem Cat ws hk
    refine ⟨[w], dualP w, [], Cat.flipK ws Q w (B.off, B.rev), ⟨rfl, hk', hB, fun p hp' => ?_⟩, fun p hp' => ?_⟩
    · have hlt := runOccPos_lt Cat ws Q hk' hp'
      rw [plen_dualP] at hlt
      rw [tgtL_cup, hbl, pLen_single, List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
        lts_rev_getElem?, if_pos hlt]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      simp only [PlusCatalogue.occPos, PlusCatalogue.flipK] at hlt ⊢
      cases hb : B.rev <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
        omega
    · have hjp : m ≤ j p := by have := (half p hp'); omega
      obtain ⟨a1, a2⟩ := second p hp' hjp
      rw [pLen_single]
      simp only [PlusCatalogue.occPos, PlusCatalogue.flipK] at a1 ⊢
      cases hb : B.rev <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at a1 ⊢ <;>
        omega

/-- **The identities on a list of ports.** -/
theorem tgtCover_idPorts (Q : ℕ) : ∀ ps : List (ℕ × Bool), TgtCover Cat ws (Cat.idPorts ws ps) ps Q
  | [] => tgtCover_of_nil (by
      show tgtL (Cat.plusProgram ws) (CExpr.identity (Cat.emptyAddr ws, false)) 0 = []
      rw [tgtL_identity, plen_eq, Cat.word_emptyAddr ws]; rfl)
  | [p] => tgtCover_identity p Q
  | p :: q :: ps => by
      show TgtCover Cat ws (.tensor (.identity p) (Cat.idPorts ws (q :: ps))) ([p] ++ (q :: ps)) Q
      exact (tgtCover_identity p Q).tensor (tgtCover_idPorts Q (q :: ps))
        (by rw [tgtL_identity, length_lts, pLen_single])

/-! ## The local tensors with their legs -/

/-- No node of the flattened program occurs at the leaf of a letter. -/
theorem portOccs_leafAddr_nil {a : Letter} (ha : a ∈ Cat.letters) {X : ℕ} (hX : X < Cat.n0 ws) (b : Bool) :
    portOccs (Cat.plusProgram ws) X (Cat.leafAddr ws a, b) = [] := by
  have hlg : Cat.n0 ws < Cat.leafAddr ws a := by simp only [PlusCatalogue.leafAddr]; omega
  simp only [portOccs, List.map_eq_nil_iff]
  exact subOcc_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ ha)⟩ (by omega) _

/-- The legs of a word, with markers, stand at the leaves of letters: no node of the program occurs there. -/
theorem readsAt_noOcc {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (hQn : Q < Cat.n0 ws) (i j : ℕ) :
    ∀ (w : Word) (off o : ℕ), (∀ a ∈ w, a ∈ Cat.letters) → ∀ B,
      ¬ OccAtO Cat ws (Cat.readsAt ws (Cat.legTag ws i j) off w) o Q B
  | [], off, o, _, B, ⟨e, he, _, bp, hbp, _, hk⟩ => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp
      have := occ_le Cat ws hk
      rw [plen_eq, Cat.word_emptyAddr ws, List.length_nil] at this
      omega
  | a :: rest, off, o, hw, B, ⟨e, he, h1, bp, hbp, h2, hk⟩ => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append] at he
      rcases he with he | he
      · simp only [PlusCatalogue.legTag, leavesFrom, List.mem_singleton] at he
        subst he
        simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
        rcases hbp with rfl | rfl <;>
          · rw [portOccs_leafAddr_nil (hw a List.mem_cons_self) hQn] at hk; exact absurd hk List.not_mem_nil
      · exact readsAt_noOcc hQ hQn i j rest (off + 1) _ (fun b hb => hw b (List.mem_cons_of_mem _ hb)) B
          ⟨e, he, h1, bp, hbp, h2, hk⟩

/-- **A local tensor with its legs, with markers, carries no occurrence of a node of the program.** -/
theorem wrapOcc_noOcc {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) (hQn : Q < Cat.n0 ws) (i j : ℕ)
    (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (B : OccBlock) : ¬ OccAtO Cat ws (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) 0 Q B := by
  rintro ⟨e, he, h1, bp, hbp, h2, hk⟩
  simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append] at he
  rcases he with he | (he | he)
  · exact readsAt_noOcc hQ hQn i j u 0 0 hu B ⟨e, he, h1, bp, hbp, h2, hk⟩
  · simp only [List.mem_singleton] at he
    subst he
    simp [leafPorts] at hbp
  · exact readsAt_noOcc hQ hQn i j v _ _ hv B ⟨e, he, h1, bp, hbp, h2, hk⟩

end SymPlGH.Paper.Section14Record
