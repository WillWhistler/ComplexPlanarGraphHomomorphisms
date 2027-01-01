module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReps

/-!
# Occurrences at the target standing at old occurrences (Lemma 14.40, the occurrences of a written content)

`BackRep c W Q Inh T Old`: wherever the letters `T` of the old diagram that the target of `c` reads (`T` the target
of `c` carried back to the old contents) are, at the letters of an occurrence of `Q` in a port of the target, the
letters `g` of an old occurrence (`Old g`), the target of `c` has an occurrence of `Q` at those letters, chained in
`c` to an inherited one. Every content is one for its own target with its occurrences at the target inherited
(`BackRep.base`); the property passes through a rotation (`BackRep.rotE`, using the place of the occurrence at the
target of the rotation that an occurrence at the target of the content is chained to, `rot_tgt_step_at`), a
juxtaposition (`BackRep.tensor`) and a closing (`BackRep.close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **Occurrences at the target at the letters of old occurrences are chained to inherited ones** (see the head of
the file). -/
def BackRep (c : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) (Inh : OccBlock → Prop) (T : List WPos)
    (Old : (ℕ → WPos) → Prop) : Prop :=
  ∀ L w R kd g, W = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w → Old g →
    (∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (g p)) →
    ∃ TB, TgtBlockAt (Cat := Cat) (ws := ws) c W Q TB L w R kd ∧ ∃ B', Inh B' ∧ ChainO Cat ws c 0 Q TB B'

theorem pLen_cons_port (w : ℕ × Bool) (R : List (ℕ × Bool)) : Cat.pLen ws (w :: R) = Cat.plen ws w + Cat.pLen ws R := by
  simp [PlusCatalogue.pLen]

/-- An occurrence at the target stands at any place with as many letters before it. -/
theorem TgtBlockAt.move {c : CExpr P.R.signature} {W L L' R R' : List (ℕ × Bool)} {w : ℕ × Bool} {Q : ℕ}
    {TB : OccBlock} {kd : ℕ × Bool} (h : TgtBlockAt (Cat := Cat) (ws := ws) c W Q TB L' w R' kd)
    (hW : W = L ++ w :: R) (hl : Cat.pLen ws L = Cat.pLen ws L') : TgtBlockAt (Cat := Cat) (ws := ws) c W Q TB L w R kd :=
  ⟨hW, h.2.1, h.2.2.1, fun p hp => by rw [hl]; exact h.2.2.2 p hp⟩

theorem BackRep.mono {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {Inh Inh' : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop} (h : BackRep (Cat := Cat) (ws := ws) c W Q Inh T Old)
    (hI : ∀ B, Inh B → Inh' B) : BackRep (Cat := Cat) (ws := ws) c W Q Inh' T Old := by
  intro L w R kd g hW hk hg hT
  obtain ⟨TB, ht, B', hB', hch⟩ := h L w R kd g hW hk hg hT
  exact ⟨TB, ht, B', hI B' hB', hch⟩

/-- **A content and its own target**: the old occurrences at its target are occurrences of it. -/
theorem BackRep.base {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {Inh : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop}
    (h : ∀ L w R kd g, W = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w → Old g →
      (∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (g p)) →
      ∃ X, Inh X ∧ OccAtO Cat ws c 0 Q X ∧ ∀ p < Cat.qLen ws Q,
        (tgtL (Cat.plusProgram ws) c 0)[Cat.pLen ws L + Cat.occPos ws Q kd p]? =
          some (blockLetter (Cat.plusProgram ws) Q X p)) :
    BackRep (Cat := Cat) (ws := ws) c W Q Inh T Old := by
  intro L w R kd g hW hk hg hT
  obtain ⟨X, hI, hX, hl⟩ := h L w R kd g hW hk hg hT
  exact ⟨X, ⟨hW, hk, hX, hl⟩, X, hI, Relation.EqvGen.refl _⟩

/-! ## The place of an occurrence at the target of a rotation -/

section Rot

variable {x : CExpr P.R.signature} {Y C : List (ℕ × Bool)} {Q : ℕ}

/-- **An occurrence at the target of the content** is chained in the rotation to the occurrence at the target of the
rotation at the rotated place. -/
theorem rot_tgt_step_at (hQ : 0 < Cat.qLen ws Q) (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {TB : OccBlock}
    {L R : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    (ht : TgtBlockAt (Cat := Cat) (ws := ws) x (Y ++ C) Q TB L w R kd) :
    ∃ L' R' TB', TgtBlockAt (Cat := Cat) (ws := ws) (Cat.rotE ws x Y C) (C ++ Y) Q TB' L' w R' kd ∧
      ChainO Cat ws (Cat.rotE ws x Y C) 0 Q (shiftB (Cat.rotD ws Y) TB) TB' ∧
      Cat.pLen ws L' = if Cat.pLen ws L < Cat.pLen ws Y then Cat.pLen ws C + Cat.pLen ws L
        else Cat.pLen ws L - Cat.pLen ws Y := by
  obtain ⟨hW, hk, hTB, hlet⟩ := ht
  have hin := rotE_inner Cat ws (x := x) (Y := Y) (C := C)
  have hI1 : (Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y))))).length =
      Cat.pLen ws Y := by rw [length_runsLetters, idRuns_ports, pLen_dualPorts]
  have hocc : OccAtO Cat ws (Cat.rotE ws x Y C) 0 Q (shiftB (Cat.rotD ws Y) TB) :=
    occAtO_rot_x ((OccAtO.offset_iff x _ Q TB).mpr hTB)
  -- the letters of the occurrence at the first list of the composite
  have hT : ∀ p < Cat.qLen ws Q,
      (Cat.runsLetters ws (idRuns (dualPorts Y) (leafCount (Cat.cupPorts ws (dualPorts Y)))) ++
        tgtL (Cat.plusProgram ws) x (Cat.rotD ws Y) ++ Cat.runsLetters ws (idRuns Y (Cat.rotE2 ws x Y)))[
          Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p)]? =
        some (blockLetter (Cat.plusProgram ws) Q (shiftB (Cat.rotD ws Y) TB) p) := by
    intro p hp
    have h1 := hlet p hp
    have hlt := (List.getElem?_eq_some_iff.mp h1).1
    rw [List.append_assoc, List.getElem?_append_right (by omega), hI1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [tgtL_offset, List.length_map]; exact hlt), tgtL_offset, List.getElem?_map, h1]
    rfl
  rcases List.append_eq_append_iff.mp hW.symm with ⟨a', hY, hC⟩ | ⟨c', hL, hC⟩
  · -- the port lies in `Y` (or begins `C` when `a' = []`)
    cases a' with
    | nil =>
      simp only [List.append_nil] at hY
      subst hY
      -- the first port of `C`
      have hC' : C = w :: R := by simpa using hC.symm
      have hRun : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[0]? = some (Cat.rotE3 ws x Y, w, false) := by
        have e : ∀ (l : List (ℕ × Bool)) (o : ℕ), (idRuns (w :: l) o)[0]? = some (o, w, false) := by
          intro l o; cases l <;> rfl
        rw [hC', List.cons_append]; exact e _ _
      have htb := tgtBlock_rotE (C := C) hRun hk
      refine ⟨_, _, _, htb, Relation.EqvGen.rel _ _ ⟨hocc, htb.2.2.1, ?_⟩, by simp [PlusCatalogue.pLen]⟩
      refine ⟨_, _, hin, fun p hp => ⟨Cat.pLen ws Y + (Cat.pLen ws Y + Cat.occPos ws Q kd p), hT p hp, ?_⟩⟩
      have hcl : (Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y))).length = 2 * Cat.pLen ws Y := by
        rw [length_runsLetters, capRuns_ports, pLen_append, pLen_dualPorts]; omega
      have h1 := runsLetters_at hRun hk hp
      have e0 : Cat.pLen ws (((idRuns (C ++ Y) (Cat.rotE3 ws x Y)).map (·.2.1)).take 0) = 0 := by
        simp [PlusCatalogue.pLen]
      rw [e0, Nat.zero_add] at h1
      rw [List.getElem?_append_right (by omega), hcl,
        show Cat.pLen ws Y + (Cat.pLen ws Y + Cat.occPos ws Q kd p) - 2 * Cat.pLen ws Y = Cat.occPos ws Q kd p by
          omega]
      exact h1
    | cons a a'' =>
      simp only [List.cons_append, List.cons.injEq] at hC
      obtain ⟨rfl, -⟩ := hC
      set i := L.length with hi
      have hiY : i < Y.length := by rw [hY]; simp [i]
      have hYi : Y[i] = w := by simp [hY, i]
      have hLt : L = Y.take i := by rw [hY]; simp [i]
      have hk' : kd ∈ portOccs (Cat.plusProgram ws) Q Y[i] := by rw [hYi]; exact hk
      obtain ⟨R3, hR3, hp3, -, -, -, -, -, c6⟩ := rot_chain_R3 hsrc hm Q hiY hk'
      have lA : Y.length + i < (Cat.capRuns ws Y (Cat.rotEL ws x Y)).length := by rw [length_capRuns]; omega
      have hRa := List.getElem?_eq_getElem lA
      have pa : (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i].2.1 = Y[i] := by
        have := runs_port (capRuns_ports Cat ws Y _) hRa
        rw [List.getElem?_append_right (by simp [dualPorts]), show Y.length + i - (dualPorts Y).length = i by
          simp [dualPorts], List.getElem?_eq_getElem hiY] at this
        exact (Option.some.inj this).symm
      have hka : kd ∈ portOccs (Cat.plusProgram ws) Q (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i].2.1 := by
        rw [pa]; exact hk'
      have occA : OccAtO Cat ws (Cat.rotE ws x Y C) 0 Q
          (Cat.runBlock ws Q (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i] kd) :=
        (runLeaf_rot_ca Cat ws (runLeaf_capRuns Cat ws _ _ (List.getElem_mem lA))).occ Cat ws hka
      have hidx : ∀ p, Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p) =
          Cat.pLen ws (((Cat.capRuns ws Y (Cat.rotEL ws x Y)).map (·.2.1)).take (Y.length + i)) +
            Cat.occPos ws Q kd p := by
        intro p
        rw [capRuns_ports, show Y.length + i = (dualPorts Y).length + i by simp [dualPorts],
          List.take_length_add_append, pLen_append, pLen_dualPorts, ← hLt]
        omega
      have st : StepO Cat ws (Cat.rotE ws x Y C) 0 Q (shiftB (Cat.rotD ws Y) TB)
          (Cat.runBlock ws Q (Cat.capRuns ws Y (Cat.rotEL ws x Y))[Y.length + i] kd) := by
        refine ⟨_, _, hin, fun p hp => ⟨Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p), hT p hp, ?_⟩⟩
        have h1 := runsLetters_at hRa hka hp
        rw [← hidx] at h1
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
        exact h1
      have hk3 : kd ∈ portOccs (Cat.plusProgram ws) Q R3.2.1 := by rw [hp3]; exact hk'
      have hwR : R3.2.1 = w := by rw [hp3, hYi]
      have htb := tgtBlock_rotE (C := C) hR3 hk3
      rw [hwR] at htb
      refine ⟨_, _, _, htb, (Relation.EqvGen.rel _ _ ⟨hocc, occA, st⟩).trans _ _ _
        (Relation.EqvGen.symm _ _ (c6 _ hRa)), ?_⟩
      have hle := occ_le Cat ws hk
      have hYL : Cat.pLen ws Y = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws a'' := by
        rw [hY, pLen_append, pLen_cons_port]; omega
      rw [List.take_length_add_append, pLen_append, ← hLt, ite_t (by omega)]
  · -- the port lies in `C`
    set i := c'.length with hi
    have hCi : C = c' ++ w :: R := hC
    have hiC : i < C.length := by rw [hCi]; simp [i]
    have lI : i < (idRuns (C ++ Y) (Cat.rotE3 ws x Y)).length := by rw [length_idRuns, List.length_append]; omega
    have hRun := List.getElem?_eq_getElem lI
    have pI : (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[i].2.1 = w := by
      have := runs_port (idRuns_ports (C ++ Y) _) hRun
      have hw : (C ++ Y)[i]? = some w := by
        rw [List.getElem?_append_left hiC, hCi, List.getElem?_append_right (by omega)]; simp [i]
      exact Option.some.inj (this.symm.trans hw)
    have hkI : kd ∈ portOccs (Cat.plusProgram ws) Q (idRuns (C ++ Y) (Cat.rotE3 ws x Y))[i].2.1 := by
      rw [pI]; exact hk
    have htb := tgtBlock_rotE hRun hkI
    rw [pI] at htb
    have htake : (C ++ Y).take i = c' := by
      rw [List.take_append_of_le_length (by omega), hCi]; simp [i]
    refine ⟨_, _, _, htb, Relation.EqvGen.rel _ _ ⟨hocc, htb.2.2.1, ?_⟩, ?_⟩
    swap
    · rw [htake, hL, pLen_append, ite_f (by omega)]; omega
    refine ⟨_, _, hin, fun p hp => ⟨Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p), hT p hp, ?_⟩⟩
    have hcl : (Cat.runsLetters ws (Cat.capRuns ws Y (Cat.rotEL ws x Y))).length = 2 * Cat.pLen ws Y := by
      rw [length_runsLetters, capRuns_ports, pLen_append, pLen_dualPorts]; omega
    have htk : ((idRuns (C ++ Y) (Cat.rotE3 ws x Y)).map (·.2.1)).take i = c' := by
      rw [idRuns_ports, List.take_append_of_le_length (by omega), hCi]; simp [i]
    rw [List.getElem?_append_right (by rw [hL, pLen_append] at *; omega), hcl,
      show Cat.pLen ws Y + (Cat.pLen ws L + Cat.occPos ws Q kd p) - 2 * Cat.pLen ws Y =
        Cat.pLen ws (((idRuns (C ++ Y) (Cat.rotE3 ws x Y)).map (·.2.1)).take i) + Cat.occPos ws Q kd p by
          rw [htk, hL, pLen_append]; omega]
    exact runsLetters_at hRun hkI hp

/-- **Through a rotation.** -/
theorem BackRep.rotE (hQ : 0 < Cat.qLen ws Q) (hsrc : runSrc (Cat.plusProgram ws) x 0 = [])
    (hm : (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws Y + Cat.pLen ws C) {Inh : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop} (hT : T.length = Cat.pLen ws Y + Cat.pLen ws C)
    (h : BackRep (Cat := Cat) (ws := ws) x (Y ++ C) Q Inh T Old) :
    BackRep (Cat := Cat) (ws := ws) (Cat.rotE ws x Y C) (C ++ Y) Q
      (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (Cat.rotD ws Y) B₀) (T.rotate (Cat.pLen ws Y)) Old := by
  intro L' w R' kd g hW hk hg hT'
  have hle := occ_le Cat ws hk
  have hpos : ∀ p < Cat.qLen ws Q, Cat.occPos ws Q kd p < Cat.plen ws w := fun p hp => runOccPos_lt Cat ws Q hk hp
  -- the place before the rotation
  obtain ⟨L, R, hWx, hpl, hpL⟩ : ∃ L R, Y ++ C = L ++ w :: R ∧
      (∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (g p)) ∧
      Cat.pLen ws L' = (if Cat.pLen ws L < Cat.pLen ws Y then Cat.pLen ws C + Cat.pLen ws L
        else Cat.pLen ws L - Cat.pLen ws Y) := by
    have hin : ∀ (L₁ R₁ : List (ℕ × Bool)), Y = L₁ ++ w :: R₁ → L' = C ++ L₁ → ∃ L R, Y ++ C = L ++ w :: R ∧
        (∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (g p)) ∧
        Cat.pLen ws L' = (if Cat.pLen ws L < Cat.pLen ws Y then Cat.pLen ws C + Cat.pLen ws L
          else Cat.pLen ws L - Cat.pLen ws Y) := by
      intro L₁ R₁ hY hL
      have hYl : Cat.pLen ws Y = Cat.pLen ws L₁ + Cat.plen ws w + Cat.pLen ws R₁ := by
        rw [hY, pLen_append, pLen_cons_port]; omega
      refine ⟨L₁, R₁ ++ C, by rw [hY]; simp, fun p hp => ?_, by rw [hL, pLen_append, ite_t (by omega)]⟩
      have h1 := hT' p hp
      have hp' := hpos p hp
      rw [hL, pLen_append, List.getElem?_rotate (by omega), hT] at h1
      rw [show (Cat.pLen ws C + Cat.pLen ws L₁ + Cat.occPos ws Q kd p + Cat.pLen ws Y) %
        (Cat.pLen ws Y + Cat.pLen ws C) = Cat.pLen ws L₁ + Cat.occPos ws Q kd p by
          rw [show Cat.pLen ws C + Cat.pLen ws L₁ + Cat.occPos ws Q kd p + Cat.pLen ws Y =
            (Cat.pLen ws L₁ + Cat.occPos ws Q kd p) + (Cat.pLen ws Y + Cat.pLen ws C) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]] at h1
      exact h1
    rcases List.append_eq_append_iff.mp hW.symm with ⟨a', hC, hR⟩ | ⟨c', hL, hR⟩
    · cases a' with
      | nil =>
        simp only [List.append_nil] at hC
        simp only [List.nil_append] at hR
        exact hin [] R' (by simpa using hR.symm) (by simp [hC])
      | cons a a'' =>
        simp only [List.cons_append, List.cons.injEq] at hR
        obtain ⟨rfl, -⟩ := hR
        have hCl : Cat.pLen ws C = Cat.pLen ws L' + Cat.plen ws w + Cat.pLen ws a'' := by
          rw [hC, pLen_append, pLen_cons_port]; omega
        refine ⟨Y ++ L', a'', by rw [hC]; simp, fun p hp => ?_, ?_⟩
        · have h1 := hT' p hp
          have hp' := hpos p hp
          rw [List.getElem?_rotate (by omega), hT,
            Nat.mod_eq_of_lt (by omega)] at h1
          rw [pLen_append, show Cat.pLen ws Y + Cat.pLen ws L' + Cat.occPos ws Q kd p =
            Cat.pLen ws L' + Cat.occPos ws Q kd p + Cat.pLen ws Y by omega]
          exact h1
        · rw [pLen_append, ite_f (by omega)]; omega
    · exact hin c' R' hR hL
  obtain ⟨TB, ht, B', hB', hch⟩ := h L w R kd g hWx hk hg hpl
  obtain ⟨L'', R'', TB', ht', hch', hpl'⟩ := rot_tgt_step_at hQ hsrc hm ht
  refine ⟨TB', ht'.move hW (by rw [hpL, hpl']), shiftB (Cat.rotD ws Y) B', ⟨B', hB', rfl⟩, ?_⟩
  exact (Relation.EqvGen.symm _ _ hch').trans _ _ _ (chainO_rot_x (ChainO.offset hch))

end Rot

/-! ## Through a juxtaposition and a closing -/

/-- **Through a juxtaposition.** -/
theorem BackRep.tensor {f g : CExpr P.R.signature} {W₁ W₂ : List (ℕ × Bool)} {Q : ℕ} {Inh₁ Inh₂ : OccBlock → Prop}
    {T₁ T₂ : List WPos} {Old : (ℕ → WPos) → Prop} (hl : (tgtL (Cat.plusProgram ws) f 0).length = Cat.pLen ws W₁)
    (hT₁ : T₁.length = Cat.pLen ws W₁)
    (h₁ : BackRep (Cat := Cat) (ws := ws) f W₁ Q Inh₁ T₁ Old) (h₂ : BackRep (Cat := Cat) (ws := ws) g W₂ Q Inh₂ T₂ Old) :
    BackRep (Cat := Cat) (ws := ws) (.tensor f g) (W₁ ++ W₂) Q
      (fun B => Inh₁ B ∨ ∃ B₀, Inh₂ B₀ ∧ B = shiftB (leafCount f) B₀) (T₁ ++ T₂) Old := by
  intro L w R kd g' hW hk hg hT
  have hpos : ∀ p < Cat.qLen ws Q, Cat.occPos ws Q kd p < Cat.plen ws w := fun p hp => runOccPos_lt Cat ws Q hk hp
  have right : ∀ L₂, L = W₁ ++ L₂ → W₂ = L₂ ++ w :: R → ∃ TB, TgtBlockAt (Cat := Cat) (ws := ws) (.tensor f g)
      (W₁ ++ W₂) Q TB L w R kd ∧ ∃ B', (Inh₁ B' ∨ ∃ B₀, Inh₂ B₀ ∧ B' = shiftB (leafCount f) B₀) ∧
        ChainO Cat ws (.tensor f g) 0 Q TB B' := by
    intro L₂ hL hW₂
    obtain ⟨TB, ⟨-, hk', hTB, hlet⟩, B', hB', hch⟩ := h₂ L₂ w R kd g' hW₂ hk hg (fun p hp => by
      have h1 := hT p hp
      rw [hL, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hT₁, Nat.add_sub_cancel_left] at h1
      exact h1)
    have hocc' : OccAtO Cat ws (.tensor f g) 0 Q (shiftB (leafCount f) TB) := by
      apply OccAtO.tensor_right; rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB
    have hch'' : ChainO Cat ws (.tensor f g) 0 Q (shiftB (leafCount f) TB) (shiftB (leafCount f) B') := by
      apply ChainO.tensor_right; rw [Nat.zero_add]; exact ChainO.offset hch
    refine ⟨shiftB (leafCount f) TB, ⟨hW, hk', hocc', fun p hp => ?_⟩, shiftB (leafCount f) B', .inr ⟨B', hB', rfl⟩,
      hch''⟩
    have h1 := hlet p hp
    rw [hL, tgtL_tensor, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hl,
      Nat.add_sub_cancel_left, Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, h1]
    rfl
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hW₂⟩ | ⟨c', hW₁, hR⟩
  · exact right a' hL hW₂
  · cases c' with
    | nil =>
      simp only [List.append_nil] at hW₁
      exact right [] (by simp [hW₁]) (by simpa using hR.symm)
    | cons a c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      have hW1 : Cat.pLen ws W₁ = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws c'' := by
        rw [hW₁, pLen_append, pLen_cons_port]; omega
      obtain ⟨TB, ⟨-, hk', hTB, hlet⟩, B', hB', hch⟩ := h₁ L w c'' kd g' hW₁ hk hg (fun p hp => by
        have h1 := hT p hp
        have := hpos p hp
        rw [List.getElem?_append_left (by omega)] at h1
        exact h1)
      refine ⟨TB, ⟨hW, hk', hTB.tensor_left, fun p hp => ?_⟩, B', .inl hB', hch.tensor_left⟩
      have h1 := hlet p hp
      rw [tgtL_tensor, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
      exact h1

/-- **Through a closing**: an old occurrence at a port of `A` or `B` stands at the identities that end the
closing. -/
theorem BackRep.close {x : CExpr P.R.signature} {A M B : List (ℕ × Bool)} {y : ℕ × Bool} {Q : ℕ}
    {Inh : OccBlock → Prop} {T : List WPos} {Old : (ℕ → WPos) → Prop}
    (h : BackRep (Cat := Cat) (ws := ws) x (A ++ M ++ B) Q Inh T Old) (hM : Cat.pLen ws M = 2 * Cat.plen ws y)
    (hT : Cat.pLen ws A ≤ T.length) :
    BackRep (Cat := Cat) (ws := ws) (.comp x (Cat.capStepM ws A y B)) (A ++ B) Q Inh
      (T.take (Cat.pLen ws A) ++ T.drop (Cat.pLen ws A + 2 * Cat.plen ws y)) Old := by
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
  intro L w R kd g hW hk hg hT'
  have hpos : ∀ p < Cat.qLen ws Q, Cat.occPos ws Q kd p < Cat.plen ws w := fun p hp => runOccPos_lt Cat ws Q hk hp
  have hlenT : (T.take (Cat.pLen ws A)).length = Cat.pLen ws A := by rw [List.length_take]; omega
  -- a port of `B`, after `L''`
  have inB : ∀ L'', L = A ++ L'' → B = L'' ++ w :: R → ∃ TB, TgtBlockAt (Cat := Cat) (ws := ws)
      (.comp x (Cat.capStepM ws A y B)) (A ++ B) Q TB L w R kd ∧ ∃ B', Inh B' ∧
        ChainO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB B' := by
    intro L'' hL hBe
    obtain ⟨TB, ⟨-, -, hTB, hlet⟩, B', hB', hch⟩ := h (A ++ M ++ L'') w R kd g (by rw [hBe]; simp) hk hg
      (fun p hp => by
        have h1 := hT' p hp
        rw [hL, pLen_append, Nat.add_assoc, List.getElem?_append_right (by omega), hlenT, Nat.add_sub_cancel_left,
          List.getElem?_drop] at h1
        rw [pLen_append, pLen_append, hM]
        rw [show Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws L'' + Cat.occPos ws Q kd p =
          Cat.pLen ws A + 2 * Cat.plen ws y + (Cat.pLen ws L'' + Cat.occPos ws Q kd p) by omega]
        exact h1)
    have hTB' : OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB := hTB.comp_left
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
    rw [hpi] at htb
    have hLt : (A ++ B).take (A.length + L''.length) = L := by
      rw [hL, hBe, List.take_length_add_append]; simp
    refine ⟨_, htb.move hW (by rw [hLt]), B', hB', ?_⟩
    refine (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hTB', htb.2.2.1, ?_⟩)).trans _ _ _ hch.comp_left
    refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws (A ++ M ++ L'') + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
    have hRB : (idRuns B (lx + lA + 1))[L''.length]? = some Rs[A.length + L''.length] := by
      rw [← List.getElem?_eq_getElem hi, hRs, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left]
    have h1 := runsLetters_at hRB hkR hp
    have hBt : ((idRuns B (lx + lA + 1)).map (·.2.1)).take L''.length = L'' := by
      rw [idRuns_ports, hBe]; simp
    rw [hBt, ← tgtL_idPorts_runs] at h1
    rw [hS, pLen_append, pLen_append, hM, List.getElem?_append_right (by
      simp only [List.length_append, List.length_reverse, length_lts, hlA, PlusCatalogue.plen]; omega)]
    simp only [List.length_append, List.length_reverse, length_lts, hlA]
    rw [show Cat.pLen ws A + 2 * Cat.plen ws y + Cat.pLen ws L'' + Cat.occPos ws Q kd p -
      (Cat.pLen ws A + (Cat.plen ws y + Cat.plen ws y)) = Cat.pLen ws L'' + Cat.occPos ws Q kd p by
        unfold PlusCatalogue.plen; omega]
    exact h1
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hBe⟩ | ⟨c', hAe, hR⟩
  · exact inB a' hL hBe
  · cases c' with
    | nil =>
      simp only [List.append_nil] at hAe
      exact inB [] (by simp [hAe]) (by simpa using hR.symm)
    | cons a a'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      have hAl : Cat.pLen ws A = Cat.pLen ws L + Cat.plen ws w + Cat.pLen ws a'' := by
        rw [hAe, pLen_append, pLen_cons_port]; omega
      obtain ⟨TB, ⟨-, -, hTB, hlet⟩, B', hB', hch⟩ := h L w (a'' ++ M ++ B) kd g (by rw [hAe]; simp) hk hg
        (fun p hp => by
          have h1 := hT' p hp
          have := hpos p hp
          rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)] at h1
          exact h1)
      have hTB' : OccAtO Cat ws (.comp x (Cat.capStepM ws A y B)) 0 Q TB := hTB.comp_left
      have hi : L.length < Rs.length := by rw [hRs, List.length_append, hA, hAe]; simp; omega
      have hRi := List.getElem?_eq_getElem hi
      have hpi : Rs[L.length].2.1 = w := by
        have := runs_port hports hRi
        rw [List.getElem?_append_left (by rw [hAe]; simp), hAe] at this
        have e : (L ++ w :: a'')[L.length]? = some w := by simp
        exact Option.some.inj (this.symm.trans e)
      have hkR : kd ∈ portOccs (Cat.plusProgram ws) Q Rs[L.length].2.1 := by rw [hpi]; exact hk
      have htb := tgtBlock_runs htgt hports hocc hRi hkR
      rw [hpi] at htb
      have hLt : (A ++ B).take L.length = L := by rw [hAe]; simp
      refine ⟨_, htb.move hW (by rw [hLt]), B', hB', ?_⟩
      refine (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hTB', htb.2.2.1, ?_⟩)).trans _ _ _ hch.comp_left
      refine ⟨_, _, hcp, fun p hp => ⟨Cat.pLen ws L + Cat.occPos ws Q kd p, hlet p hp, ?_⟩⟩
      have hRA : (idRuns A lx)[L.length]? = some Rs[L.length] := by
        rw [← List.getElem?_eq_getElem hi, hRs, List.getElem?_append_left (by rw [hA, hAe]; simp)]
      have h1 := runsLetters_at hRA hkR hp
      have hAt : ((idRuns A lx).map (·.2.1)).take L.length = L := by rw [idRuns_ports, hAe]; simp
      rw [hAt, ← tgtL_idPorts_runs] at h1
      rw [hS, List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
      exact h1

/-! ## The optional steps and the merged content -/

theorem BackRep.rotO' {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {Inh : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop} (hQ : 0 < Cat.qLen ws Q)
    (hs : StepState (Cat := Cat) (ws := ws) x W) {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (hf : RotFits o W)
    (hT : T.length = Cat.pLen ws W) (h : BackRep (Cat := Cat) (ws := ws) x W Q Inh T Old) :
    BackRep (Cat := Cat) (ws := ws) (Cat.rotO ws o x) (rotOPorts o W) Q
      (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (Cat.rotOShift ws o) B₀) (T.rotate (Cat.rotOLen ws o)) Old := by
  cases o with
  | none =>
    have e : T.rotate (Cat.rotOLen ws none) = T := by simp [PlusCatalogue.rotOLen]
    rw [e]
    exact h.mono fun B hB => ⟨B, hB, rfl⟩
  | some YC =>
    have hW := hf YC rfl
    have hm := hs.rotLen hf YC rfl
    subst hW
    exact BackRep.rotE hQ hs.1 hm (by rw [hT, pLen_append]) h

theorem BackRep.closeO' {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {Inh : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop}
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (hf : CloseFits (Cat := Cat) (ws := ws) o W)
    (hT : T.length = Cat.pLen ws W) (h : BackRep (Cat := Cat) (ws := ws) x W Q Inh T Old) :
    BackRep (Cat := Cat) (ws := ws) (Cat.closeO ws o x) (closeOPorts o W) Q Inh (closeOTgt Cat ws o T) Old := by
  cases o with
  | none => exact h
  | some t =>
    obtain ⟨M, hW, hM⟩ := hf t rfl
    subst hW
    exact BackRep.close h hM (by rw [hT, pLen_append, pLen_append]; omega)

/-- **An occurrence at the target at the letters of an old occurrence is chained to an inherited one.** -/
theorem BackRep.chain {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {Inh : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop} (hQ : 0 < Cat.qLen ws Q)
    (h : BackRep (Cat := Cat) (ws := ws) x W Q Inh T Old) {L R : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    {TB : OccBlock} (ht : TgtBlockAt (Cat := Cat) (ws := ws) x W Q TB L w R kd) {g : ℕ → WPos} (hg : Old g)
    (hT : ∀ p < Cat.qLen ws Q, T[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some (g p)) :
    ∃ B', Inh B' ∧ ChainO Cat ws x 0 Q TB B' := by
  obtain ⟨TB₀, ht₀, B', hB', hch⟩ := h L w R kd g ht.1 ht.2.1 hg hT
  have e : TB = TB₀ := by
    have h1 := ht.2.2.2 0 hQ
    rw [ht₀.2.2.2 0 hQ] at h1
    exact blockLetter_zero_inj (ws := Cat.plusProgram ws) hQ ht.2.2.1 ht₀.2.2.1 (Option.some.inj h1).symm
  subst e
  exact ⟨B', hB', hch⟩

variable {fB fD : ℕ} {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}

theorem pLen_rotOPorts {W : List (ℕ × Bool)} {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (hf : RotFits o W) :
    Cat.pLen ws (rotOPorts o W) = Cat.pLen ws W := by
  cases o with
  | none => rfl
  | some YC => rw [hf YC rfl]; simp only [rotOPorts, pLen_append]; omega

/-- **The old occurrences at the target of the juxtaposition of the two rotated contents.** -/
theorem merge_backT {WB WD : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {TB TD : List WPos}
    {Old : (ℕ → WPos) → Prop}
    (sB : StepState (Cat := Cat) (ws := ws) xB WB) (sD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD) (lB : TB.length = Cat.pLen ws WB) (lD : TD.length = Cat.pLen ws WD)
    (bB : BackRep (Cat := Cat) (ws := ws) xB WB Q (OccAtO Cat ws xB 0 Q) TB Old)
    (bD : BackRep (Cat := Cat) (ws := ws) xD WD Q (OccAtO Cat ws xD 0 Q) TD Old) :
    BackRep (Cat := Cat) (ws := ws) (mgT Cat ws xB xD o₁ o₂) (rotOPorts o₁ WB ++ rotOPorts o₂ WD) Q
      (MgInhT Cat ws xB xD o₁ o₂ Q) (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂)) Old :=
  BackRep.tensor (sB.rotO h₁).2 (by rw [List.length_rotate, lB, pLen_rotOPorts h₁])
    (bB.rotO' hQ sB h₁ lB) (bD.rotO' hQ sD h₂ lD)

theorem length_closeOTgt {W : List (ℕ × Bool)} {T : List WPos}
    {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} (hf : CloseFits (Cat := Cat) (ws := ws) o W)
    (hT : T.length = Cat.pLen ws W) : (closeOTgt Cat ws o T).length = Cat.pLen ws (closeOPorts o W) := by
  cases o with
  | none => exact hT
  | some t =>
    obtain ⟨M, hW, hM⟩ := hf t rfl
    rw [hW, pLen_append, pLen_append] at hT
    simp only [closeOTgt, closeOPorts, List.length_append, List.length_take, List.length_drop, pLen_append]
    omega

/-- **The old occurrences at the target after the first closing and the last rotation.** -/
theorem merge_back5 {WB WD : List (ℕ × Bool)} {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {TB TD : List WPos}
    {Old : (ℕ → WPos) → Prop}
    (sB : StepState (Cat := Cat) (ws := ws) xB WB) (sD : StepState (Cat := Cat) (ws := ws) xD WD)
    (h₁ : RotFits o₁ WB) (h₂ : RotFits o₂ WD)
    (h₃ : CloseFits (Cat := Cat) (ws := ws) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
    (h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
    (lB : TB.length = Cat.pLen ws WB) (lD : TD.length = Cat.pLen ws WD)
    (bB : BackRep (Cat := Cat) (ws := ws) xB WB Q (OccAtO Cat ws xB 0 Q) TB Old)
    (bD : BackRep (Cat := Cat) (ws := ws) xD WD Q (OccAtO Cat ws xD 0 Q) TD Old) :
    BackRep (Cat := Cat) (ws := ws) (mgZ5 Cat ws xB xD o₁ o₂ o₅ o₃)
      (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))) Q
      (MgInh5 Cat ws xB xD o₁ o₂ o₅ o₃ Q)
      ((closeOTgt Cat ws o₃ (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂))).rotate
        (Cat.rotOLen ws o₅)) Old := by
  have sT := (sB.rotO h₁).tensor (sD.rotO h₂)
  have lT : (TB.rotate (Cat.rotOLen ws o₁) ++ TD.rotate (Cat.rotOLen ws o₂)).length =
      Cat.pLen ws (rotOPorts o₁ WB ++ rotOPorts o₂ WD) := by
    rw [List.length_append, List.length_rotate, List.length_rotate, lB, lD, pLen_append, pLen_rotOPorts h₁,
      pLen_rotOPorts h₂]
  have b3 := (merge_backT (o₁ := o₁) (o₂ := o₂) hQ sB sD h₁ h₂ lB lD bB bD).closeO' h₃ lT
  exact (b3.rotO' hQ (sT.closeO h₃) h₅ (length_closeOTgt h₃ lT)).mono fun B ⟨B₀, hB₀, hB⟩ => ⟨B₀, .inl hB₀, hB⟩

end SymPlGH.Paper.Section14Record
