module

public import SymPlGH.Paper.OrderEightSteps.Base

/-!
# The real cores with at most four twin classes (Lemma 50.28)

**Lemma 50.28.** A matrix of the lemma whose core is `J`, `H`, `Hyp` or `I`, and whose values of
`F₁` and `F₃` are torsion, is of group type.

For `J` every matrix `D J D` is of group type. For the other three cores the proof is the finite
check over the phases at each order: every `δ` whose values of `F₃` and `F₁` are torsion passes the
test of the form (Q) on its moments of degrees one and two (`gtST`), which gives group type.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH

/-- The check over the core H2 at order 2, with the tests F₃ and F₁. -/
theorem checkRealH2_2 : phaseCheck (n := 2) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 2)) = true := by
  decide +kernel

/-- Group type over the core H2 at order 2. -/
theorem phasesRealH2_2 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 2 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [2, 0, 0, 0, 0, 0] 2 2))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 2 0 0 0 0 0 2) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealH2_2
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 2) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

/-- The check over the core H2 at order 4, with the tests F₃ and F₁. -/
theorem checkRealH2_4 : phaseCheck (n := 4) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 4)) = true := by
  decide +kernel

/-- Group type over the core H2 at order 4. -/
theorem phasesRealH2_4 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 4 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [2, 0, 0, 0, 0, 0] 2 4))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 2 0 0 0 0 0 2) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealH2_4
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 4) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

/-- The check over the core H2 at order 6, with the tests F₃ and F₁. -/
theorem checkRealH2_6 : phaseCheck (n := 6) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 6)) = true := by
  decide +kernel

/-- Group type over the core H2 at order 6. -/
theorem phasesRealH2_6 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 6 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [2, 0, 0, 0, 0, 0] 2 6))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 2 0 0 0 0 0 2) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealH2_6
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 6) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨3, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

theorem checkRealH2_8_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealH2_8_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core H2 at order 8, with the tests F₃ and F₁. -/
theorem checkRealH2_8 : phaseCheck (n := 8) (coreN 2 0 0 0 0 0 2) false (gtST (xorAdd 2) (id) (classCode 2 8)) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkRealH2_8_00 checkRealH2_8_01) (allVec_cons checkRealH2_8_02 checkRealH2_8_03)) (allVec_cons (allVec_cons checkRealH2_8_04 checkRealH2_8_05) (allVec_cons checkRealH2_8_06 checkRealH2_8_07))) (allVec_cons (allVec_cons (allVec_cons checkRealH2_8_08 checkRealH2_8_09) (allVec_cons checkRealH2_8_10 checkRealH2_8_11)) (allVec_cons (allVec_cons checkRealH2_8_12 checkRealH2_8_13) (allVec_cons checkRealH2_8_14 checkRealH2_8_15)))) checkRealH2_8_half

/-- Group type over the core H2 at order 8. -/
theorem phasesRealH2_8 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 8 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [2, 0, 0, 0, 0, 0] 2 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 2 0 0 0 0 0 2) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealH2_8
    (gtST_sound eH2 (by decide +kernel) (by decide +kernel) (classCode 2 8) (by decide +kernel) formH2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨4, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

/-- The check over the core Hyp at order 4, with the tests F₃ and F₁. -/
theorem checkRealHyp_4 : phaseCheck (n := 4) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 4)) = true := by
  decide +kernel

/-- Group type over the core Hyp at order 4. -/
theorem phasesRealHyp_4 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 4 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [0, 2, 0, 0, 0, 0] 4 4))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 0 2 0 0 0 0 4) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealHyp_4
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 4) (by decide +kernel) formHyp
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

theorem checkRealHyp_8_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealHyp_8_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core Hyp at order 8, with the tests F₃ and F₁. -/
theorem checkRealHyp_8 : phaseCheck (n := 8) (coreN 0 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkRealHyp_8_00 checkRealHyp_8_01) (allVec_cons checkRealHyp_8_02 checkRealHyp_8_03)) (allVec_cons (allVec_cons checkRealHyp_8_04 checkRealHyp_8_05) (allVec_cons checkRealHyp_8_06 checkRealHyp_8_07))) (allVec_cons (allVec_cons (allVec_cons checkRealHyp_8_08 checkRealHyp_8_09) (allVec_cons checkRealHyp_8_10 checkRealHyp_8_11)) (allVec_cons (allVec_cons checkRealHyp_8_12 checkRealHyp_8_13) (allVec_cons checkRealHyp_8_14 checkRealHyp_8_15)))) checkRealHyp_8_half

/-- Group type over the core Hyp at order 8. -/
theorem phasesRealHyp_8 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 8 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [0, 2, 0, 0, 0, 0] 4 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 0 2 0 0 0 0 4) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealHyp_8
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 8) (by decide +kernel) formHyp
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

/-- The check over the core I2 at order 4, with the tests F₃ and F₁. -/
theorem checkRealI2_4 : phaseCheck (n := 4) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 4)) = true := by
  decide +kernel

/-- Group type over the core I2 at order 4. -/
theorem phasesRealI2_4 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 4 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [2, 2, 0, 0, 0, 0] 4 4))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 2 2 0 0 0 0 4) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealI2_4
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 4) (by decide +kernel) formI2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

theorem checkRealI2_8_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkRealI2_8_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core I2 at order 8, with the tests F₃ and F₁. -/
theorem checkRealI2_8 : phaseCheck (n := 8) (coreN 2 2 0 0 0 0 4) false (gtST (xorAdd 4) (id) (classCode 4 8)) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkRealI2_8_00 checkRealI2_8_01) (allVec_cons checkRealI2_8_02 checkRealI2_8_03)) (allVec_cons (allVec_cons checkRealI2_8_04 checkRealI2_8_05) (allVec_cons checkRealI2_8_06 checkRealI2_8_07))) (allVec_cons (allVec_cons (allVec_cons checkRealI2_8_08 checkRealI2_8_09) (allVec_cons checkRealI2_8_10 checkRealI2_8_11)) (allVec_cons (allVec_cons checkRealI2_8_12 checkRealI2_8_13) (allVec_cons checkRealI2_8_14 checkRealI2_8_15)))) checkRealI2_8_half

/-- Group type over the core I2 at order 8. -/
theorem phasesRealI2_8 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 8 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [2, 2, 0, 0, 0, 0] 4 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M :=
  isOfGroupType_of_check (Kn := coreN 2 2 0 0 0 0 4) hM h00 hσ
    (by funext x y; revert x y; decide +kernel) hK checkRealI2_8
    (gtST_sound eV4 (by decide +kernel) (by decide +kernel) (classCode 4 8) (by decide +kernel) formI2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩)
      (by decide) (by decide +kernel)) h3 h1 (fun h => absurd h (by decide))

/-- The core `J`: every matrix of the lemma with the core `J` is of group type. -/
theorem phasesRealJ {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C} {n : ℕ} [NeZero n]
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin n ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [0, 0, 0, 0, 0, 0] 1 n)) : IsOfGroupType M := by
  obtain ⟨δ, -, hsub⟩ := exists_delta hM h00 hσ (Kx := coreKx [0, 0, 0, 0, 0, 0] 1 n) hK
  have := (equivalentHere_submatrix M σ).isOfGroupType
  rw [hsub] at this
  exact this (isOfGroupType_J δ)

/-- **The real cores with at most four twin classes** (Lemma 50.28). Let `M` be a matrix of the
lemma (`M(o, o) = 1`, order `n ≤ 8`) whose core is `J`, `H`, `Hyp` or `I`, its colours labelled by
`σ` as in Theorem 50.23 (every label belongs to `n / m` colours). If its values of `F₁` and `F₃`
are torsion, then `M` is of group type. -/
theorem phases_real {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) {n : ℕ} [NeZero n] (hn : n ≤ 8)
    {b : List (ZMod 4)} {m : ℕ}
    (hb : (b, m) ∈ [([0, 0, 0, 0, 0, 0], 1), ([2, 0, 0, 0, 0, 0], 2), ([0, 2, 0, 0, 0, 0], 4),
      ([2, 2, 0, 0, 0, 0], 4)]) (hmn : m ∣ n)
    (σ : Fin n ≃ C) (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore b m n))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    IsOfGroupType M := by
  have hn0 : 0 < n := NeZero.pos n
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact phasesRealJ hM h00 σ hσ hK

  · interval_cases n
    · exact absurd hmn (by decide)
    · exact phasesRealH2_2 hM h00 σ hσ hK h1 h3
    · exact absurd hmn (by decide)
    · exact phasesRealH2_4 hM h00 σ hσ hK h1 h3
    · exact absurd hmn (by decide)
    · exact phasesRealH2_6 hM h00 σ hσ hK h1 h3
    · exact absurd hmn (by decide)
    · exact phasesRealH2_8 hM h00 σ hσ hK h1 h3

  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesRealHyp_4 hM h00 σ hσ hK h1 h3
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesRealHyp_8 hM h00 σ hσ hK h1 h3

  · interval_cases n
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesRealI2_4 hM h00 σ hσ hK h1 h3
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact phasesRealI2_8 hM h00 σ hσ hK h1 h3


end SymPlGH.Paper.OrderEightSteps
