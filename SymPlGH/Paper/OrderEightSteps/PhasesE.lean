module

public import SymPlGH.Paper.OrderEightSteps.Forms

/-!
# The cores `E_j` (Lemma 50.31)

**Lemma 50.31.** A matrix of the lemma with the core `E_j`, `j ∈ ℤ/4`, whose values of `F₁` and
`F₃` are torsion has the phases `θ x = i ^ ω(x) (-1) ^ σ(x)` of the form (PE):
`ω = x₀ x₁ + α x₀ + β x₁`, `σ = x₀ x₂ + c x₂ + σ₀` with bits `α, β, c` and a function `σ₀` of
`x₀, x₁` with `σ₀(0) = 0`. Each of the thirty-two matrices `C^{ε,j',k,l}` is, after the relabelling
`(x₀, x₁, x₂) ↦ (x₁, x₀, x₂ + x₀)` of its colours, a matrix with the core `E₁` for `ε = 1` and `E₃`
for `ε = -1`.

The first part is the finite check over the phases, with the tests `F₃` and `F₁`, for each `j`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH

theorem checkE0_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE0_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE0_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E0, with the tests F₃ and F₁. -/
theorem checkE0 : phaseCheck (n := 8) (coreN 0 1 2 2 0 0 8) false (testE) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkE0_00 checkE0_01) (allVec_cons checkE0_02 checkE0_03)) (allVec_cons (allVec_cons checkE0_04 checkE0_05) (allVec_cons checkE0_06 checkE0_07))) (allVec_cons (allVec_cons (allVec_cons checkE0_08 checkE0_09) (allVec_cons checkE0_10 checkE0_11)) (allVec_cons (allVec_cons checkE0_12 checkE0_13) (allVec_cons checkE0_14 checkE0_15)))) checkE0_half

theorem checkE1_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE1_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE1_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E1, with the tests F₃ and F₁. -/
theorem checkE1 : phaseCheck (n := 8) (coreN 1 1 2 2 0 0 8) false (testE) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkE1_00 checkE1_01) (allVec_cons checkE1_02 checkE1_03)) (allVec_cons (allVec_cons checkE1_04 checkE1_05) (allVec_cons checkE1_06 checkE1_07))) (allVec_cons (allVec_cons (allVec_cons checkE1_08 checkE1_09) (allVec_cons checkE1_10 checkE1_11)) (allVec_cons (allVec_cons checkE1_12 checkE1_13) (allVec_cons checkE1_14 checkE1_15)))) checkE1_half

theorem checkE2_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE2_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE2_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E2, with the tests F₃ and F₁. -/
theorem checkE2 : phaseCheck (n := 8) (coreN 2 1 2 2 0 0 8) false (testE) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkE2_00 checkE2_01) (allVec_cons checkE2_02 checkE2_03)) (allVec_cons (allVec_cons checkE2_04 checkE2_05) (allVec_cons checkE2_06 checkE2_07))) (allVec_cons (allVec_cons (allVec_cons checkE2_08 checkE2_09) (allVec_cons checkE2_10 checkE2_11)) (allVec_cons (allVec_cons checkE2_12 checkE2_13) (allVec_cons checkE2_14 checkE2_15)))) checkE2_half

theorem checkE3_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkE3_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkE3_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core E3, with the tests F₃ and F₁. -/
theorem checkE3 : phaseCheck (n := 8) (coreN 3 1 2 2 0 0 8) false (testE) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkE3_00 checkE3_01) (allVec_cons checkE3_02 checkE3_03)) (allVec_cons (allVec_cons checkE3_04 checkE3_05) (allVec_cons checkE3_06 checkE3_07))) (allVec_cons (allVec_cons (allVec_cons checkE3_08 checkE3_09) (allVec_cons checkE3_10 checkE3_11)) (allVec_cons (allVec_cons checkE3_12 checkE3_13) (allVec_cons checkE3_14 checkE3_15)))) checkE3_half


section Lemma

variable {C : Type} [Fintype C]

theorem phasesE_of {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1)
    {j : ZMod 4} {Kn : Fin 8 → Fin 8 → ℕ} (hKn : coreKx [j, 1, 2, 2, 0, 0] 8 8 = castK Kn)
    (hc : phaseCheck Kn false testE = true)
    (σ : Fin 8 ≃ C) (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    ∃ α β c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
      FormE (fun x => M (σ x) o) α β c σ₀ := by
  obtain ⟨s, t, hθ, -, hP⟩ := labelled_check (Kx := coreKx [j, 1, 2, 2, 0, 0] 8 8) hM h00 hσ hKn
    hK hc h3 h1 (fun h => absurd h (by decide))
  exact formE_of_test hθ hP

/-- **The cores `E_j`** (Lemma 50.31, first part). Let `M` be a matrix of the lemma
(`M(o, o) = 1`) with the core `E_j`, `j ∈ ℤ/4`, its colours labelled by `σ` as in Theorem 50.23,
with the phases `θ x = M(σ x, o) = i ^ ω(x) (-1) ^ σ(x)`, whose values of `F₁` and `F₃` are torsion.
Then there are bits `α, β, c` and a function `σ₀` of `x₀, x₁` with `σ₀(0) = 0` such that `ω` and
`σ` are of the form (PE). -/
theorem phases_E {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1)
    (j : ZMod 4) (σ : Fin 8 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h3 : HasTorsionRatios (pathValue M)) :
    ∃ α β c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
      FormE (fun x => M (σ x) o) α β c σ₀ := by
  fin_cases j
  · exact phasesE_of hM h00 (by funext x y; revert x y; decide +kernel) checkE0 σ hσ hK h1 h3
  · exact phasesE_of hM h00 (by funext x y; revert x y; decide +kernel) checkE1 σ hσ hK h1 h3
  · exact phasesE_of hM h00 (by funext x y; revert x y; decide +kernel) checkE2 σ hσ hK h1 h3
  · exact phasesE_of hM h00 (by funext x y; revert x y; decide +kernel) checkE3 σ hσ hK h1 h3

end Lemma

/-- **The cores of the thirty-two matrices** (Lemma 50.31, second part). Each of the matrices
`C^{ε,j',k,l}`, `ε = (-1)^e`, is, after the relabelling `(x₀, x₁, x₂) ↦ (x₁, x₀, x₂ + x₀)` of its
colours (`familyRelabel`: the label `(x₀, x₁, x₂)` is the colour with the bits
`(x₁, x₀, x₂ + x₁)`), a matrix with the core `E₁` for `ε = 1` and `E₃` for `ε = -1`. -/
theorem family_cores_E (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    familyRelabel 0 = 0 ∧
      IsLabelledCore (family e j k l) 0 familyRelabel
        (canonicalCore [if e = 0 then 1 else 3, 1, 2, 2, 0, 0] 8 8) := by
  refine ⟨by decide, fun x y => ?_⟩
  rw [family, rowNormalised_ofExponents]
  show cpow _ = cpow _
  congr 1
  revert e j k l x y
  decide +kernel

end SymPlGH.Paper.OrderEightSteps
