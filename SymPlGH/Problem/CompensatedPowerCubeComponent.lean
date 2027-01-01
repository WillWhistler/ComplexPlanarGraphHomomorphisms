module

public import SymPlGH.Problem.CompensatedPowerClassReadout

/-!
# The compensated power on a fixed cube support component

Zero entries between different support components remove all
out-of-component intermediate classes from the series sum. The
given modulus-square chart then identifies the paid class readout
with the compensated positive cube power.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Matrix Classical

/-- Read a representative Gram component in a fixed cube chart.
The ambient Gram preserves the named partition and the chart
describes the squared modulus on that one component. -/
theorem representativePowerCompensatedSquare_eq_cubeComponent
    {I P : Type*} [Fintype I] (N : Matrix I I ℂ)
    (component : I → P) (selected : P)
    (preserves : ∀ i j, component i ≠ component j → N i j = 0)
    {d : ℕ} (chart : Cube d ≃ {i : I // component i = selected})
    (r : Fin d → ℝ)
    (modulus : ∀ x y, ((‖N (chart x).val (chart y).val‖ ^ 2 : ℝ) : ℂ) = cubePositiveKernel r x y)
    (n : ℕ) (x y : Cube d) :
    let phase : Matrix (Cube d) (Cube d) ℂ :=
      fun i j => N (chart i).val (chart j).val / (‖N (chart i).val (chart j).val‖ : ℂ)
    representativePowerCompensatedSquare N n (chart x).val (chart y).val =
      compensatedCubePowerSquare phase r n x y := by
  let B := {i : I // component i = selected}
  let i := (chart x).val
  let j := (chart y).val
  let phaseFull : Matrix I I ℂ := fun a b => N a b / (‖N a b‖ : ℂ)
  let phase : Matrix (Cube d) (Cube d) ℂ := fun a b => phaseFull (chart a).val (chart b).val
  let L : Matrix I I ℂ := fun a b => ((‖N a b‖ ^ 2 : ℝ) : ℂ) ^ n
  have compare : N ⊙ (representativeModulusTable N).map Inv.inv = phaseFull := by
    ext a b
    exact (div_eq_mul_inv _ _).symm
  change phaseCompensatedClassSquare (N ⊙ (representativeModulusTable N).map Inv.inv) L i j =
    compensatedCubePowerSquare phase r n x y
  rw [compare]
  let factor (z : I) := (phaseFull i z * L i z) * (phaseFull z j * L z j)
  let cubeFactor (z : Cube d) :=
    (phase x z * cubePositiveKernel r x z ^ n) * (phase z y * cubePositiveKernel r z y ^ n)
  change (phaseFull i j)⁻¹ * ∑ z : I, factor z =
    (phase x y)⁻¹ * ∑ z : Cube d, cubeFactor z
  change (phase x y)⁻¹ * ∑ z : I, factor z =
    (phase x y)⁻¹ * ∑ z : Cube d, cubeFactor z
  apply congrArg ((phase x y)⁻¹ * ·)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z : I => component z = selected) factor]
  have outside (z : {a : I // component a ≠ selected}) : factor z.val = 0 := by
    have no : component i ≠ component z.val := by
      intro same
      exact z.property (same.symm.trans (chart x).property)
    have e := preserves i z.val no
    simp [factor, phaseFull, e]
  rw [Finset.sum_eq_zero (fun z _ => outside z), add_zero]
  apply Fintype.sum_equiv chart.symm
  intro z
  have left : chart (chart.symm z) = z := chart.apply_symm_apply z
  have ambient (k : Cube d) : factor (chart k).val = cubeFactor k := by
    change (phase x k * L i (chart k).val) * (phase k y * L (chart k).val j) = _
    unfold L cubeFactor
    change (phase x k * (((‖N (chart x).val (chart k).val‖ ^ 2 : ℝ) : ℂ) ^ n)) *
      (phase k y * (((‖N (chart k).val (chart y).val‖ ^ 2 : ℝ) : ℂ) ^ n)) = _
    rw [modulus, modulus]
  simpa only [left] using ambient (chart.symm z)

end SymPlGH.TwoSorted
