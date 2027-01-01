module

public import SymPlGH.Paper.Section15BundlesLabelsActDef
public import SymPlGH.Evaluation.Odd.Structure.FineHostCentre

/-!
# Lemma 15.61: the matrices of the coordinates of the doubled wire are multiplicative

The matrices `ŵ = f^{-1/2} χ(w)` of the coordinates of the doubled wire (`loopHat`) are multiplicative for the
product `m` of the doubled wire: `ŵ ŵ' = Σ_u m(u; w, w') û` (`loopHat_mul`), `χ` carrying `m` to `f^{-1/2}` times
the product of matrices (Lemma 15.61); for the other order of the letters by the adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The vector of `F_R ⊗ F_L` at a coordinate of the doubled wire. -/
def loopUnitVec (z : stringWire d (loopWord true)) : Matrix (T × S) Unit ℂ :=
  Matrix.of fun u _ => if u = (z.1, z.2.1) then 1 else 0

theorem fineHostMat_loopUnitVec (z : stringWire d (loopWord true)) :
    fineHostMat CR CL (loopUnitVec d z) = loopHat d true z := by
  unfold fineHostMat loopUnitVec
  simp only [Matrix.of_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem loopHat_mul_true (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    (w w' : stringWire d (loopWord true)) :
    loopHat d true w * loopHat d true w' = ∑ u, loopMul d true u (w, w') • loopHat d true u := by
  have had : Hc.IsHadamard := X.core ▸ X.hadamard
  have key := fineHostMat_mul CR CL F G had (loopUnitVec d w) (loopUnitVec d w')
  rw [fineHostMat_loopUnitVec, fineHostMat_loopUnitVec] at key
  rw [← key, fineHostMat]
  conv_rhs => rw [← Equiv.sum_comp (loopPair d true).symm, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
  have hL : loopHat d true ((loopPair d true).symm (ψ, φ)) = fineColumnCorner CL ψ * fineRowCorner CR φ := rfl
  rw [hL, fineHostMultiplication_apply]
  congr 1
  have tw : finePass d false true = (doubleFineFourCycle CR CL).map (starRingEnd ℂ) := d.twist
  simp only [loopUnitVec, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [loopMul_apply, ← tw]
  simp only [Prod.mk.injEq]
  rfl

/-- The two orders of the doubled wire: `e_φ ⊗ e_ψ ↦ e_ψ ⊗ e_φ`. -/
def loopOrderSwap : stringWire d (loopWord false) ≃ stringWire d (loopWord true) :=
  (loopPair d false).trans ((Equiv.prodComm _ _).trans (loopPair d true).symm)

theorem loopHat_false_eq (z : stringWire d (loopWord false)) :
    loopHat d false z = (loopHat d true (loopOrderSwap d z))ᴴ := by
  show fineRowCorner CR z.1 * fineColumnCorner CL z.2.1 =
    (fineColumnCorner CL z.2.1 * fineRowCorner CR z.1)ᴴ
  rw [Matrix.conjTranspose_mul, fineRowCorner_hermitian, fineColumnCorner_hermitian]

theorem loopMul_false_apply_swap (u w w' : stringWire d (loopWord false)) :
    loopMul d false u (w, w') =
      star (loopMul d true (loopOrderSwap d u) (loopOrderSwap d w', loopOrderSwap d w)) := by
  have back : finePass d true false = (finePass d false true)ᴴ := finePass_adjoint_of_ne d (by decide) |>.symm
  rw [loopMul_apply, loopMul_apply]
  show (if u.1 = w.1 ∧ u.2.1 = w'.2.1 then finePass d true false (u.1, u.2.1) (w.2.1, w'.1) else 0) =
    star (if u.2.1 = w'.2.1 ∧ u.1 = w.1 then finePass d false true (u.2.1, u.1) (w'.1, w.2.1) else 0)
  rw [back, Matrix.conjTranspose_apply, finePass_reflect d false true (w.2.1, w'.1) (u.1, u.2.1)]
  by_cases h1 : u.1 = w.1 <;> by_cases h2 : u.2.1 = w'.2.1 <;> simp [h1, h2]

/-- **The matrices of the coordinates of the doubled wire are multiplicative** (Lemma 15.61): `ŵ ŵ' = Σ_u m(u; w, w') û`,
`χ` carrying the product `m` of the doubled wire to `f^{-1/2}` times the product of matrices; for `b = false` by the
adjoint, the passage of `F_R` through `F_L` being the inverse of the passage of `F_L` through `F_R`. -/
theorem loopHat_mul (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)
    (w w' : stringWire d (loopWord b)) :
    loopHat d b w * loopHat d b w' = ∑ u, loopMul d b u (w, w') • loopHat d b u := by
  cases b with
  | true => exact loopHat_mul_true d F G w w'
  | false =>
      rw [loopHat_false_eq, loopHat_false_eq, ← Matrix.conjTranspose_mul, loopHat_mul_true d F G,
        Matrix.conjTranspose_sum, ← Equiv.sum_comp (loopOrderSwap d)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.conjTranspose_smul, loopHat_false_eq, loopMul_false_apply_swap]

end Hat

end SymPlGH.Paper.Section15Steps
