module

public import SymPlGH.Paper.Section14StepsDiagReadout
public import SymPlGH.Paper.Section14StepsDiagReadoutRight
public import SymPlGH.Paper.Section14StepsBaseVectorMap

/-!
# The diagonal as a readout on the dual of a displacement wire (Section 14.4, law (B2))

For a displacement wire `𝕄 = W 𝒜` with the basis `X_g = W E_g / √d`, the forms `k_x(g) = conj X_g(x, x)` are a
readout of the side on the dual wire type `𝕄^∨` (the transposed arrays): `dualDiag_isReadoutL`, and on the right side
`dualDiag_isReadoutR`. The absorption of the own colour is the absorption for the dual displacement wire
`𝕄^* = W^* 𝒜`, whose basis is the adjoint basis, `X^*_{π(g)} = X_g^*` (`basis_dualWire_perm`); the other colour slides
through `k` because it slides through the diagonal of `𝕄`, by complex conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsOtherPassage
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem star_sqd_inv : star (sqd d)⁻¹ = (sqd d)⁻¹ := by
  rw [star_inv₀]; simp [sqd]

/-- **The basis of the dual displacement wire is the adjoint basis**: `X^*_{π(g)} = X_g^*`. -/
theorem basis_dualWire_perm (M : DisplacementWire A) (g : Fin r) :
    basis (StepsBaseVectorMap.dualWire M) (M.π g) = (basis M g)ᴴ := by
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  simp only [basis, StepsBaseVectorMap.dualWire, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    StepsCommutant.E_herm, star_sqd_inv]
  congr 1
  rw [← M.conjE g]
  simp only [← Matrix.mul_assoc]
  rw [WW, Matrix.one_mul]

/-- The forms `k_x(g) = conj X_g(x, x)`. -/
def dualDiagForm (M : DisplacementWire A) (x : ι) : Fin r → ℂ := fun g => star (basis M g x x)

theorem dualDiag_absorbs (M : DisplacementWire A) (z x : ι) :
    dualDiagForm M z ᵥ* (StepsDisplacement.pass M x z)ᵀ = if x = z then dualDiagForm M x else 0 := by
  have h := diag_absorbs (StepsBaseVectorMap.dualWire M) z x
  funext g
  have e := congrFun h (M.π g)
  have rhs : (if x = z then diagForm (StepsBaseVectorMap.dualWire M) x else 0) (M.π g) =
      (if x = z then dualDiagForm M x else 0) g := by
    by_cases hxz : x = z
    · simp only [hxz, if_true, diagForm, dualDiagForm, basis_dualWire_perm, Matrix.conjTranspose_apply]
    · simp only [hxz, if_false, Pi.zero_apply]
  rw [rhs] at e
  rw [← e]
  simp only [vecMul, dotProduct, diagForm, dualDiagForm, StepsDisplacement.pass, Matrix.of_apply,
    Matrix.transpose_apply]
  conv_rhs => rw [← Equiv.sum_comp M.π]
  simp only [basis_dualWire_perm, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Pp_map_star {C : Matrix ι ι ℂ} (yh y : ι) :
    (Pp C 1 1 y yh).map (starRingEnd ℂ) = Pp C 1 1 yh y := by
  ext z z'
  simp only [Pp, sig, Matrix.map_apply, Matrix.of_apply, map_mul, map_inv₀, Complex.conj_conj, map_natCast]
  ring

theorem Pab_map_star {C : Matrix ι ι ℂ} (z x : ι) :
    (SymPlGH.Paper.StepsSquareRange.Pab C 1 1 x z).map (starRingEnd ℂ) =
      SymPlGH.Paper.StepsSquareRange.Pab C 1 1 z x := by
  ext y y'
  simp only [SymPlGH.Paper.StepsSquareRange.Pab, SymPlGH.Paper.StepsSquareRange.rankOne,
    SymPlGH.Paper.StepsSquareRange.rho, Matrix.map_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, map_mul, map_inv₀, RCLike.star_def, Complex.conj_conj, map_natCast]
  ring

theorem map_star_of_herm {X : Type} {B : Matrix X X ℂ} (h : Bᴴ = B) : B.map (starRingEnd ℂ) = Bᵀ := by
  ext i j
  have := congrFun (congrFun h j) i
  rw [Matrix.conjTranspose_apply] at this
  simp [Matrix.map_apply, Matrix.transpose_apply, ← this]

theorem of_dualDiagForm (M : DisplacementWire A) :
    (Matrix.of (diagForm M)).map (starRingEnd ℂ) = Matrix.of (dualDiagForm M) := by
  ext x g; rfl

/-- **The conjugate diagonal is a readout of the left side on `𝕄^∨`.** -/
theorem dualDiag_isReadoutL [Nonempty ι] {C : Matrix ι ι ℂ} (h1 : (pw C 1).IsHadamard) (M : DisplacementWire A)
    (hmem : ∀ yh y g, kap C 1 1 yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    IsReadoutL C (dispType M C 1 1).dual (dualDiagForm M) := by
  refine ⟨fun z x => dualDiag_absorbs M z x, fun yh y => ?_⟩
  have h2 := (diag_isReadoutL h1 M hmem).2 y yh
  have hc := (passageArray_compression M h1 h1 hmem).herm y yh
  show Pp C 1 1 yh y * Matrix.of (dualDiagForm M) = Matrix.of (dualDiagForm M) * (compression M C 1 1 y yh)ᵀ
  rw [← Pp_map_star, ← of_dualDiagForm, ← Matrix.map_mul]
  erw [h2, Matrix.map_mul]
  exact congrArg _ (map_star_of_herm hc)

/-- **The conjugate diagonal is a readout of the right side on `𝕄^∨`.** -/
theorem dualDiag_isReadoutR [Nonempty ι] {C : Matrix ι ι ℂ} (hC : C.IsHadamard) (hm : (pw Cᵀ (-1)).IsHadamard)
    (M : DisplacementWire A)
    (hmem : ∀ yh y g, kap Cᵀ (-1) (-1) yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    IsReadoutR C (dispTypeR M C (-1) (-1)).dual (dualDiagForm M) := by
  refine ⟨fun yh y => dualDiag_absorbs M yh y, fun z x => ?_⟩
  have h2 := (diag_isReadoutR hC hm M hmem).2 x z
  have hc := (passageArray_compression M hm hm hmem).herm x z
  show SymPlGH.Paper.StepsSquareRange.Pab C 1 1 z x * Matrix.of (dualDiagForm M) =
    Matrix.of (dualDiagForm M) * (compression M Cᵀ (-1) (-1) x z)ᵀ
  rw [← Pab_map_star, ← of_dualDiagForm, ← Matrix.map_mul]
  erw [h2, Matrix.map_mul]
  exact congrArg _ (map_star_of_herm hc)

end SymPlGH.Paper.StepsWireSystem
