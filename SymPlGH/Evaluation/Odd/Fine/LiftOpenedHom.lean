module

public import SymPlGH.Evaluation.Odd.Fine.LiftCodeCable
public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total-zero projections as natural maps of the strand carriers (Section 15)

See Section 15.

A matrix commuting with a passage blockwise is a map of carriers (`blocks_of_comm`). So the vacuum
projection is a natural map of the strand carrier (`vacuumProj_hom`), and the total-zero projection
`P_DD` a natural map of the tensor of the strand carrier with itself (`totalZeroPair_hom`), by the
naturality for the code passages (`pass_vacuumProj`, `passCable_totalZeroPair`). Their openings at a
component are therefore bimodule maps of the opened strand and of the opened pair (`carrierHom`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

/-- A matrix commuting with a passage `T (1 ⊗ M) = (M ⊗ 1) T` commutes with its blocks. -/
theorem blocks_of_comm {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (T : Matrix (Y × U) (U × Y) ℂ) (M : Matrix Y Y ℂ)
    (h : T * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * T) (a b : U) :
    passageBlock T a b * M = M * passageBlock T a b := by
  ext y z
  have e := congrFun (congrFun h (y, a)) (b, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at e
  simp only [Matrix.mul_apply, passageBlock]
  rw [Finset.sum_comm] at e
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using e

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The vacuum projection is a natural map of the strand carrier.** -/
theorem vacuumProj_hom (p : Bool) :
    CodeFamily.Carrier.Hom (d.strandCarrier p) (d.strandCarrier p) (d.vacuumProj p) :=
  fun c a b => blocks_of_comm (d.pass c p) (d.vacuumProj p) (d.pass_vacuumProj c p) a b

/-- **The total-zero projection of `D D` is a natural map of the tensor of the strand carrier.** -/
theorem totalZeroPair_hom (p : Bool) :
    CodeFamily.Carrier.Hom ((d.strandCarrier p).tensor (d.strandCarrier p))
      ((d.strandCarrier p).tensor (d.strandCarrier p)) (d.totalZeroPair p) :=
  fun c a b => blocks_of_comm _ (d.totalZeroPair p) (d.passCable_totalZeroPair c p) a b

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
