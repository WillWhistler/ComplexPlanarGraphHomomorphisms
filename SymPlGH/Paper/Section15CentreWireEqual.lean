module

public import SymPlGH.Paper.Section15CentreWireRelations
public import SymPlGH.Paper.Section15NumberingTriangle

@[expose] public section

attribute [local simp] Function.swap

/-!
# The equality elements of the numbered centre at a fine cut

At the full tower `W.centreRef` of a fine cut, the left multiplications by the equality elements, beside the
host (`towerEqual W i j`), are commuting self-adjoint idempotents, symmetric in the two copies and satisfying the
triangle relation `e_ac e_bc = e_ab e_ac`; each equality element commutes with the regular algebra of the
reference and passes the strand letters. These are the stage theorems of the centre tower
(`CentreTowerData.equal_comm`, `equal_idem`, `equal_adj`, `equal_symm`, `equal_triangle`, `equal_central_alg`,
`equal_pass`) at the stage `W.z` of `W.towerData`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

namespace FineCentreWire

theorem towerEqual_comm (i j k l : Fin W.z) :
    towerEqual W i j * towerEqual W k l = towerEqual W k l * towerEqual W i j := by
  simp only [towerEqual, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [show W.equalElt = W.centreRef.equal from rfl]
  exact congrArg (· ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) (W.towerData.equal_comm W.z i j k l)

theorem towerEqual_idem (i j : Fin W.z) : towerEqual W i j * towerEqual W i j = towerEqual W i j := by
  simp only [towerEqual, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact congrArg (· ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) (W.towerData.equal_idem W.z i j)

theorem towerEqual_adj (i j : Fin W.z) : (towerEqual W i j)ᴴ = towerEqual W i j := by
  simp only [towerEqual, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact congrArg (· ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) (W.towerData.equal_adj W.z i j)

theorem towerEqual_symm (i j : Fin W.z) : towerEqual W i j = towerEqual W j i := by
  simp only [towerEqual]
  rw [show W.equalElt i j = W.equalElt j i from W.towerData.equal_symm W.z i j]

theorem towerEqual_tri (a b e : Fin W.z) :
    towerEqual W a e * towerEqual W b e = towerEqual W a b * towerEqual W a e := by
  simp only [towerEqual, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact congrArg (· ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) (W.towerData.equal_triangle W.z a b e)

/-- **An equality element commutes with the regular algebra of the reference.** -/
theorem equalElt_central (i j : Fin W.z) (T : Matrix W.centreRef.X W.centreRef.X ℂ)
    (hT : T ∈ regularAlg W.centreRef.m W.centreRef.laws) :
    frobeniusLeftAction W.centreRef.m (W.equalElt i j) * T = T * frobeniusLeftAction W.centreRef.m (W.equalElt i j) :=
  W.towerData.equal_central_alg W.z i j T hT

/-- **An equality element passes the strand letters.** -/
theorem equalElt_pass (i j : Fin W.z) (p : Bool) :
    PassesCarrier W.centreRef.m W.centreRef.η (W.centreRef.c (some p))
      (frobeniusLeftAction W.centreRef.m (W.equalElt i j)) :=
  W.towerData.equal_pass W.z i j (some p)

end FineCentreWire

end SymPlGH.Paper.Section15
