module

public import SymPlGH.Core.ProbeHalfBraidRangeChart
public import SymPlGH.Evaluation.Frames.CarrierHom

/-!
# The relative units pass a carrier transported along a map of carriers (Section 15)

Lemma 15.17
(the relative unit of a bundle), Lemma 15.16 (the source identification of the matrices of the shores).

If a column matrix `M` is natural from the pair passage of the outer codes through a carrier `P_W` to a passage `T`
of a code through the same letter, and `J` is an isometric map of carriers from `P_V` to `P_W` (`Carrier.Hom`), then
`M` is natural from the pair passage through `P_V` to the passage `T` read along `J` (`restrictProbePassage J T`):
`matrixPassNatural_restrict_of_hom`. With `J` the unitary of a kept grade (the source identification), this carries the
naturality of the relative units for the half-passages through the left carriers to the right carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {F : CodeFamily Bool} {Y Y' H : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype H]
  [DecidableEq H]

/-- **The pair passage through a carrier read along an isometric map of carriers** is the pair passage through the
source carrier: `Jᴴ B^W_(w u) J = B^V_(w u)`. -/
theorem pairBlock_restrict_of_hom (PV : F.Carrier Y') (PW : F.Carrier Y) (J : Matrix Y Y' ℂ) (hJ : Hom PV PW J)
    (hiso : Jᴴ * J = 1) (w u : F.X false × F.X true) :
    Jᴴ * passageBlock (successiveCablePassage (PW.pass false) (PW.pass true)) w u * J =
      passageBlock (successiveCablePassage (PV.pass false) (PV.pass true)) w u := by
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_assoc, Matrix.mul_assoc,
    hJ true, ← Matrix.mul_assoc (passageBlock (PW.pass false) w.1 u.1), hJ false, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hiso, Matrix.one_mul]

/-- **The relative units pass a carrier transported along an isometric map of carriers.** -/
theorem matrixPassNatural_restrict_of_hom (PV : F.Carrier Y') (PW : F.Carrier Y) (J : Matrix Y Y' ℂ)
    (hJ : Hom PV PW J) (hiso : Jᴴ * J = 1) (T : Matrix (Y × H) (H × Y) ℂ) (M : Matrix H (F.X false × F.X true) ℂ)
    (h : MatrixPassNatural (successiveCablePassage (PW.pass false) (PW.pass true)) T M) :
    MatrixPassNatural (successiveCablePassage (PV.pass false) (PV.pass true)) (restrictProbePassage J T) M := by
  have hb := (matrixPassNatural_iff_block _ _ M).mp h
  refine (matrixPassNatural_iff_block _ _ M).mpr fun v u => ?_
  have e : ∑ w, M w u • passageBlock (restrictProbePassage J T) v w = Jᴴ * (∑ w, M w u • passageBlock T v w) * J := by
    simp only [restrictProbePassage_block, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, hb v u, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pairBlock_restrict_of_hom PV PW J hJ hiso w u]

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
