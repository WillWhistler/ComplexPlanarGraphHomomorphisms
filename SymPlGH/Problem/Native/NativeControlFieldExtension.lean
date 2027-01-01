module

public import SymPlGH.Problem.Native.NativeReferenceCoefficientExtension
public import SymPlGH.Problem.Marked.MarkedCentralRecordCharts
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder

/-!
# Original paid record resources in the coring field
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {F : ExactFieldPresentation}
  (lift : P.field.K →+* F.K)

namespace MarkedMirrorPlacement

/-- Retain the original mirror period and each original marked
label under the coefficient palette bijection. -/
def coefficientExtend (M : MarkedMirrorPlacement R) : MarkedMirrorPlacement (R.coefficientExtend lift) where
  period := M.period
  positive := M.positive
  leftDivides := M.leftDivides
  rightDivides := M.rightDivides
  leftLabel i := coefficientLeftLabel lift (M.leftLabel ((coefficientLeftLabel lift).symm i))
  rightLabel i := coefficientRightLabel lift (M.rightLabel ((coefficientRightLabel lift).symm i))
  left_grade i := by
    change (R.left_grade ((coefficientLeftLabel lift).symm
      (coefficientLeftLabel lift (M.leftLabel ((coefficientLeftLabel lift).symm i)))) : ZMod R.leftOrder) =
      -(R.left_grade ((coefficientLeftLabel lift).symm i) : ZMod R.leftOrder)
    rw [Equiv.symm_apply_apply]
    exact M.left_grade _
  right_grade i := by
    change (R.right_grade ((coefficientRightLabel lift).symm
      (coefficientRightLabel lift (M.rightLabel ((coefficientRightLabel lift).symm i)))) : ZMod R.rightOrder) =
      -(R.right_grade ((coefficientRightLabel lift).symm i) : ZMod R.rightOrder)
    rw [Equiv.symm_apply_apply]
    exact M.right_grade _

end MarkedMirrorPlacement

namespace CheckerboardEncoderControl

variable {I : Type} [DecidableEq I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {emb : P.field.K →+* ℂ} (control : CheckerboardEncoderControl R side colour emb)
  (keep : ∀ z, F.complexEmbedding (lift z) = emb z)
  (conjugate : F.K →+* F.K) (compatible : ∀ z, F.complexEmbedding (conjugate z) = star (F.complexEmbedding z))

/-- The coring field keeps the original charged control wire and
its literal mirror placement. The new conjugation is the same
exact conjugation read used by the coring. -/
def coefficientExtend : CheckerboardEncoderControl (R.coefficientExtend lift) side colour F.complexEmbedding where
  complete := control.complete
  wire := control.wire.coefficientExtend lift
  wireScale := Units.map lift.toMonoidHom control.wireScale
  readWire i j := by
    let index := MarkedRectangularOperator.singleHostNumbering colour
    have table := MarkedRectangularOperator.table_coefficientExtend lift control.wire
    refine (congrFun (congrFun table (index i)) (index j)).trans ?_
    change lift (control.wire.table (index i) (index j)) = _
    rw [control.readWire]
    split <;> simp
  mirror := control.mirror.coefficientExtend lift
  conjugate := conjugate
  compatible := compatible
  edge x y := by
    change F.complexEmbedding ((lift (P.block x y))^(control.mirror.period-1)) =
      star (F.complexEmbedding (lift (P.block x y)))
    rw [← map_pow,keep,keep]
    exact control.edge x y
  left i x := by
    let mark := (coefficientLeftLabel lift).symm i
    have back : i = coefficientLeftLabel lift mark := ((coefficientLeftLabel lift).apply_symm_apply i).symm
    change F.complexEmbedding ((P.coefficientExtend lift).leftFields.get
      (coefficientLeftLabel lift (control.mirror.leftLabel mark)) x) =
      star (F.complexEmbedding ((P.coefficientExtend lift).leftFields.get i x))
    rw [back,coefficientLeftLabel_get,coefficientLeftLabel_get,keep,keep]
    exact control.left mark x
  right i x := by
    let mark := (coefficientRightLabel lift).symm i
    have back : i = coefficientRightLabel lift mark := ((coefficientRightLabel lift).apply_symm_apply i).symm
    change F.complexEmbedding ((P.coefficientExtend lift).rightFields.get
      (coefficientRightLabel lift (control.mirror.rightLabel mark)) x) =
      star (F.complexEmbedding ((P.coefficientExtend lift).rightFields.get i x))
    rw [back,coefficientRightLabel_get,coefficientRightLabel_get,keep,keep]
    exact control.right mark x

end CheckerboardEncoderControl

namespace MarkedCentralRecordCharts.UnitTags

/-- Transfer the two original grade-zero unit marks to the
coefficient palette without adding marks to either shore. -/
def coefficientExtend {period : ℕ} (tags : UnitTags (R := R) (period := period)) :
    UnitTags (R := R.coefficientExtend lift) (period := period) where
  positive := tags.positive
  left := coefficientLeftLabel lift tags.left
  right := coefficientRightLabel lift tags.right
  left_grade := by
    change R.left_grade ((coefficientLeftLabel lift).symm (coefficientLeftLabel lift tags.left)) = 0
    rw [Equiv.symm_apply_apply,tags.left_grade]
  right_grade := by
    change R.right_grade ((coefficientRightLabel lift).symm (coefficientRightLabel lift tags.right)) = 0
    rw [Equiv.symm_apply_apply,tags.right_grade]
  leftValue := by
    funext i
    rw [coefficientLeftLabel_get,show P.leftFields.get tags.left i = 1 from congrFun tags.leftValue i,map_one]
    rfl
  rightValue := by
    funext i
    rw [coefficientRightLabel_get,show P.rightFields.get tags.right i = 1 from congrFun tags.rightValue i,map_one]
    rfl

end MarkedCentralRecordCharts.UnitTags
end SymPlGH.TwoSorted
