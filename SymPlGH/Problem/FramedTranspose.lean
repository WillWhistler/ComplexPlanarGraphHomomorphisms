module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductForwardFiniteQuery
public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.RawRailCouponBound
public import SymPlGH.Problem.Marked.MarkedSeamMarkBudget
public import SymPlGH.Problem.Native.NativeRailTemplateExact
public import SymPlGH.Problem.RawRectangularSeams
public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Statement.EncodingSize
/-!
# Exchange of the two sides of a framed palette

The normalized mark families follow their shores. Only the
order of the three scalar factors in the framed block changes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R)

/-- Exchange the gauges, periodic label families and grade laws. -/
def transpose : FramedProductData P.transpose R.transpose where
  leftRootOrder := D.rightRootOrder
  leftRootPositive := D.rightRootPositive
  leftRootOrZero := D.rightRootOrZero
  rightRootOrder := D.leftRootOrder
  rightRootPositive := D.leftRootPositive
  rightRootOrZero := D.leftRootOrZero
  leftGauge := D.rightGauge
  rightGauge := D.leftGauge
  leftPeriod := D.rightPeriod
  rightPeriod := D.leftPeriod
  leftPeriodPositive := D.rightPeriodPositive
  rightPeriodPositive := D.leftPeriodPositive
  leftOriginalPeriod := D.rightOriginalPeriod
  rightOriginalPeriod := D.leftOriginalPeriod
  leftGaugeOrder := D.rightGaugeOrder
  rightGaugeOrder := D.leftGaugeOrder
  leftFramedOrder := D.rightFramedOrder
  rightFramedOrder := D.leftFramedOrder
  leftFramedPositive := D.rightFramedPositive
  rightFramedPositive := D.leftFramedPositive
  leftFramedDivides := D.rightFramedDivides
  rightFramedDivides := D.leftFramedDivides

private theorem framedBlock_transpose :
    (fun y x => D.rightGauge y * P.block x y * D.leftGauge x) =
      (fun y x => D.leftGauge x * P.block x y * D.rightGauge y) := by
  funext x y
  ac_rfl

def oppositePresentation (block : Fin r → Fin l → P.field.K) : Presentation r l :=
  ⟨P.field,block,framedTableFieldList D.rightFamilies,framedTableFieldList D.leftFamilies⟩

def oppositePalette (block : Fin r → Fin l → P.field.K) :
    ResiduePalette (D.oppositePresentation block) where
  leftOrder := D.rightFramedOrder
  rightOrder := D.leftFramedOrder
  leftPositive := D.rightFramedPositive
  rightPositive := D.leftFramedPositive
  left_grade mark := (framedTableFieldGrade D.rightFamilies mark).val
  right_grade mark := (framedTableFieldGrade D.leftFamilies mark).val
  leftGrade_lt mark := (framedTableFieldGrade D.rightFamilies mark).isLt
  rightGrade_lt mark := (framedTableFieldGrade D.leftFamilies mark).isLt

theorem opposite_block :
    D.presentation.transpose.block = D.transpose.presentation.block :=
  D.framedBlock_transpose.symm

/-- The transposed framing keeps the same binary entries in their
exchanged positions. -/
theorem transpose_block (y : Fin r) (x : Fin l) :
    D.transpose.presentation.block y x = D.presentation.block x y :=
  congrFun (congrFun D.opposite_block.symm y) x

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}

def sameBlockRectangle
    {B B' : Fin r → Fin l → P.field.K} (same : B = B')
    {p : Fin a → (D.oppositePalette B).PortCurrent} {q : Fin b → (D.oppositePalette B).PortCurrent}
    (G : MarkedRectangularOperator (D.oppositePalette B) u v p q) :
    MarkedRectangularOperator (D.oppositePalette B') u v p q := by
  subst B'
  exact G

private theorem table_sameBlockRectangle
    {B B' : Fin r → Fin l → P.field.K} (same : B = B')
    {p : Fin a → (D.oppositePalette B).PortCurrent} {q : Fin b → (D.oppositePalette B).PortCurrent}
    (G : MarkedRectangularOperator (D.oppositePalette B) u v p q) :
    (D.sameBlockRectangle same G).table = G.table := by
  subst B'
  rfl

/-- Use the same actual ordered rectangle in the transposed
framed presentation. Its literal port charges are unchanged. -/
def transverseRectangle {p : Fin a → D.residuePalette.transpose.PortCurrent}
    {q : Fin b → D.residuePalette.transpose.PortCurrent}
    (G : MarkedRectangularOperator D.residuePalette.transpose u v p q) :
    MarkedRectangularOperator D.transpose.residuePalette u v p q :=
  D.sameBlockRectangle D.opposite_block G

/-- The transversed rectangle has the same table as the original rectangle. -/
theorem table_transverseRectangle {p : Fin a → D.residuePalette.transpose.PortCurrent}
    {q : Fin b → D.residuePalette.transpose.PortCurrent}
    (G : MarkedRectangularOperator D.residuePalette.transpose u v p q) :
    (D.transverseRectangle G).table = G.table :=
  D.table_sameBlockRectangle D.opposite_block G

/-- Read a transposed framed rectangle in the original palette
with its physical shores exchanged. Its pins remain in their order. -/
def untransverseRectangle {p : Fin a → D.transpose.residuePalette.PortCurrent}
    {q : Fin b → D.transpose.residuePalette.PortCurrent}
    (G : MarkedRectangularOperator D.transpose.residuePalette u v p q) :
    MarkedRectangularOperator D.residuePalette.transpose u v p q :=
  D.sameBlockRectangle D.opposite_block.symm G

/-- The untransversed rectangle has the same table as the original rectangle. -/
theorem table_untransverseRectangle {p : Fin a → D.transpose.residuePalette.PortCurrent}
    {q : Fin b → D.transpose.residuePalette.PortCurrent}
    (G : MarkedRectangularOperator D.transpose.residuePalette u v p q) :
    (D.untransverseRectangle G).table = G.table :=
  D.table_sameBlockRectangle D.opposite_block.symm G

/-- Finite raw type of a literal exchanged boundary is unchanged
by presenting the exchanged palette through its swapped gauges. -/
theorem finite_transposedFramedRays (word : Fin a → Bool) :
    (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite ↔
      (ResidueBoundaryGadget.rays D.residuePalette.transpose word).Finite :=
  Iff.of_eq (congrArg (fun B => (ResidueBoundaryGadget.rays (D.oppositePalette B) word).Finite)
    D.opposite_block.symm)

/-- Exchange a mirror's labels and period witnesses along with
the framed palette. -/
def transverseMirror (M : MarkedMirrorPlacement D.residuePalette) :
    MarkedMirrorPlacement D.transpose.residuePalette where
  period := M.period
  positive := M.positive
  leftDivides := M.rightDivides
  rightDivides := M.leftDivides
  leftLabel := M.rightLabel
  rightLabel := M.leftLabel
  left_grade := M.right_grade
  right_grade := M.left_grade

end SymPlGH.TwoSorted.FramedProductData
