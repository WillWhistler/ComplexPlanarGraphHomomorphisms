module

public import SymPlGH.Problem.BlackFace.BlackFaceFineSiteExpansion
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededFineValue

/-!
# Original colour choices in the native checkerboard

Each site sum chooses precisely the colour of the original
vertex on its own shore. Its coefficient reads the actual
fine signed arms and the two rails at every black visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {left_grade right_grade leaf : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade leaf}
    {right : CheckerboardSiteCouponMenu R true false right_grade leaf}
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)

/-- The phase read at a left colour. -/
def checkerboardFineLeftPhase (x : Fin l) : P.field.K := leftRead.phase ⟨.inl x,rfl⟩
/-- The phase read at a right colour. -/
def checkerboardFineRightPhase (y : Fin r) : P.field.K := rightRead.phase ⟨.inr y,rfl⟩
/-- The primal weight read at a pair of colours. -/
def checkerboardFinePrimal (x : Fin l) (y : Fin r) : P.field.K := rightRead.primal ⟨.inr y,rfl⟩ (.inl x)
/-- The dual weight read at a pair of colours. -/
def checkerboardFineDual (x : Fin l) (y : Fin r) : P.field.K := rightRead.dual ⟨.inr y,rfl⟩ (.inl x)
/-- The arm weight between two left colours. -/
def checkerboardFineLeftArm (a x : Fin l) : P.field.K := leftRead.arm ⟨.inl a,rfl⟩ (.inl x)
/-- The arm weight between two right colours. -/
def checkerboardFineRightArm (y b : Fin r) : P.field.K := rightRead.arm ⟨.inr b,rfl⟩ (.inr y)

variable (input : SeededCheckerboardInput P)

abbrev graph_blackFaceFinePointWeights := input.source.graph
abbrev Site_blackFaceFinePointWeights := PublicExteriorSite (graph_blackFaceFinePointWeights input)
abbrev Assignment_blackFaceFinePointWeights := PublicBlockAssignment (graph_blackFaceFinePointWeights input) l r
abbrev BlackFaceFinePointWeights.Wire := CheckerboardNativeWire (graph_blackFaceFinePointWeights input) input.success
open BlackFaceFinePointWeights
abbrev BlackFaceFinePointWeights.Pin := Fin l ⊕ Fin r

/-- The pin of a wire under a named colouring. -/
def checkerboardNativeWirePin (a : CheckerboardNativeNamedColours input) : Wire input → Pin (l := l) (r := r)
  | .inl (e,true) => .inl (a.1 ⟨.inl (e,true),rfl⟩)
  | .inl (e,false) => .inr (a.2 ⟨.inl (e,false),rfl⟩)
  | .inr visit => .inl (a.1 ⟨.inr visit,rfl⟩)

/-- The printed scale of a site. -/
def checkerboardFineSiteScalar : Site_blackFaceFinePointWeights input → P.field.K
  | .inl x => checkerboardFinePrintedScale input (.inl x) left leftRead
  | .inr y => checkerboardFinePrintedScale input (.inr y) right rightRead

private def chooseLeft (x : Colour l r false) : Fin l :=
  match x.val,x.property with
  | .inl c,_ => c
  | .inr _,bad => (Bool.false_ne_true bad.symm).elim

private def chooseRight (x : Colour l r true) : Fin r :=
  match x.val,x.property with
  | .inl _,bad => (Bool.false_ne_true bad).elim
  | .inr c,_ => c

variable (sigma : Record.Assignment_blackFaceFinePointWeights input)

variable (a : CheckerboardNativeNamedColours input)

variable {edgeIn edgeOut : R.PortCurrent}
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (evenInput : EvenCheckerboardInput R)
    (well : (publicBlockFaceMap (graph_blackFaceFinePointWeights evenInput.val)).WellFormed)
    (state : CheckerboardNativeNamedColours evenInput.val)

local notation "Sites" => checkerboardNativeSeededFineSiteValue left right edge cap perLeft perRight
  compensated evenInput well leftRead rightRead state
local notation "Pieces" => checkerboardNativeSeededPieces left right edge cap perLeft perRight compensated
  evenInput.val well (And.left evenInput.property) (And.right evenInput.property)
local notation "Sewing" => checkerboardNativeSeamGraph (graph_blackFaceFinePointWeights evenInput.val) evenInput.val.success evenInput.val.seed R Pieces

attribute [local irreducible] checkerboardNativeSeededPieces
  numberedCheckerboardProgram publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

private def sourceCoefficient : (v : Site_blackFaceFinePointWeights evenInput.val) → Colour l r (shoreSide v) → P.field.K
  | .inl v,x => checkerboardFineSiteCoefficient evenInput.val (.inl v) left leftRead
      (checkerboardNativeWirePin evenInput.val state ∘ checkerboardSiteSlotWire (graph_blackFaceFinePointWeights evenInput.val)
        evenInput.val.success (.inl v)) x
  | .inr v,x => checkerboardFineSiteCoefficient evenInput.val (.inr v) right rightRead
      (checkerboardNativeWirePin evenInput.val state ∘ checkerboardSiteSlotWire (graph_blackFaceFinePointWeights evenInput.val)
        evenInput.val.success (.inr v)) x

end SymPlGH.Record
