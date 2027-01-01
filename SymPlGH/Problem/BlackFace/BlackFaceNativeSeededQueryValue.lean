module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededQuery
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterContraction

/-!
# Exact value of the native query on the original seeded graph

The polynomial writer's roster is exactly the placed family of
marked coupons. The value in the original palette therefore
contracts that family over its literal typed shared wires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {left_grade right_grade leaf edgeIn edgeOut : R.PortCurrent}

variable
    (left : CheckerboardSiteCouponMenu R false false left_grade leaf)
    (right : CheckerboardSiteCouponMenu R true false right_grade leaf)
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (signedLeft : R.CurrentNeutral false (left_grade + edgeOut))
    (signedRight : R.CurrentNeutral true (right_grade - edgeIn))

abbrev graph_blackFaceNativeSeededQueryValue (input : EvenCheckerboardInput R) := input.val.source.graph

@[instance_reducible] def BlackFaceNativeSeededQueryValue.couponFintype (input : EvenCheckerboardInput R) :
    Fintype (CheckerboardNativeCoupon (graph_blackFaceNativeSeededQueryValue input) input.val.success input.val.seed) := by
  change Fintype ((Fin (graph_blackFaceNativeSeededQueryValue input).val.leftVertices ⊕ Fin (graph_blackFaceNativeSeededQueryValue input).val.rightVertices) ⊕
    ({e : Fin (graph_blackFaceNativeSeededQueryValue input).val.edges.length // computedPublicNegativeEdge (graph_blackFaceNativeSeededQueryValue input) input.val.success e = true} ⊕
      Option (PublicCheckerboardTrace (graph_blackFaceNativeSeededQueryValue input) input.val.seed)))
  infer_instance
open BlackFaceNativeSeededQueryValue

@[instance_reducible] def BlackFaceNativeSeededQueryValue.wireFintype (input : EvenCheckerboardInput R) :
    Fintype (CheckerboardNativeWire (graph_blackFaceNativeSeededQueryValue input) input.val.success) := by
  change Fintype (({e : Fin (graph_blackFaceNativeSeededQueryValue input).val.edges.length //
    computedPublicNegativeEdge (graph_blackFaceNativeSeededQueryValue input) input.val.success e = true} × Bool) ⊕
    ({d : Fin (publicBlockFaceMap (graph_blackFaceNativeSeededQueryValue input)).dartCount //
      computedCheckerboardBit (publicBlockFaceMap (graph_blackFaceNativeSeededQueryValue input)) d = true} × Fin 2))
  infer_instance

attribute [local instance] couponFintype wireFintype

variable (input : EvenCheckerboardInput R) (well : (publicBlockFaceMap (graph_blackFaceNativeSeededQueryValue input)).WellFormed)

local notation "Pieces" => checkerboardNativeSeededPieces left right edge cap perLeft perRight compensated
  input.val well (And.left input.property) (And.right input.property)
local notation "Logical" => checkerboardNativeSeededLogical left right edge cap perLeft perRight compensated
  input.val well (And.left input.property) (And.right input.property)
local notation "Sewing" => checkerboardNativeSeamGraph (graph_blackFaceNativeSeededQueryValue input) input.val.success input.val.seed R Pieces

/-- The exact marked input computed by the file's public program
has the value of the physically sewn site, signed and trace pieces. -/
theorem checkerboardNativeSeededQueryProgram_value :
    residueValue R ((checkerboardNativeSeededQueryProgram left right edge cap perLeft perRight compensated
      signedLeft signedRight).run input) = (Sewing).tensorContraction := by
  let bands := (checkerboardNativeSeededBandsProgram left right edge cap).run input.val
  let D := checkerboardNativeRosterNames R input.val Pieces Logical
  let raw := (checkerboardPreparedNativeRosterProgram P).run (input.val,bands)
  have bandRead : bands = checkerboardNativeBandsFromPieces R input.val Pieces Logical :=
    checkerboardNativeSeededBandsProgram_exact left right edge cap perLeft perRight compensated
      input.val well (And.left input.property) (And.right input.property)
  have rawRead : raw = D.layout := by
    refine (congrArg (fun rows => (checkerboardPreparedNativeRosterProgram P).run (input.val,rows)) bandRead).trans ?_
    exact checkerboardPreparedNativeRoster_eq_layout R input.val Pieces Logical
  have legal : Legal R raw := by
    change Legal R ((checkerboardPreparedNativeRosterProgram P).run (input.val,bands))
    rw [bandRead]
    exact checkerboardPreparedNativeRoster_legal R input.val Pieces Logical
      (checkerboardNativeSeededPieces_compatible left right edge cap perLeft perRight compensated
        input.val well (And.left input.property) (And.right input.property))
      (checkerboardNativeSeededPieces_currentBalance left right edge cap perLeft perRight compensated
        input.val well (And.left input.property) (And.right input.property) signedLeft signedRight)
  let closed : Certified R := ⟨raw,legal⟩
  let written : Certified R := ⟨D.layout,rawRead ▸ legal⟩
  have named : closed = written := Subtype.ext rawRead
  change residueValue R ((queryProgram R).run closed) = _
  rw [named]
  exact D.layoutQuery_value written.property

end SymPlGH.Record
