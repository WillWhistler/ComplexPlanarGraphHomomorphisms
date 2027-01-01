module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededIsolatedRead
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededQueryValue

/-!
# Fine-colour contraction of the deterministic checkerboard query

The native writer has exactly the original marked site
coefficients, the signed kernels and the ordered face traces.
Each signed wire is still summed over the fine colours of its
shore. Both rails of every original black visit are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.Record.CheckerboardSiteCoupon SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {left_grade right_grade leaf edgeIn edgeOut : R.PortCurrent}
    (left : CheckerboardSiteCouponMenu R false false left_grade leaf)
    (right : CheckerboardSiteCouponMenu R true false right_grade leaf)
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (input : EvenCheckerboardInput R)

abbrev BlackFaceNativeSeededFineValue.graph := input.val.source.graph
open BlackFaceNativeSeededFineValue
abbrev width_blackFaceNativeSeededFineValue := checkerboardNativeFaceWidth (graph input) input.val.seed
abbrev Neg_blackFaceNativeSeededFineValue := PublicNegativeEdge (graph input) input.val.success
abbrev BlackFaceNativeSeededFineValue.Coupon := CheckerboardNativeCoupon (graph input) input.val.success input.val.seed
abbrev BlackFaceNativeSeededFineValue.Wire := CheckerboardNativeWire (graph input) input.val.success
abbrev BlackFaceNativeSeededFineValue.Face := CheckerboardNativeFace (graph input) input.val.seed
abbrev Site_blackFaceNativeSeededFineValue := PublicExteriorSite (graph input)

@[instance_reducible] def BlackFaceNativeSeededFineValue.couponFintype : Fintype (Coupon input) := by
  change Fintype ((Fin (graph input).val.leftVertices ⊕ Fin (graph input).val.rightVertices) ⊕
    ({e : Fin (graph input).val.edges.length // computedPublicNegativeEdge (graph input) input.val.success e = true} ⊕
      Option (PublicCheckerboardTrace (graph input) input.val.seed)))
  infer_instance

@[instance_reducible] def BlackFaceNativeSeededFineValue.wireFintype : Fintype (Wire input) := by
  change Fintype (({e : Fin (graph input).val.edges.length //
    computedPublicNegativeEdge (graph input) input.val.success e = true} × Bool) ⊕
    ({d : Fin (publicBlockFaceMap (graph input)).dartCount //
      computedCheckerboardBit (publicBlockFaceMap (graph input)) d = true} × Fin 2))
  infer_instance

attribute [local instance] couponFintype wireFintype

variable (well : (publicBlockFaceMap (graph input)).WellFormed)
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)
    (state : CheckerboardNativeNamedColours input.val)

local notation "Pieces" => checkerboardNativeSeededPieces left right edge cap perLeft perRight compensated
  input.val well (And.left input.property) (And.right input.property)
local notation "Sewing" => checkerboardNativeSeamGraph (graph input) input.val.success input.val.seed R Pieces
local notation "PinValue" => checkerboardNativeSeededCouponValue left right edge cap perLeft perRight
  compensated input well state
local notation "one[" a "]" => (fun _ : Fin 1 => a)

attribute [local irreducible] checkerboardNativeSeededPieces
  numberedCheckerboardProgram publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

def sitePins (v : Site_blackFaceNativeSeededFineValue input) : CheckerboardSiteRailSlot (graph input) v → Fin l ⊕ Fin r :=
  (Sewing).sharedColour state ∘ checkerboardNativeSocketWire (graph input) input.val.success input.val.seed (.inl v)

/-- The old site's actual table, evaluated at the printed signed
and host sockets of the common shared state. -/
def checkerboardNativeSeededFineSiteValue : Site_blackFaceNativeSeededFineValue input → P.field.K
  | .inl i => checkerboardPrintedFineSiteValue input.val (.inl i)
      (sitePins left right edge cap perLeft perRight compensated input well state (.inl i)) left leftRead
  | .inr i => checkerboardPrintedFineSiteValue input.val (.inr i)
      (sitePins left right edge cap perLeft perRight compensated input well state (.inr i)) right rightRead

local notation "SiteValue" => checkerboardNativeSeededFineSiteValue left right edge cap perLeft perRight compensated
  input well leftRead rightRead

/-- The pin value at a site is the site value of the state. -/
theorem checkerboardNativeSeeded_siteRead (v : Site_blackFaceNativeSeededFineValue input) :
    PinValue (.inl v) = SiteValue state v := by
  refine (checkerboardNativeSeededCouponValue_eq_socketTensor left right edge cap perLeft perRight
    compensated input well state (.inl v)).trans ?_
  unfold checkerboardNativeSeededPieces checkerboardNumberedExchangedSiteFamily checkerboardNativeSeededFineSiteValue
  rcases v with i | i
  · exact checkerboardNumberedExchangedSite_printedFineRead input.val (.inl i)
      (And.left input.property) _ well left perLeft ((And.right input.property) (.inl i)) leftRead
  · exact checkerboardNumberedExchangedSite_printedFineRead input.val (.inr i)
      (And.left input.property) _ well right perRight ((And.right input.property) (.inr i)) rightRead

variable (basis : Domain d ≃ Fin l × Fin l) (scale : P.field.K)
    (capRead : ∀ x y : Fin l, cap.tensor ![.inl x,.inl y] = scale * (if x = y then 1 else 0))
    (signedLeft : R.CurrentNeutral false (left_grade + edgeOut))
    (signedRight : R.CurrentNeutral true (right_grade - edgeIn))

private theorem sameEnumeration {A : Type} (one two : Fintype A) :
    @Finset.univ A one = @Finset.univ A two := by
  ext a
  exact iff_of_true (@Finset.mem_univ A one a) (@Finset.mem_univ A two a)

include capRead in
/-- The structured query evaluates the stated fine-colour
checkerboard contraction directly, with the original repeated
visits and the zero-degree marked points included. -/
theorem checkerboardNativeSeededQueryProgram_fineValue :
    residueValue R ((checkerboardNativeSeededQueryProgram left right edge cap perLeft perRight
      compensated signedLeft signedRight).run input) =
      ∑ a : CheckerboardNativeNamedColours input.val,
        (∏ v : Site_blackFaceNativeSeededFineValue input, SiteValue a v) *
          ((∏ e : Neg_blackFaceNativeSeededFineValue input, edge.table one[.inl (a.1 ⟨.inl (e,true),rfl⟩)] one[.inr (a.2 ⟨.inl (e,false),rfl⟩)]) *
            ∏ f : Face input, scale^(width_blackFaceNativeSeededFineValue input f) *
              numberedFaceTrace basis (checkerboardNativeFacePins input a basis f)) := by
  rw [checkerboardNativeSeededQueryProgram_value left right edge cap perLeft perRight
    compensated signedLeft signedRight input well]
  unfold NativeSeamGraph.tensorContraction
  apply Finset.sum_congr (sameEnumeration _ _)
  intro a _
  change CheckerboardNativeNamedColours input.val at a
  change (∏ c : Coupon input, checkerboardNativeSeededCouponValue left right edge cap perLeft perRight
    compensated input well a c) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type (fun j : Neg_blackFaceNativeSeededFineValue input ⊕ Face input =>
    checkerboardNativeSeededCouponValue left right edge cap perLeft perRight compensated input well a (.inr j))]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl (fun v _ =>
      checkerboardNativeSeeded_siteRead left right edge cap perLeft perRight compensated input well leftRead rightRead a v)
  · exact Finset.prod_congr rfl (fun e _ =>
      checkerboardNativeSeeded_signedRead left right edge cap perLeft perRight compensated input well a e)
  · exact Finset.prod_congr rfl (fun f _ =>
      checkerboardNativeSeeded_faceRead left right edge cap perLeft perRight compensated input well a basis scale capRead f)

end SymPlGH.Record
