module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalSiteSlots
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalContourCoverage

/-!
# Every physical flag has one ordered slot

The false end of every wire is housed in an original site.
Its true end belongs either to its signed coupon or to one
selected or unopened face slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFaceAllPhysicalSlots.map := publicBlockFaceMap input
open BlackFaceAllPhysicalSlots
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

abbrev BlackFaceAllPhysicalSlots.wire := PublicCheckerboardWire input success
abbrev BlackFaceAllPhysicalSlots.flag := PublicCheckerboardDart input success
abbrev BlackFaceAllPhysicalSlots.chart := publicCheckerboardWireChart input success
abbrev BlackFaceAllPhysicalSlots.atSite := isPublicCheckerboardSiteFlag input success

theorem wire_at_site (w : wire input success) (side : Bool) :
    atSite input success (chart input success (w,side)) = !side := by
  rcases w with ⟨e,left⟩ | e
  · cases side <;> rfl
  · cases side <;> rfl

def siteWires :
    wire input success ≃ {f : flag input success // atSite input success f = true} where
  toFun w := ⟨chart input success (w,false),wire_at_site input success w false⟩
  invFun d := ((chart input success).symm d.val).1
  left_inv w := congrArg Prod.fst ((chart input success).symm_apply_apply (w,false))
  right_inv := by
    intro d
    let p := (chart input success).symm d.val
    have read := wire_at_site input success p.1 p.2
    change atSite input success (chart input success p) = !p.2 at read
    rw [show chart input success p = d.val from (chart input success).apply_symm_apply d.val] at read
    have atFalse : p.2 = false := by
      have bit := read.symm.trans d.property
      cases value : p.2
      · rfl
      · rw [value] at bit
        exact (Bool.false_ne_true bit).elim
    apply Subtype.ext
    change chart input success (p.1,false) = d.val
    rw [← atFalse]
    exact (chart input success).apply_symm_apply d.val

def wireEnds {W : Type} : W ⊕ W ≃ W × Bool where
  toFun x := x.elim (fun w => (w,false)) (fun w => (w,true))
  invFun p := if p.2 then .inr p.1 else .inl p.1
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨w,endBit⟩; cases endBit <;> rfl

/-- The complete set of named slots covers every flag exactly
once, retaining its original site, signed edge, or face slot. -/
abbrev PublicCheckerboardOrderedSlots (seed : PublicBlackDart input) :=
  PublicCheckerboardSiteSlot input success ⊕
    ((PublicNegativeEdge input success × Bool) ⊕ PublicCheckerboardContourSlot input seed)

/-- The ordered slots of the checkerboard are the physical flags. -/
def publicCheckerboardOrderedSlotsEquiv (seed : PublicBlackDart input) :
    PublicCheckerboardOrderedSlots input success seed ≃ flag input success :=
  (Equiv.sumCongr
    ((publicCheckerboardSiteSlots input success).trans (siteWires input success).symm)
    (Equiv.sumCongr (Equiv.refl _)
      ((publicCheckerboardContourSlots input success seed).trans (publicBlackDartEquiv input success)))).trans
    (wireEnds.trans (chart input success))

attribute [local irreducible] publicCheckerboardSiteDarts checkerboardOriginalSiteRow

/-- The ordered slots equivalence sends the slot `i` at the exterior site `v` to the `i`-th dart of
    that site. -/
theorem publicCheckerboardOrderedSlotsEquiv_site (seed : PublicBlackDart input)
    (v : PublicExteriorSite input) (i : Fin (publicCheckerboardSiteDarts input success v).length) :
    publicCheckerboardOrderedSlotsEquiv input success seed (.inl ⟨v,i⟩) =
      (publicCheckerboardSiteDarts input success v).get i := by
  let old := publicCheckerboardSiteSlots input success ⟨v,i⟩
  change (siteWires input success ((siteWires input success).symm old)).val = old.val
  exact congrArg Subtype.val ((siteWires input success).apply_symm_apply old)

/-- The ordered slots equivalence sends the coupon slot `(e, left)` to the retained arm of the
    negative edge `e` on side `left`. -/
theorem publicCheckerboardOrderedSlotsEquiv_coupon (seed : PublicBlackDart input)
    (e : PublicNegativeEdge input success) (left : Bool) :
    publicCheckerboardOrderedSlotsEquiv input success seed (.inr (.inl (e,left))) =
      .inr (publicRetainedArm input success e left) := rfl

/-- The ordered slots equivalence sends the centre slot `i` to the centre flag of the `i`-th
    contour slot of `seed`. -/
theorem publicCheckerboardOrderedSlotsEquiv_centre (seed : PublicBlackDart input)
    (i : PublicCheckerboardContourSlot input seed) :
    publicCheckerboardOrderedSlotsEquiv input success seed (.inr (.inr i)) =
      publicCheckerboardCentreFlag input success (publicCheckerboardContourSlots input success seed i) := by
  exact publicCheckerboardWireChart_spoke input success (publicCheckerboardContourSlots input success seed i) true

end SymPlGH.Record
