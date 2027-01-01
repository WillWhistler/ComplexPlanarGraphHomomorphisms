module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketCurrent
public import SymPlGH.Problem.BlackFace.BlackFaceNativeCertifiedRail

/-!
# Match checkerboard currents at the original occurrence addresses

The signed arm is matched by its original edge end. The matrix
rail is matched by its face visit and its row or column role.
Only the component at the shore of a wire enters the residue law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)
    (pieces : CheckerboardNativePieces input success seed R)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "EndCurrent" => checkerboardNativeEndCurrent R input success seed pieces
/-- The site at a position of a face. -/
abbrev checkerboardNativeFaceSite (f : CheckerboardNativeFace input seed) (j : Fin (checkerboardNativeFaceWidth input seed f)) :=
  (checkerboardSiteLeafDarts input).symm
    (publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f j))

private theorem socketCurrent_at (c : Coupon) (p : Socket c) :
    EndCurrent ((Ends) ⟨c,p⟩).1 ((Ends) ⟨c,p⟩).2 = (pieces c).socketCurrent p := by
  unfold checkerboardNativeEndCurrent NativeSeamGraph.endCurrent
  rw [show (((Ends) ⟨c,p⟩).1,((Ends) ⟨c,p⟩).2) = (Ends) ⟨c,p⟩ from rfl,Equiv.symm_apply_apply]
  rfl

/-- Read the two ends of a signed wire in their literal endpoint roles. -/
theorem checkerboardNativeEndCurrent_signed (e : PublicNegativeEdge input success) (dir : Bool) :
    let arm := checkerboardSignedArmWires input success (e,dir)
    EndCurrent (.inl (e,dir)) false = (pieces (.inl arm.1)).socketCurrent (.inl arm.2) ∧
      EndCurrent (.inl (e,dir)) true = (pieces (.inr (.inl e))).socketCurrent dir := by
  intro arm
  have siteAddress : (Ends) ⟨.inl arm.1,.inl arm.2⟩ = (.inl (e,dir),false) := by
    apply Prod.ext
    · refine (checkerboardNativeSocketEnds_wire input success seed _ _).trans ?_
      change Sum.inl ((checkerboardSignedArmWires input success).symm arm) = Sum.inl (e,dir)
      exact congrArg Sum.inl ((checkerboardSignedArmWires input success).symm_apply_apply (e,dir))
    · exact checkerboardNativeSocketEnds_site input success seed arm.1 (.inl arm.2)
  have signedAddress : (Ends) ⟨.inr (.inl e),dir⟩ = (.inl (e,dir),true) := rfl
  constructor
  · have read := socketCurrent_at R input success seed pieces (.inl arm.1) (.inl arm.2)
    rwa [siteAddress] at read
  · have read := socketCurrent_at R input success seed pieces (.inr (.inl e)) dir
    rwa [signedAddress] at read

/-- Read the two ends of one matrix rail without identifying
different visits of the same vertex to a face. -/
theorem checkerboardNativeEndCurrent_face (f : CheckerboardNativeFace input seed)
    (j : Fin (checkerboardNativeFaceWidth input seed f)) (rail : Fin 2) :
    let d := publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f j)
    let leaf := checkerboardNativeFaceSite input success seed f j
    EndCurrent (.inr (d,rail)) false = (pieces (.inl leaf.1)).socketCurrent (.inr (leaf.2,rail)) ∧
      EndCurrent (.inr (d,rail)) true = (pieces (.inr (.inr f))).socketCurrent (j,rail) := by
  intro d leaf
  have siteAddress : (Ends) ⟨.inl leaf.1,.inr (leaf.2,rail)⟩ = (.inr (d,rail),false) := by
    apply Prod.ext
    · refine (checkerboardNativeSocketEnds_wire input success seed _ _).trans ?_
      change Sum.inr (checkerboardSiteLeafDarts input leaf,rail) = Sum.inr (d,rail)
      exact congrArg (fun dart => Sum.inr (dart,rail)) ((checkerboardSiteLeafDarts input).apply_symm_apply d)
    · exact checkerboardNativeSocketEnds_site input success seed leaf.1 (.inr (leaf.2,rail))
  have faceAddress : (Ends) ⟨.inr (.inr f),(j,rail)⟩ = (.inr (d,rail),true) := by
    cases f <;> rfl
  constructor
  · have read := socketCurrent_at R input success seed pieces (.inl leaf.1) (.inr (leaf.2,rail))
    rwa [siteAddress] at read
  · have read := socketCurrent_at R input success seed pieces (.inr (.inr f)) (j,rail)
    rwa [faceAddress] at read

private theorem neutral_of_socketGrades (side : Bool) {first second firstTarget secondTarget : R.PortCurrent}
    (firstRead : R.CurrentNeutral side (first-firstTarget)) (secondRead : R.CurrentNeutral side (second-secondTarget))
    (targets : R.CurrentNeutral side (firstTarget+secondTarget)) : R.CurrentNeutral side (first+second) := by
  have neutral := R.currentNeutral_add side (R.currentNeutral_add side firstRead secondRead) targets
  have sum : (first-firstTarget)+(second-secondTarget)+(firstTarget+secondTarget) = first+second := by abel
  rwa [sum] at neutral

/-- The typed operator grades suffice to test every physical
seam of the actual checkerboard before any roster is printed. -/
theorem checkerboardNativePortBalance_of_socketGrades
    (grade : (c : CheckerboardNativeCoupon input success seed) →
      CheckerboardNativeSocket input success seed c → R.PortCurrent)
    (read : ∀ c p, R.CurrentNeutral
      (checkerboardNativeWireShore input success (checkerboardNativeSocketWire input success seed c p))
      ((pieces c).socketCurrent p - grade c p))
    (signed : ∀ e dir, let arm := checkerboardSignedArmWires input success (e,dir)
      R.CurrentNeutral (!dir) (grade (.inl arm.1) (.inl arm.2) + grade (.inr (.inl e)) dir))
    (faces : ∀ f j rail, let leaf := checkerboardNativeFaceSite input success seed f j
      R.CurrentNeutral false (grade (.inl leaf.1) (.inr (leaf.2,rail)) + grade (.inr (.inr f)) (j,rail))) :
    ∀ w, R.CurrentNeutral (checkerboardNativeWireShore input success w)
      (EndCurrent w false + EndCurrent w true) := by
  have faceLaw (f : CheckerboardNativeFace input seed)
      (j : Fin (checkerboardNativeFaceWidth input seed f)) (rail : Fin 2) :
      let d := publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f j)
      R.CurrentNeutral false (EndCurrent (.inr (d,rail)) false + EndCurrent (.inr (d,rail)) true) := by
    intro d
    let leaf := checkerboardNativeFaceSite input success seed f j
    have names := checkerboardNativeEndCurrent_face R input success seed pieces f j rail
    rw [names.1,names.2]
    exact neutral_of_socketGrades R false (read (.inl leaf.1) (.inr (leaf.2,rail)))
      (read (.inr (.inr f)) (j,rail)) (faces f j rail)
  rintro (⟨e,dir⟩ | ⟨dart,rail⟩)
  · let arm := checkerboardSignedArmWires input success (e,dir)
    have names := checkerboardNativeEndCurrent_signed R input success seed pieces e dir
    rw [names.1,names.2]
    have atSite := read (.inl arm.1) (.inl arm.2)
    change R.CurrentNeutral (!((checkerboardSignedArmWires input success).symm arm).2) _ at atSite
    rw [show (checkerboardSignedArmWires input success).symm arm = (e,dir) from
      (checkerboardSignedArmWires input success).symm_apply_apply (e,dir)] at atSite
    exact neutral_of_socketGrades R (!dir) atSite (read (.inr (.inl e)) dir) (signed e dir)
  · obtain ⟨slot,rfl⟩ := (publicCheckerboardContourSlots input success seed).surjective dart
    rcases slot with j | ⟨f,j⟩
    · exact faceLaw none j rail
    · exact faceLaw (some f) j rail

end SymPlGH.Record
