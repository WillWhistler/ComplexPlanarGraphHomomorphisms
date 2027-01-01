module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalSiteCyclic

/-!
# Exact ownership of each physical site flag

The retained arm and the site side of a spoke belong to the
same original site as their original dart. The other endpoint
of each wire is recorded in a signed coupon or a face contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFacePhysicalSiteOwner.original := publicBlockFaceMap input
open BlackFacePhysicalSiteOwner
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (original input))).1 = true)

abbrev BlackFacePhysicalSiteOwner.dart := PublicCheckerboardDart input success
abbrev BlackFacePhysicalSiteOwner.origin := publicCheckerboardDartOrigin input success

/-- The flag is an actual port of an original site. -/
def isPublicCheckerboardSiteFlag : dart input success → Bool
  | .inl ⟨.inl _,_⟩ => true
  | .inl ⟨.inr (_,outer),_⟩ => !outer
  | .inr _ => false

private theorem mem_publicCheckerboardSiteAt (corner : Fin (original input).dartCount)
    (f : dart input success) :
    f ∈ publicCheckerboardSiteAt input success corner ↔
      isPublicCheckerboardSiteFlag input success f = true ∧ origin input success f = corner := by
  constructor
  · intro member
    unfold publicCheckerboardSiteAt at member
    rcases List.mem_append.mp member with inArm | inSpoke
    · split at inArm
      · obtain rfl := List.mem_singleton.mp inArm
        exact ⟨rfl,rfl⟩
      · cases inArm
    · split at inSpoke
      · obtain rfl := List.mem_singleton.mp inSpoke
        exact ⟨rfl,rfl⟩
      · cases inSpoke
  · rintro ⟨atSite,atCorner⟩
    rcases f with ⟨(d | ⟨d,outer⟩),kept⟩ | d
    · change d = corner at atCorner
      subst corner
      have selected := (mem_faceSpokeRetained_old (computedCheckerboardBit (original input))
        (publicSpokeNegative input success) d).mp kept
      unfold publicCheckerboardSiteAt
      rw [dite_eq_left selected]
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
    · cases outer
      · change d.val = corner at atCorner
        subst corner
        unfold publicCheckerboardSiteAt
        rw [dite_eq_left d.property]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · exact (Bool.false_ne_true atSite).elim
    · exact (Bool.false_ne_true atSite).elim

/-- There is exactly one site row containing a site-side flag,
and it is the site of that flag's original public dart. -/
theorem mem_publicCheckerboardSiteDarts (v : PublicExteriorSite input) (f : dart input success) :
    f ∈ publicCheckerboardSiteDarts input success v ↔
      isPublicCheckerboardSiteFlag input success f = true ∧
        publicBlockFaceHost input (origin input success f) = v := by
  change f ∈ (checkerboardOriginalSiteRow input v).flatMap (publicCheckerboardSiteAt input success) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨corner,host,member⟩
    obtain ⟨side,source⟩ := (mem_publicCheckerboardSiteAt input success corner f).mp member
    exact ⟨side,source.symm ▸ (mem_checkerboardOriginalSiteRow input v corner).mp host⟩
  · rintro ⟨side,host⟩
    exact ⟨origin input success f,(mem_checkerboardOriginalSiteRow input v _).mpr host,
      (mem_publicCheckerboardSiteAt input success _ f).mpr ⟨side,rfl⟩⟩

/-- Any actual site flag is housed in the original public site
indexed by its retained dart. -/
theorem publicCheckerboardSiteDarts_cover (f : dart input success)
    (site : isPublicCheckerboardSiteFlag input success f = true) :
    f ∈ publicCheckerboardSiteDarts input success (publicBlockFaceHost input (origin input success f)) :=
  (mem_publicCheckerboardSiteDarts input success _ f).mpr ⟨site,rfl⟩

end SymPlGH.Record
