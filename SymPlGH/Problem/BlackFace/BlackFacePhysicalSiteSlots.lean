module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalSiteOwner

/-!
# Site slots are exactly the physical site flags

The original site is determined by the flag's retained dart.
Within a site, distinct old corners have disjoint contributions,
and a single corner names distinct arm and spoke flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFacePhysicalSiteSlots.map := publicBlockFaceMap input
open BlackFacePhysicalSiteSlots
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

private abbrev atCorner := publicCheckerboardSiteAt input success
abbrev BlackFacePhysicalSiteSlots.flag := PublicCheckerboardDart input success
abbrev BlackFacePhysicalSiteSlots.slot := publicCheckerboardSiteDarts input success

private theorem cornerFlags_nodup (d : Fin (map input).dartCount) :
    (atCorner input success d).Nodup := by
  unfold atCorner publicCheckerboardSiteAt
  split <;> split
  · rename_i a b
    have separate : publicCheckerboardSiteArm input success d a ≠ publicCheckerboardSiteSpoke input success ⟨d,b⟩ := by
      intro same
      have typed := congrArg Subtype.val (Sum.inl.inj same)
      exact Sum.inl_ne_inr typed
    simp [separate]
  · simp
  · simp
  · simp

private theorem cornerFlags_origin (d : Fin (map input).dartCount) (f : flag input success)
    (member : f ∈ atCorner input success d) :
    publicCheckerboardDartOrigin input success f = d := by
  unfold atCorner publicCheckerboardSiteAt at member
  rcases List.mem_append.mp member with inArm | inSpoke
  · split at inArm
    · obtain rfl := List.mem_singleton.mp inArm
      rfl
    · cases inArm
  · split at inSpoke
    · obtain rfl := List.mem_singleton.mp inSpoke
      rfl
    · cases inSpoke

/-- Every retained site row lists its physical flags without a
second occurrence of any flag, even for parallel old edges. -/
theorem publicCheckerboardSiteDarts_nodup (v : PublicExteriorSite input) :
    (slot input success v).Nodup := by
  change ((checkerboardOriginalSiteRow input v).flatMap (atCorner input success)).Nodup
  apply List.nodup_flatMap.mpr
  refine ⟨fun d _ => cornerFlags_nodup input success d, ?_⟩
  apply (checkerboardOriginalSiteRow_nodup input v).imp
  intro a b separated
  change List.Disjoint (atCorner input success a) (atCorner input success b)
  apply List.disjoint_left.mpr
  intro f first second
  exact separated ((cornerFlags_origin input success a f first).symm.trans
    (cornerFlags_origin input success b f second))

/-- Numbered positions in the original site rows. -/
abbrev PublicCheckerboardSiteSlot :=
  Σ v : PublicExteriorSite input, Fin (slot input success v).length

def siteSlotFlag (s : PublicCheckerboardSiteSlot input success) :
    {f : flag input success // isPublicCheckerboardSiteFlag input success f = true} :=
  ⟨(slot input success s.1).get s.2,
    ((mem_publicCheckerboardSiteDarts input success s.1 _).mp (List.get_mem _ s.2)).1⟩

attribute [local irreducible] publicCheckerboardSiteDarts checkerboardOriginalSiteRow

/-- The complete typed set of site-side flags is precisely the
set of ordered slots in the original site rows. -/
def publicCheckerboardSiteSlots : PublicCheckerboardSiteSlot input success ≃
    {f : flag input success // isPublicCheckerboardSiteFlag input success f = true} := by
  apply Equiv.ofBijective (siteSlotFlag input success)
  constructor
  · rintro ⟨v,i⟩ ⟨w,j⟩ equal
    have values : (slot input success v).get i = (slot input success w).get j := congrArg Subtype.val equal
    have old := ((mem_publicCheckerboardSiteDarts input success v _).mp (List.get_mem _ i)).2
    have new := ((mem_publicCheckerboardSiteDarts input success w _).mp (List.get_mem _ j)).2
    have hosts := congrArg (publicBlockFaceHost input ∘ publicCheckerboardDartOrigin input success) values
    have same : v = w := old.symm.trans (hosts.trans new)
    subst w
    exact congrArg (Sigma.mk v) ((publicCheckerboardSiteDarts_nodup input success v).get_inj_iff.mp values)
  · rintro ⟨d,site⟩
    let host := publicBlockFaceHost input (publicCheckerboardDartOrigin input success d)
    have listed := publicCheckerboardSiteDarts_cover input success d site
    obtain ⟨i,inside,equal⟩ := List.mem_iff_getElem.mp listed
    exact ⟨⟨host,⟨i,inside⟩⟩,Subtype.ext equal⟩

end SymPlGH.Record
