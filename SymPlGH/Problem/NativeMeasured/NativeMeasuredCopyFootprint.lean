module

public import SymPlGH.Problem.Native.NativeCopyRegionValue
public import SymPlGH.Problem.Paid.PaidSavedHostTileTree
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackConnected

/-!
# Obtain the paid COPY region from its actual tile connectors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Source SymPlGH.Source.MapCode Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire} {selected : Set Site}

local notation "owner" => fun p : Wire × Bool => (A.ends.symm p).1
local notation "inside" => (A.internalTileSubgraph selected)

private theorem copyLink_atOwner {p r : Wire × Bool} (same : (owner) p = (owner) r) (use : (owner) p ∈ selected) :
    ∃ link : A.HostSocketLink p r, link.UsesTilesOutside selectedᶜ := by
  rcases left : A.ends.symm p with ⟨c,i⟩
  rcases right : A.ends.symm r with ⟨d,j⟩
  have atSite : c = d := (congrArg Sigma.fst left).symm.trans (same.trans (congrArg Sigma.fst right))
  have chosen : c ∈ selected := by
    change (A.ends.symm p).1 ∈ selected at use
    rwa [left] at use
  subst d
  have first : A.ends ⟨c,i⟩ = p := by rw [← left,Equiv.apply_symm_apply]
  have last : A.ends ⟨c,j⟩ = r := by rw [← right,Equiv.apply_symm_apply]
  refine ⟨first ▸ last ▸ HostSocketLink.tile c i j,?_⟩
  cases first
  cases last
  exact fun off => off chosen

private theorem copyLink_follow {s t : Site} (reaches : (inside).Reachable s t) :
    ∀ p : Wire × Bool, (owner) p = s →
      ∃ r : Wire × Bool, (owner) r = t ∧ ∃ link : A.HostSocketLink p r, link.UsesTilesOutside selectedᶜ := by
  have across (w : Wire) (b : Bool) (use : w ∈ A.internalWires selected) (p : Wire × Bool)
      (atPin : (owner) p = (owner) (w,b)) :
      ∃ r : Wire × Bool, (owner) r = (owner) (w,!b) ∧ ∃ link : A.HostSocketLink p r, link.UsesTilesOutside selectedᶜ := by
    have chosen : (owner) p ∈ selected := by
      rw [atPin]
      exact use b
    obtain ⟨face,live⟩ := copyLink_atOwner atPin chosen
    exact ⟨(w,!b),rfl,face.join (.connector w b),live,trivial⟩
  induction reaches with
  | refl s use =>
    intro p named
    exact ⟨p,named,copyLink_atOwner rfl (named.symm ▸ use)⟩
  | forward w use => exact across w false use
  | backward w use => exact across w true use
  | trans _ _ earlier later =>
    intro p named
    obtain ⟨r,atR,first,kept⟩ := earlier p named
    obtain ⟨u,atU,last,lastKept⟩ := later r atR
    exact ⟨u,atU,first.join last,kept,lastKept⟩

/-- A walk of the actual internal connectors gives a path through
the corresponding paid tiles, with both directed ends remembered. -/
theorem exists_hostSocketLink_within_of_tileReachable {p r : Wire × Bool}
    (reaches : (inside).Reachable ((owner) p) ((owner) r)) (atTarget : (owner) r ∈ selected) :
    ∃ link : A.HostSocketLink p r, link.UsesTilesOutside selectedᶜ := by
  obtain ⟨last,same,front,kept⟩ := copyLink_follow reaches p rfl
  obtain ⟨rear,live⟩ := copyLink_atOwner same (same.symm ▸ atTarget)
  exact ⟨front.join rear,kept,live⟩

variable {region : Finset Site} (anchor : A.CutSocket (region : Set Site))
  (side : Bool) (scale : Site → P.field.Kˣ)

/-- Use the measured split, merge and sleeve tables on the actual
connected COPY footprint. The connector tree determines the paths
needed by the cut tensor read. -/
theorem PaidCopyRegion.of_internal_tile_subgraph
    (reaches : ∀ c ∈ region,
      (A.internalTileSubgraph (region : Set Site)).Reachable ((owner) (anchor.val.1.val,anchor.val.2)) c)
    (grade : ∀ c ∈ region, ∀ p : Port c, A.shore (A.seam c p) = side)
    (delta : ∀ c ∈ region, ∀ colour : Port c → Fin q,
      (A.pieces c).socketTensor (cyclicShoreColour side ∘ colour) =
        if ∀ p r, colour p = colour r then (scale c : P.field.K) else 0) :
    PaidCopyRegion anchor side scale := by
  refine ⟨grade,delta,?_⟩
  intro c use p
  apply exists_hostSocketLink_within_of_tileReachable (atTarget := anchor.property)
  change (A.internalTileSubgraph (region : Set Site)).Reachable
    (A.ends.symm (A.ends ⟨c,p⟩)).1 ((owner) (anchor.val.1.val,anchor.val.2))
  rw [Equiv.symm_apply_apply]
  exact reachable_symm (reaches c use)

end SymPlGH.TwoSorted.NativeSeamPlacement
