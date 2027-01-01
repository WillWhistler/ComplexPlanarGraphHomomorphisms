module

public import SymPlGH.Problem.Mixed.MixedEntranceConnectorEnds
public import SymPlGH.Problem.Mixed.MixedEntranceHostInterior
public import SymPlGH.Problem.NativeSeam.NativeSeamDiskAssembly
public import SymPlGH.Problem.ClosedDiskSimultaneousCollars

/-!
# One planar placement for the mixed original entrance

The original sites share one exact atlas. Signed midpoint comparisons
and their four vacuum leads occupy their counted collars. Each direct
host crosses only its own empty midpoint disc.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion Set unitInterval
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inl v)))

local notation "N" => mixedEntranceGraph A row width J arity old
local notation "W" => mixedEntranceWidth (H := H) width
local notation "outside" => fineRibbonDrawing A.strip A.strips W

variable (originalDrawing : ∀ v : V, PlaneDrawing ((mixedEntranceGraph A row width J arity old).localGraph (Sum.inl v)))
  (placed : ∀ e, PlacedComparisonOnOriginalStrips (J e) A.strip (.inl e) (row e) A.strips (mixedEntranceWidth width)
      (arity e))
  {radius : ℝ} (sources : ∀ e, PlacedVacuumConnectors (placed e) radius)

local notation "drawing" => mixedEntrancePieceDrawing A row width J arity old originalDrawing placed sources
local notation "railCurve" => mixedEntranceConnector A row width radius

private def mixedPiecePlate : EntrancePaidSite V E → V ⊕ (E ⊕ H)
  | .inl v => .inl v
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr (e,_)) => .inr (.inl e)

local notation "wideDisk" => homeomorphicClosedDiskAtRadius (fun u => (A.vertex u).rayAligned.chart) (fun _ => radius)
local notation "hostDisk[" h "]" => (A.vertex (Sum.inr (Sum.inr h))).rayAligned.disk

variable (wide : 1 < radius)
  (apart : Pairwise fun i j : V ⊕ (E ⊕ H) => Disjoint
    (homeomorphicClosedDiskAtRadius (fun v => (A.vertex v).rayAligned.chart) (fun _ => radius) i)
    (homeomorphicClosedDiskAtRadius (fun v => (A.vertex v).rayAligned.chart) (fun _ => radius) j))
  (originalIn : ∀ v, (originalDrawing v).support ⊆ (A.vertex (.inl v)).rayAligned.disk)

private theorem mixed_owner_support (e : E) :
    (drawing (.inr (.inl e))).support = (placed e).drawing.support := (placed e).drawing.support_transport _

private theorem mixed_left_support (e : E) :
    (drawing (.inr (.inr (e, false)))).support = (sources e).leftSource.support :=
        (sources e).leftSource.support_transport _

private theorem mixed_right_support (e : E) :
    (drawing (.inr (.inr (e, true)))).support = (sources e).rightSource.support :=
        (sources e).rightSource.support_transport _

include wide in
private theorem original_wide_disk (c : V ⊕ (E ⊕ H)) : (A.vertex c).rayAligned.disk ⊆ wideDisk c :=
  image_mono (Metric.closedBall_subset_closedBall wide.le)

include wide originalIn in
private theorem mix_within : ∀ c : EntrancePaidSite V E, (drawing c).support ⊆ wideDisk (mixedPiecePlate c) := by
  rintro (v | (e | ⟨e,b⟩))
  · exact (originalIn v).trans (original_wide_disk A wide (.inl v))
  · rw [mixed_owner_support]
    exact subset_union_right.trans (sources e).sourceBounds
  · cases b
    · rw [mixed_left_support]
      exact subset_union_right.trans (subset_union_left.trans (sources e).sourceBounds)
    · rw [mixed_right_support]
      exact subset_union_left.trans (subset_union_left.trans (sources e).sourceBounds)

private theorem source_site_disjoint (e : E) (b : Bool) :
    Disjoint (drawing (.inr (.inr (e,b)))).support (drawing (.inr (.inl e))).support := by
  cases b
  · rw [mixed_owner_support,mixed_left_support]
    exact (sources e).leftApart
  · rw [mixed_owner_support,mixed_right_support]
    exact (sources e).rightApart

private theorem two_banks_disjoint (e : E) {b t : Bool} (different : b ≠ t) :
    Disjoint (drawing (.inr (.inr (e,b)))).support (drawing (.inr (.inr (e,t)))).support := by
  cases b <;> cases t
  · exact (different rfl).elim
  · rw [mixed_left_support,mixed_right_support]
    exact (sources e).disjointSources
  · rw [mixed_left_support,mixed_right_support]
    exact (sources e).disjointSources.symm
  · exact (different rfl).elim

include wide apart originalIn in
theorem mixed_pieces_disjoint : Pairwise fun c d => Disjoint (drawing c).support (drawing d).support := by
  intro c d different
  by_cases together : mixedPiecePlate (H := H) c = mixedPiecePlate d
  · rcases c with (v | (e | ⟨e,b⟩)) <;> rcases d with (u | (f | ⟨f,t⟩))
    · exact (different (congrArg Sum.inl (Sum.inl.inj together))).elim
    · exact (Sum.inl_ne_inr together).elim
    · exact (Sum.inl_ne_inr together).elim
    · exact (Sum.inr_ne_inl together).elim
    · exact (different (congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj together)))).elim
    · have same : e = f := Sum.inl.inj (Sum.inr.inj together)
      subst f
      exact (source_site_disjoint A row width J arity old originalDrawing placed sources e t).symm
    · exact (Sum.inr_ne_inl together).elim
    · have same : e = f := Sum.inl.inj (Sum.inr.inj together)
      subst f
      exact source_site_disjoint A row width J arity old originalDrawing placed sources e b
    · have same : e = f := Sum.inl.inj (Sum.inr.inj together)
      subst f
      exact two_banks_disjoint A row width J arity old originalDrawing placed sources e
          (fun equal => different (equal ▸ rfl))
  · exact (apart together).mono (mix_within A row width J arity old originalDrawing placed sources wide originalIn c)
      (mix_within A row width J arity old originalDrawing placed sources wide originalIn d)

include originalIn in
theorem mixed_fine_off_piece (a : EntranceFineLane W) (t : unitInterval) (active : Inside t) :
    ∀ c, (outside).curve a t ∉ (drawing c).support := by
  have onStrip : (outside).curve a t ∈ (outside).support := Or.inr (mem_iUnion.mpr ⟨a,t,rfl⟩)
  rintro (v | (e | ⟨e,b⟩)) hit
  · exact fineRibbonDrawing_off_disks A.strip A.strips W a t active (.inl v) (originalIn v hit)
  · rw [mixed_owner_support] at hit
    have together : (outside).curve a t ∈ (placed e).drawing.support ∩ (outside).support := ⟨hit,onStrip⟩
    rw [(placed e).shared] at together
    rcases together with ⟨i,read⟩ | ⟨i,read⟩
    · exact (outside).interior_avoids a t active _ ((originalComparisonSocket_read A.strip (.inl e) (row e) A.strips W
        true i).trans read).symm
    · exact (outside).interior_avoids a t active _ ((originalComparisonSocket_read A.strip (.inl e) (row e) A.strips W
        false i).trans read).symm
  · apply Set.disjoint_left.mp (sources e).sourcesOutside _ onStrip
    cases b
    · exact Or.inr ((mixed_left_support A row width J arity old originalDrawing placed sources e) ▸ hit)
    · exact Or.inl ((mixed_right_support A row width J arity old originalDrawing placed sources e) ▸ hit)

include wide apart originalIn in
theorem mixed_vacuum_off_piece (e : E) (b : Bool) (i : Fin 2) (t : unitInterval) (active : Inside t)
    (c : EntrancePaidSite V E) : railCurve (.inl (.inr (e,b,i))) t ∉ (drawing c).support := by
  intro hit
  by_cases same : (.inr (.inl e) : V ⊕ (E ⊕ H)) = mixedPiecePlate c
  · rcases c with (v | (f | ⟨f,bank⟩))
    · exact (Sum.inr_ne_inl same).elim
    · have named : e = f := Sum.inl.inj (Sum.inr.inj same)
      subst f
      exact (sources e).avoidsOwner b i t active ((mixed_owner_support A row width J arity old originalDrawing placed
          sources e) ▸ hit)
    · have named : e = f := Sum.inl.inj (Sum.inr.inj same)
      subst f
      apply (sources e).avoidsSources b i t active
      cases bank
      · exact Or.inr ((mixed_left_support A row width J arity old originalDrawing placed sources e) ▸ hit)
      · exact Or.inl ((mixed_right_support A row width J arity old originalDrawing placed sources e) ▸ hit)
  · exact disjoint_left.mp (apart same) ((sources e).connectorBounds b i t)
      (mix_within A row width J arity old originalDrawing placed sources wide originalIn c hit)

private theorem physicalHostPlate_other (h : H) (c : EntrancePaidSite V E) :
    (.inr (.inr h) : V ⊕ (E ⊕ H)) ≠ mixedPiecePlate c := by
  rcases c with (v | (e | ⟨e,b⟩))
  · exact Sum.inr_ne_inl
  · exact fun same => Sum.inr_ne_inl (Sum.inr.inj same)
  · exact fun same => Sum.inr_ne_inl (Sum.inr.inj same)

include wide apart originalIn in
theorem mixed_host_off_piece (h : H) (t : unitInterval) (active : Inside t) (c : EntrancePaidSite V E) :
    railCurve (.inr h) t ∉ (drawing c).support := by
  intro hit
  rcases mixedHostRibbonPath_interior_cases A width h t active with middle | ⟨b,s,inward,along⟩
  · exact disjoint_left.mp (apart (physicalHostPlate_other h c)) (original_wide_disk A wide _ middle)
      (mix_within A row width J arity old originalDrawing placed sources wide originalIn c hit)
  · exact mixed_fine_off_piece A row width J arity old originalDrawing placed sources originalIn (mixedHostLane width h b)
      s inward c (along ▸ hit)

include placed sources wide apart in
private theorem vacuum_avoids_whole_host (e : E) (b : Bool) (i : Fin 2) (t : unitInterval) (h : H) :
    railCurve (.inl (.inr (e,b,i))) t ∉ range (mixedHostRibbonPath A width h) := by
  intro onHost
  have clear (s : Bool) : railCurve (.inl (.inr (e,b,i))) t ∉ range ((outside).curve (mixedHostLane width h s)) := by
    rintro ⟨u,hit⟩
    exact (sources e).avoidsStrips b i t (Or.inr (mem_iUnion.mpr ⟨mixedHostLane width h s,u,hit⟩))
  rcases mixedHostRibbonPath_within A width h onHost with (first | middle) | last
  · exact clear false first
  · have different : (.inr (.inl e) : V ⊕ (E ⊕ H)) ≠ .inr (.inr h) := fun same => Sum.inl_ne_inr (Sum.inr.inj same)
    exact disjoint_left.mp (apart different) ((sources e).connectorBounds b i t) (original_wide_disk A wide _ middle)
  · exact clear true last

include placed sources wide apart in
theorem mixedConnectors_injective (a b : MixedEntranceRail (H := H) width) (s t : unitInterval)
    (hs : Inside s) (ht : Inside t) (same : railCurve a s = railCurve b t) : a = b ∧ s = t := by
  rcases a with (left | h) <;> rcases b with (right | k)
  · rcases left with (lane | ⟨e,b,i⟩) <;> rcases right with (other | ⟨f,c,j⟩)
    · obtain ⟨name,clock⟩ := (outside).interior_injective _ _ s t hs ht same
      let signed? : EntranceFineLane W → Option (EntranceFineLane width)
        | ⟨(.inl e,b),i⟩ => some ⟨(e,b),i⟩
        | ⟨(.inr _,_),_⟩ => none
      have rail : lane = other := by
        rcases lane with ⟨⟨e,b⟩,i⟩
        rcases other with ⟨⟨f,c⟩,j⟩
        exact Option.some.inj (congrArg signed? name)
      exact ⟨congrArg (Sum.inl ∘ Sum.inl) rail,clock⟩
    · obtain ⟨⟨e,b⟩,i⟩ := lane
      have onOld : (outside).curve ⟨(.inl e,b),i⟩ s ∈ (outside).support := Or.inr (mem_iUnion.mpr ⟨_,s,rfl⟩)
      exact ((sources f).avoidsStrips c j t (same ▸ onOld)).elim
    · obtain ⟨⟨f,c⟩,j⟩ := other
      have onOld : (outside).curve ⟨(.inl f,c),j⟩ t ∈ (outside).support := Or.inr (mem_iUnion.mpr ⟨_,t,rfl⟩)
      exact ((sources e).avoidsStrips b i s (same.symm ▸ onOld)).elim
    · by_cases original : e = f
      · subst f
        obtain ⟨port,clock⟩ := completedVacuumConnector_injective (A.vertex (.inr (.inl e))).rayAligned.chart
          (row e).base (comparison_input_gap A.strip (.inl e) (row e)) radius wide same
        exact ⟨congrArg (fun p : Bool × Fin 2 => (Sum.inl (Sum.inr (e, p)) : MixedEntranceRail (H := H) width)) port,
            clock⟩
      · have distinct : (.inr (.inl e) : V ⊕ (E ⊕ H)) ≠ .inr (.inl
          f) := fun eq => original (Sum.inl.inj (Sum.inr.inj eq))
        exact (disjoint_left.mp (apart distinct) ((sources e).connectorBounds b i s)
          (same.symm ▸ (sources f).connectorBounds c j t)).elim
  · rcases left with (⟨⟨e,b⟩,i⟩ | ⟨e,b,i⟩)
    · exact (disjoint_left.mp (mixedHostRibbonPath_disjoint_fine A width k ⟨(.inl e,b),i⟩ Sum.inl_ne_inr)
        (mem_range_self t) ⟨s,same⟩).elim
    · exact (vacuum_avoids_whole_host A row width J arity placed sources wide apart e b i s k ⟨t,same.symm⟩).elim
  · rcases right with (⟨⟨e,b⟩,i⟩ | ⟨e,b,i⟩)
    · exact (disjoint_left.mp (mixedHostRibbonPath_disjoint_fine A width h ⟨(.inl e,b),i⟩ Sum.inl_ne_inr)
        (mem_range_self s) ⟨t,same.symm⟩).elim
    · exact (vacuum_avoids_whole_host A row width J arity placed sources wide apart e b i t h ⟨s,same⟩).elim
  · by_cases named : h = k
    · subst k
      exact ⟨rfl,mixedHostRibbonPath_simple A width h same⟩
    · exact (disjoint_left.mp (mixedHostRibbonPaths_disjoint A width named) (mem_range_self s) ⟨t,same.symm⟩).elim

include wide apart originalIn in
/-- The exact original pieces, paid comparison and bank drawings,
and direct host connectors give one common planar placement. -/
def mixedEntranceConnectorPlacement
    (original_marks : ∀ v (p : EntranceSitePort G W (.inl v)),
      (originalDrawing v).point ((N).ports (.inl v) p) = (outside).point (p.val,!p.val.1.2)) :
    (N).ConnectorPlacement (mixedEntranceEnds G width) where
  region c := (drawing c).support
  separated := mixed_pieces_disjoint A row width J arity old originalDrawing placed sources wide apart originalIn
  piece := drawing
  points _ v := Or.inl ⟨v,rfl⟩
  interiors _ e t _ := Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  connector := railCurve
  endsAt := mixedEntranceConnector_ends A row width J arity old originalDrawing placed sources original_marks
  separate_connectors := mixedConnectors_injective A row width J arity placed sources wide apart
  avoid_pieces
    | .inl (.inl ⟨(e,b),i⟩),t,live => mixed_fine_off_piece A row width J arity old originalDrawing placed sources originalIn ⟨(.inl e,b),i⟩ t live
    | .inl (.inr (e,b,i)),t,live => mixed_vacuum_off_piece A row width J arity old originalDrawing placed sources wide apart originalIn e b i t live
    | .inr h, t,
        live => mixed_host_off_piece A row width J arity old originalDrawing placed sources wide apart originalIn h t live

end SymPlGH.TwoSorted.NativeSourceOneRoster
