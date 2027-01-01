module

public import SymPlGH.Problem.NativeSeam.NativeSeamFactorChildren

/-!
# Compose refinements on the same named rails and retained factors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire Site' Wire' Site'' Wire'' : Type}
  {Port : Site → Type} {Port' : Site' → Type} {Port'' : Site'' → Type}
  {A : NativeSeamPlacement R Port Wire} {B : NativeSeamPlacement R Port' Wire'}
  {C : NativeSeamPlacement R Port'' Wire''}

/-- Retain every old directed wire and the measured factors on all
sites outside the selected tile. The new site names are explicit. -/
structure RetainedFactors (A : NativeSeamPlacement R Port Wire) (B : NativeSeamPlacement R Port' Wire')
    (selected : Set Site) where
  wire : Wire ↪ Wire'
  site : {s : Site // s ∉ selected} ↪ Site'
  shore : ∀ w, B.shore (wire w) = A.shore w
  curve : ∀ w, B.placement.connector (wire w) = A.placement.connector w
  factor : ∀ (s : {s : Site // s ∉ selected}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word}, A.MeasuredFactor s.val G → B.MeasuredFactor (site s) G

/-- Transport retained measured factors without using the deleted wires.
The wire map preserves every retained incident end, and preserves the
whole connector whenever both ends survive. -/
structure RetainedMeasuredFactors (A : NativeSeamPlacement R Port Wire)
    (B : NativeSeamPlacement R Port' Wire') (selected : Set Site) where
  wire : Wire → Wire'
  site : {s : Site // s ∉ selected} ↪ Site'
  factor : ∀ (s : {s : Site // s ∉ selected}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word}, A.MeasuredFactor s.val G → B.MeasuredFactor (site s) G
  atPin : ∀ (s : {s : Site // s ∉ selected}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word} (f : A.MeasuredFactor s.val G) (i : Fin n),
      let e := A.ends ⟨s.val,f.order i⟩
      B.ends ⟨site s,(factor s f).order i⟩ = (wire e.1,e.2)
  curve : ∀ w, (∀ b, (A.ends.symm (w,b)).1 ∉ selected) →
    B.placement.connector (wire w) = A.placement.connector w

namespace RetainedMeasuredFactors

variable {selected : Set Site} (read : RetainedMeasuredFactors A B selected)

/-- Transport a directed end using the retained wire's name. -/
def endName (p : Wire × Bool) : Wire' × Bool := (read.wire p.1,p.2)

/-- The same named tile keeps its whole measured region. -/
def ReadsRegions : Prop :=
  ∀ s, B.placement.region (read.site s) = A.placement.region s.val

end RetainedMeasuredFactors

namespace RetainedFactors

variable {selected : Set Site} {next : Set Site'} (F : RetainedFactors A B selected)
  (G : RetainedFactors B C next)

/-- Compose the old names through a second local replacement.
Only the new selected site may move at that replacement. -/
def trans (keep : ∀ s, F.site s ∉ next) : RetainedFactors A C selected where
  wire := F.wire.trans G.wire
  site := {
    toFun := fun s => G.site ⟨F.site s,keep s⟩
    inj' := fun _ _ eq => F.site.injective (congrArg Subtype.val (G.site.injective eq)) }
  shore w := (G.shore (F.wire w)).trans (F.shore w)
  curve w := (G.curve (F.wire w)).trans (F.curve w)
  factor := fun s {_} {_} {_} f => G.factor ⟨F.site s,keep s⟩ (F.factor s f)

end RetainedFactors

namespace RegionReplacement

variable {selected : Set Site} {Y E : Type} {NewPort : Y → Type}
  {clip : Option (A.ExteriorClip selected)} (patch : RegionReplacement A selected NewPort E clip)

theorem retainedFactor_noLoop (s : {s : Site // s ∉ selected})
    (out : ∀ p : Port s.val, A.seam s.val p ∉ A.internalWires (({s.val} : Finset Site) : Set Site))
    (p : Port s.val) :
    patch.placement.seam (.inl s) p ∉
      patch.placement.internalWires (({Sum.inl s} : Finset ({s // s ∉ selected} ⊕ Y)) : Set _) := by
  intro internal
  let w := A.exteriorSocket selected s p
  have next : patch.placement.seam (.inl s) p = .inl w := patch.placement_retainedSeam s p
  apply out p
  intro b
  have both := internal b
  rw [next] at both
  by_cases stays : (A.ends.symm (w.val,b)).1 ∉ selected
  · rw [patch.placement_retainedEnd w b stays] at both
    exact Finset.mem_singleton.mpr (congrArg Subtype.val (Sum.inl.inj (Finset.mem_singleton.mp both)))
  · let pin : A.CutSocket selected := ⟨(w,b),not_not.mp stays⟩
    change (patch.placement.ends.symm (.inl pin.val.1,pin.val.2)).1 ∈ _ at both
    rw [patch.placement_boundaryEnd pin] at both
    exact (Sum.inr_ne_inl (Finset.mem_singleton.mp both)).elim

/-- A retained paid tile keeps its exact room, ranks and underlying
numbered gadget during the replacement in another room. -/
def retainedFactor (s : {s : Site // s ∉ selected}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word} (F : A.MeasuredFactor s.val G) :
    patch.placement.MeasuredFactor (.inl s) G where
  rank := F.rank
  input := F.input
  ports := F.ports
  outside := patch.retainedFactor_noLoop s F.outside
  room := F.room
  base := F.base
  time := F.time
  fits := F.fits
  live := F.live
  sorted := F.sorted
  point := F.point

theorem singletonNoInternal (s : Site)
    (out : ∀ p : Port s, A.seam s p ∉ A.internalWires (({s} : Finset Site) : Set Site)) (w : Wire) :
    w ∉ A.internalWires (({s} : Finset Site) : Set Site) := by
  intro inside
  rcases old : A.ends.symm (w,false) with ⟨c,p⟩
  have atSite : c = s := by
    have h := inside false
    rw [old] at h
    exact Finset.mem_singleton.mp h
  subst c
  have atWire := congrArg Prod.fst (A.ends.apply_symm_apply (w,false))
  rw [old] at atWire
  apply out p
  change (A.ends ⟨s,p⟩).1 ∈ _
  rw [atWire]
  exact inside

/-- A single loop-free tile refinement keeps every old wire
and all measured factors in the other rooms. -/
def retainedFactorsAtSingleton {s : Site}
    (patch : RegionReplacement A (({s} : Finset Site) : Set Site) NewPort E)
    (out : ∀ p : Port s, A.seam s p ∉ A.internalWires (({s} : Finset Site) : Set Site)) :
    RetainedFactors A patch.placement (({s} : Finset Site) : Set Site) where
  wire := ⟨fun w => .inl ⟨w,singletonNoInternal s out w⟩,
    fun _ _ eq => congrArg Subtype.val (Sum.inl.inj eq)⟩
  site := Function.Embedding.inl
  shore := fun _ => rfl
  curve := fun _ => rfl
  factor := fun site {_} {_} {_} f => patch.retainedFactor site f

end RegionReplacement
end SymPlGH.TwoSorted.NativeSeamPlacement
