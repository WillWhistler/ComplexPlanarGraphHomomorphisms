module

public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement
public import SymPlGH.Problem.NativeSeam.NativeSeamNamedExteriorReplacement

/-!
# Evaluate the constructed replacement on its unchanged exterior
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

open SymPlGH.TwoSorted.NativeSourceOneRoster Set
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  {A : NativeSeamPlacement R Port Wire} {selected : Finset C} {clip : Option (A.ExteriorClip (selected : Set C))}
  (patch : RegionReplacement A (selected : Set C) NewPort E clip)

local notation "OldOutside" => {c : C // c ∉ selected}
local notation "NewSite" => (OldOutside) ⊕ Y
local notation "OldInside" => A.internalWires (selected : Set C)
local notation "NewInside" => patch.placement.internalWires (range Sum.inr)

/-- The common exterior assignment is fixed by the unchanged
directed wire names and shores of the constructed replacement. -/
def exteriorColours : A.graph.CutExterior (OldInside) ≃ patch.placement.graph.CutExterior (NewInside) :=
  NativeSeamGraph.cutExteriorOfWireNames A.graph patch.placement.graph (OldInside) (NewInside)
    patch.exteriorWireEquiv patch.exteriorWireEquiv_shore

/-- The selected pieces in the sewn result are exactly the
pieces of the supplied replacement. -/
def insertedRegion (selected : Finset C) (Y : Type) [Fintype Y] : Finset ({c : C // c ∉ selected} ⊕ Y) :=
  Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩

variable [Fintype C] [Fintype Wire] [Fintype Y] [Fintype E]

def keptSites : (OldOutside) ≃ {c : NewSite // c ∉ insertedRegion selected Y} := by
  let name : (OldOutside) → {c : NewSite // c ∉ insertedRegion selected Y} := fun c => ⟨.inl c,by
    intro hit
    obtain ⟨_,_,impossible⟩ := Finset.mem_map.mp hit
    cases impossible⟩
  refine Equiv.ofBijective name ⟨fun a b same => Sum.inl.inj (congrArg Subtype.val same),?_⟩
  rintro ⟨(c | c),off⟩
  · exact ⟨c,rfl⟩
  · exact (off (Finset.mem_map.mpr ⟨c,Finset.mem_univ c,rfl⟩)).elim

/-- A pointwise regional comparison extends to the contraction of
the actual sewn graph. The unchanged outside tables, directions,
and colour assignment are consequences of the placement writer. -/
theorem tensorContraction_of_region
    (factor : P.field.K)
    (localValue : ∀ a : A.graph.CutExterior (OldInside), A.graph.cutInsideTensor (OldInside) selected a =
      factor * patch.placement.graph.cutInsideTensor (NewInside) (insertedRegion selected Y)
          (patch.exteriorColours a)) :
    A.tensorContraction = factor * patch.placement.tensorContraction := by
  let B := patch.placement
  let names := patch.exteriorWireEquiv
  let retained := keptSites (selected := selected) (Y := Y)
  let ports (c : (OldOutside)) : Port c.val ≃ RegionReplacementPort (selected : Set C) Port NewPort (retained c).val :=
    Equiv.refl _
  have outside (c : (OldOutside)) (p : Port c.val) : A.seam c.val p ∉ (OldInside) :=
    A.seam_exterior (selected : Set C) c.property p
  have same (c : (OldOutside)) (p : Port c.val) :
      B.seam (retained c).val (ports c p) = (names ⟨A.seam c.val p,outside c p⟩).val := rfl
  refine NativeSeamGraph.tensorContraction_replace_atNamedExterior A.seam B.seam A.shore B.shore
    A.pieces B.pieces (OldInside) (NewInside) selected (insertedRegion selected Y) names patch.exteriorWireEquiv_shore
    retained ports outside same ?_ factor localValue
  intro c
  change A.pieces c.val = (A.pieces c.val).renameSocketType (Equiv.refl _) (fun _ => rfl)
  cases A.pieces c.val
  rfl

variable (single : RegionReplacement A (selected : Set C) (fun _ : Unit => A.CutSocket (selected : Set C)) Empty clip)

end SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement
