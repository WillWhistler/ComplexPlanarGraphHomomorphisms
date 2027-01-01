module

public import SymPlGH.Problem.NativeSeam.NativeSeamRegionNamedPieces

/-!
# Refine one placed coupon by a connected family of paid pieces
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  [Fintype C] [Fintype Wire] [Fintype Y] [Fintype E]
  (A : NativeSeamPlacement R Port Wire) (site : C)

abbrev singletonCut (site : C) : Finset C := {site}

local notation "OldInside" => A.internalWires (singletonCut site : Set C)

variable (patch : RegionReplacement A (singletonCut site : Set C) NewPort E)
  (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (singletonCut site : Set C))
omit [Fintype C] [Fintype Wire] [Fintype Y] [Fintype E] in
include out in
theorem singletonCut_noInternalWire (w : Wire) : w ∉ (OldInside) := by
  intro inside
  rcases old : A.ends.symm (w,false) with ⟨c,p⟩
  have atSite : c = site := by
    have h := inside false
    rw [old] at h
    exact Finset.mem_singleton.mp h
  subst c
  have atWire := congrArg Prod.fst (A.ends.apply_symm_apply (w,false))
  rw [old] at atWire
  exact out p (by
    change (A.ends ⟨site,p⟩).1 ∈ (OldInside)
    rw [atWire]
    exact inside)

omit [Fintype Y] [Fintype E] in
include out in
/-- The exact open entry of a single tile whose ports all meet the exterior. -/
theorem cutInsideTensor_atSingleTile (outside : A.graph.CutExterior (OldInside))
    (pins : A.graph.CutInterior (OldInside)) :
    A.graph.cutInsideTensor (OldInside) (singletonCut site) outside =
      (A.pieces site).socketTensor
        (A.graph.sharedColour ((A.graph.cutColourChart (OldInside)).symm (outside,pins)) ∘ A.seam site) := by
  have empty := A.singletonCut_noInternalWire site out
  let before := (A.graph.cutColourChart (OldInside)).symm (outside,pins)
  unfold NativeSeamGraph.cutInsideTensor
  simp only [singletonCut,Finset.prod_singleton]
  refine (Finset.sum_eq_single pins ?_ ?_).trans
    (NativeSourceOneRoster.entranceLocalTensor_ofOrderedPieces A.seam A.shore A.pieces before site)
  · intro p _ different
    exact (different (Prod.ext (funext fun w => (empty w.val.val w.property).elim)
      (funext fun w => (empty w.val.val w.property).elim))).elim
  · intro absent
    exact (absent (Finset.mem_univ _)).elim


include out in
/-- The field factor on the selected tile passes through its
named interior sum on every original exterior assignment. -/
theorem cutInsideTensor_refineConnectedPiece_scaled (factor : P.field.K)
    (value : ∀ a : A.graph.SharedAssignment,
      (A.pieces site).socketTensor (A.graph.sharedColour a ∘ A.seam site) =
        factor * ∑ inner : E → Fin q, ∏ c : Y,
          (patch.pieces c).socketTensor
            (patch.namedRegionSocket (selected := singletonCut site) a inner (c := c))) :
    ∀ outside : A.graph.CutExterior (OldInside),
      A.graph.cutInsideTensor (OldInside) (singletonCut site) outside =
        factor * patch.placement.graph.cutInsideTensor (patch.placement.internalWires (range Sum.inr))
          (RegionReplacement.insertedRegion (singletonCut site) Y) (patch.exteriorColours outside) := by
  intro outside
  have empty := A.singletonCut_noInternalWire site out
  let pins : A.graph.CutInterior (OldInside) :=
    (fun w => (empty w.val.val w.property).elim, fun w => (empty w.val.val w.property).elim)
  let before := (A.graph.cutColourChart (OldInside)).symm (outside,pins)
  have atOld := A.cutInsideTensor_atSingleTile site out outside pins
  exact atOld.trans ((value before).trans
    (congrArg (factor * ·) (patch.cutInsideTensor_atNamedPieces (selected := singletonCut site) outside pins)).symm)

end SymPlGH.TwoSorted.NativeSeamPlacement
