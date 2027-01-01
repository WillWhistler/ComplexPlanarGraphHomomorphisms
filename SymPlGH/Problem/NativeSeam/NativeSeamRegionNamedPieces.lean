module

public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacementValue
public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction
public import SymPlGH.Problem.NativeSeam.NativeSeamCutInnerNames
/-!
# The complete marked replacement tensor at its named wires
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2700

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

open Set
open scoped BigOperators Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  {A : NativeSeamPlacement R Port Wire} {selected : Finset C}
  {clip : Option (A.ExteriorClip (selected : Set C))}
  (patch : RegionReplacement A (selected : Set C) NewPort E clip)

local notation "Seen" => (A.internalWires (selected : Set C))
local notation "Fresh" => (patch.placement.internalWires (range Sum.inr))
local notation "Bits" => (A.ExteriorWire (selected : Set C) ⊕ E)

/-- Each internal colour is assigned once at its actual inserted
connector. Exterior wire numbering does not enter this equivalence. -/
def insertedWireNames : E ≃ {w : (Bits) // w ∈ (Fresh)} := by
  let into : E → {w : (Bits) // w ∈ (Fresh)} := fun e => ⟨.inr e,by
    rw [patch.placement_internalWires]
    exact mem_range_self e⟩
  refine Equiv.ofBijective into ⟨?_,?_⟩
  · intro a b same
    exact Sum.inr.inj (congrArg Subtype.val same)
  · rintro ⟨w,inside⟩
    rw [patch.placement_internalWires] at inside
    obtain ⟨e,rfl⟩ := inside
    exact ⟨e,rfl⟩

/-- Inserted wires are named as new wires. -/
@[simp] theorem insertedWireNames_val (e : E) : (patch.insertedWireNames e).val = .inr e := rfl

/-- Read each local mark through the same directed socket used to
sew the drawing, with the original exterior assignment unchanged. -/
def namedRegionSocket (old : A.graph.SharedAssignment) (inner : E → Fin q) {c : Y} (p : NewPort c) : Fin q ⊕ Fin q :=
  match patch.ends ⟨c,p⟩ with
  | .inl b => A.graph.sharedColour old b.val.1.val
  | .inr (e,_) => if patch.shore e = false then .inl (inner e) else .inr (inner e)

variable [Fintype C] [Fintype Wire] [Fintype Y] [Fintype E]

/-- Hold the original exterior colours fixed and sum the new
connectors of the same physical edit in their own literal names. -/
theorem cutInsideTensor_atNamedPieces (outside : A.graph.CutExterior (Seen)) (old_pins : A.graph.CutInterior (Seen)) :
    patch.placement.graph.cutInsideTensor (Fresh) (insertedRegion selected Y) (patch.exteriorColours outside) =
      ∑ inner : E → Fin q, ∏ c : Y,
        (patch.pieces c).socketTensor
          (patch.namedRegionSocket ((A.graph.cutColourChart (Seen)).symm (outside,old_pins)) inner (c := c)) := by
  let names := patch.insertedWireNames
  let B := patch.placement
  let before := (A.graph.cutColourChart (Seen)).symm (outside,old_pins)
  rw [B.graph.cutInsideTensor_byNames (Fresh) names]
  apply Finset.sum_congr rfl
  intro inner _
  let pins := B.graph.cutInteriorByNames (Fresh) names inner
  let after := (B.graph.cutColourChart (Fresh)).symm (patch.exteriorColours outside,pins)
  change (∏ c ∈ insertedRegion selected Y, NativeSourceOneRoster.entranceLocalTensor B.graph after c) = _
  rw [insertedRegion,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro c _
  let colours (p : NewPort c) := B.graph.sharedColour after (B.seam (.inr c) p)
  have readPiece : NativeSourceOneRoster.entranceLocalTensor B.graph after (.inr c) =
      (B.pieces (.inr c)).socketTensor colours :=
    NativeSourceOneRoster.entranceLocalTensor_ofOrderedPieces B.seam B.shore B.pieces after (.inr c)
  have typed (p : NewPort c) : B.shore (B.seam (.inr c) p) =
      A.replacementSocketShore (selected : Set C) patch.shore (patch.ends ⟨c,p⟩) := by
    change B.shore ((A.regionReplacementEnds (selected : Set C) NewPort patch.ends ⟨.inr c,p⟩).1) = _
    cases read : patch.ends ⟨c,p⟩ with
    | inl b => rw [A.regionReplacementEnds_boundary _ NewPort patch.ends c p b read]; rfl
    | inr e => rw [A.regionReplacementEnds_inserted _ NewPort patch.ends c p e read]; rfl
  have atTile : B.pieces (.inr c) = (patch.pieces c).renameSocketType (Equiv.refl (NewPort c)) typed := rfl
  have portValue (p : NewPort c) : colours p = patch.namedRegionSocket before inner p := by
    unfold namedRegionSocket
    cases read : patch.ends ⟨c,p⟩ with
    | inl b =>
      have seam : B.seam (.inr c) p = .inl b.val.1 := congrArg Prod.fst
        (A.regionReplacementEnds_boundary _ NewPort patch.ends c p b read)
      have outsideRead := NativeSeamGraph.cutExteriorOfWireNames_sharedColour A.graph B.graph (Seen) (Fresh)
        patch.exteriorWireEquiv patch.exteriorWireEquiv_shore outside old_pins pins b.val.1
      exact (congrArg (B.graph.sharedColour after) seam).trans outsideRead.symm
    | inr e =>
      have seam : B.seam (.inr c) p = .inr e.1 := congrArg Prod.fst
        (A.regionReplacementEnds_inserted _ NewPort patch.ends c p e read)
      have insideRead := B.graph.cutInteriorByNames_sharedColour (Fresh) names (patch.exteriorColours outside) inner e.1
      exact (congrArg (B.graph.sharedColour after) seam).trans insideRead
  change NativeSourceOneRoster.entranceLocalTensor B.graph after (.inr c) = _
  exact readPiece.trans ((congrArg (fun tile => tile.socketTensor colours) atTile).trans
    (((patch.pieces c).renameSocketType_tensor (Equiv.refl (NewPort c)) typed colours).trans
      (congrArg (patch.pieces c).socketTensor (funext portValue))))

end SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement
