module

public import SymPlGH.Problem.NativeSeam.NativeSeamExteriorClip
public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes

/-!
# Sew a local placed replacement to the unchanged exterior
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  (A : NativeSeamPlacement R Port Wire) (selected : Set C)

/-- A replacement socket takes the shore of its actual old wire
or of the inserted connector to which it belongs. -/
def replacementSocketShore (shore : E → Bool) : A.CutSocket selected ⊕ (E × Bool) → Bool
  | .inl b => A.shore b.val.1.val
  | .inr e => shore e.1

abbrev pieceDrawing {B : Type} {side : B → Bool} (p : NativeOrderedRailPiece R B side) :=
  PlaneDrawing (toPlanarHomGraph (p.gadget.input.graph.val.toGraph (Classical.choose p.gadget.input.graph.property)))

/-- A measured local replacement reads the selected ends on the
old placed cut. Its drawing uses a room free of the retained pieces
and the interiors of their connector curves. -/
structure RegionReplacement (A : NativeSeamPlacement R Port Wire) (selected : Set C) (NewPort : Y → Type) (E : Type)
    (clip : Option (A.ExteriorClip selected) := none) where
  ends : (Σ c, NewPort c) ≃ A.CutSocket selected ⊕ (E × Bool)
  shore : E → Bool
  pieces : ∀ c, NativeOrderedRailPiece R (NewPort c) (fun p => A.replacementSocketShore selected shore (ends ⟨c,p⟩))
  room : Set Plane
  region : Y → Set Plane
  separatePieces : ∀ c d, c ≠ d → Disjoint (region c) (region d)
  draws : ∀ c, pieceDrawing (pieces c)
  fits : ∀ c, (draws c).support ⊆ region c
  inRoom : ∀ c, region c ⊆ room
  clearPieces : ∀ c ∉ selected, Disjoint room (A.placement.region c)
  clearWires : ∀ (w : A.ExteriorWire selected) t, Inside t → ExteriorClip.connector clip w t ∉ room
  connector : E → C(I,Plane)
  connectorInRoom : ∀ e, range (connector e) ⊆ room
  connectorAway : ∀ e t, Inside t → ∀ c, connector e t ∉ region c
  separate_connectors : ∀ e f t u, Inside t → Inside u → connector e t = connector f u → e = f ∧ t = u
  at_boundary : ∀ b : A.CutSocket selected,
    let p := ends.symm (.inl b)
    (draws p.1).point ((pieces p.1).ports p.2) = ExteriorClip.socketPoint clip b.val.1 b.val.2
  atEnds : ∀ e bit,
    let p := ends.symm (.inr (e,bit))
    connector e (if bit then 1 else 0) = (draws p.1).point ((pieces p.1).ports p.2)

namespace RegionReplacement

variable {A selected} {clip : Option (A.ExteriorClip selected)} (patch : RegionReplacement A selected NewPort E clip)

abbrev NativeSeamRegionReplacement.Sites := {c : C // c ∉ selected} ⊕ Y
open NativeSeamRegionReplacement
abbrev NativeSeamRegionReplacement.Wires := A.ExteriorWire selected ⊕ E
abbrev NativeSeamRegionReplacement.Ports := RegionReplacementPort selected Port NewPort
abbrev NativeSeamRegionReplacement.Ends := A.regionReplacementEnds selected NewPort patch.ends

def joinedShore : (Wires (E := E) (A := A) (selected := selected)) → Bool :=
  Sum.elim (fun w => A.shore w.val) patch.shore

theorem shore_on_new_port (c : Y) (p : NewPort c) :
    patch.joinedShore ((Ends patch) ⟨.inr c,p⟩).1 = A.replacementSocketShore selected patch.shore (patch.ends ⟨c,p⟩) := by
  rcases read : patch.ends ⟨c,p⟩ with b | e
  · rw [A.regionReplacementEnds_boundary selected NewPort patch.ends c p b read]
    rfl
  · rw [A.regionReplacementEnds_inserted selected NewPort patch.ends c p e read]
    rfl

def joinedPieces : ∀ c : (Sites (C := C) (Y := Y) (selected := selected)),
    NativeOrderedRailPiece R ((Ports (NewPort := NewPort) (Port := Port) (selected := selected)) c)
      (fun p => patch.joinedShore ((Ends patch) ⟨c,p⟩).1)
  | .inl c => A.pieces c.val
  | .inr c => (patch.pieces c).renameSocketType (Equiv.refl _) (patch.shore_on_new_port c)

abbrev graph := NativeSeamGraph.ofOrderedPieces (fun c p => ((Ends patch) ⟨c,p⟩).1)
  patch.joinedShore patch.joinedPieces

def joinedRegion : (Sites (C := C) (Y := Y) (selected := selected)) → Set Plane :=
  Sum.elim (fun c => A.placement.region c.val) patch.region

def joinedDrawing : ∀ c, PlaneDrawing ((graph patch).localGraph c)
  | .inl c => A.placement.piece c.val
  | .inr c => patch.draws c

def joinedConnector : (Wires (E := E) (A := A) (selected := selected)) → C(I,Plane) :=
  Sum.elim (ExteriorClip.connector clip) patch.connector

theorem joined_regions_apart : ∀ c d, c ≠ d → Disjoint (patch.joinedRegion c) (patch.joinedRegion d) := by
  rintro (c | c) (d | d) different
  · exact A.placement.separated c.val d.val (fun h => different (congrArg Sum.inl (Subtype.ext h)))
  · exact ((patch.clearPieces c.val c.property).mono_left (patch.inRoom d)).symm
  · exact (patch.clearPieces d.val d.property).mono_left (patch.inRoom c)
  · exact patch.separatePieces c d (fun h => different (congrArg Sum.inr h))

theorem joined_connectors_apart : ∀ w z t u, Inside t → Inside u →
    patch.joinedConnector w t = patch.joinedConnector z u → w = z ∧ t = u := by
  rintro (w | w) (z | z) t u live live' read
  · obtain ⟨equals,clock⟩ := ExteriorClip.separate_connectors clip w z t u live live' read
    exact ⟨congrArg Sum.inl equals,clock⟩
  · exact (patch.clearWires w t live (read ▸ patch.connectorInRoom z (mem_range_self u))).elim
  · exact (patch.clearWires z u live' (read ▸ patch.connectorInRoom w (mem_range_self t))).elim
  · obtain ⟨equals,clock⟩ := patch.separate_connectors w z t u live live' read
    exact ⟨congrArg Sum.inr equals,clock⟩

theorem joined_connector_away : ∀ w t, Inside t → ∀ c, patch.joinedConnector w t ∉ patch.joinedRegion c := by
  rintro (w | w) t live (c | c) on
  · exact ExteriorClip.avoid_pieces clip w t live c.val on
  · exact patch.clearWires w t live (patch.inRoom c on)
  · exact (disjoint_left.mp (patch.clearPieces c.val c.property)) (patch.connectorInRoom w (mem_range_self t)) on
  · exact patch.connectorAway w t live c on

theorem joined_connector_ends : ∀ w b,
    let p := (Ends patch).symm (w,b)
    patch.joinedConnector w (if b then 1 else 0) = (patch.joinedDrawing p.1).point ((graph patch).ports p.1 p.2) := by
  rintro (w | e) b
  · let old := A.ends.symm (w.val,b)
    by_cases move : old.1 ∈ selected
    · let cut : A.CutSocket selected := ⟨(w,b),move⟩
      let atNew := patch.ends.symm (.inl cut)
      have endpoint : (Ends patch).symm (.inl w,b) = ⟨.inr atNew.1,atNew.2⟩ :=
        A.regionReplacementEnd_boundary selected NewPort patch.ends cut
      dsimp only
      rw [endpoint]
      change ExteriorClip.connector clip w (if b then 1 else 0) =
        (patch.draws atNew.1).point ((patch.pieces atNew.1).ports atNew.2)
      exact (ExteriorClip.connector_end clip w b).trans (patch.at_boundary cut).symm
    · let c : {c : C // c ∉ selected} := ⟨old.1,move⟩
      have endpoint : (Ends patch).symm (.inl w,b) = ⟨.inl c,old.2⟩ :=
        A.regionReplacementEnd_retained selected NewPort patch.ends w b move
      dsimp only
      rw [endpoint]
      exact (ExteriorClip.connector_end clip w b).trans
        ((ExteriorClip.endpoint_retained clip w b move).trans (A.drawing_point_end w.val b))
  · let atNew := patch.ends.symm (.inr (e,b))
    have endpoint : (Ends patch).symm (.inr e,b) = ⟨.inr atNew.1,atNew.2⟩ :=
      A.regionReplacementEnd_inserted selected NewPort patch.ends e b
    dsimp only
    rw [endpoint]
    exact patch.atEnds e b

/-- Construct the whole successor drawing from the local patch
and the same retained pieces and wires of the entering diagram. -/
def placement : NativeSeamPlacement R (Ports (Port := Port) (NewPort := NewPort) (selected := selected))
    (Wires (E := E) (A := A) (selected := selected)) where
  ends := Ends patch
  shore := patch.joinedShore
  pieces := patch.joinedPieces
  placement := {
    region := patch.joinedRegion
    separated := patch.joined_regions_apart
    piece := patch.joinedDrawing
    points := fun c => match c with
      | .inl old => A.placement.points old.val
      | .inr new => fun v => patch.fits new (Or.inl (mem_range_self v))
    interiors := fun c => match c with
      | .inl old => A.placement.interiors old.val
      | .inr new => fun e t _ => patch.fits new (Or.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩))
    connector := patch.joinedConnector
    endsAt := patch.joined_connector_ends
    separate_connectors := patch.joined_connectors_apart
    avoid_pieces := patch.joined_connector_away }

/-- Region replacement keeps the retained wire ends. -/
theorem placement_retainedEnd (w : A.ExteriorWire selected) (b : Bool)
    (outside : (A.ends.symm (w.val,b)).1 ∉ selected) :
    let p := A.ends.symm (w.val,b)
    patch.placement.ends.symm (.inl w,b) = ⟨.inl ⟨p.1,outside⟩,p.2⟩ :=
  A.regionReplacementEnd_retained selected NewPort patch.ends w b outside

/-- An end of an inserted edge belongs to the inserted socket assigned to it in the placement. -/
theorem placement_insertedEnd (e : E) (b : Bool) :
    let p := patch.ends.symm (.inr (e,b))
    patch.placement.ends.symm (.inr e,b) = ⟨.inr p.1,p.2⟩ :=
  A.regionReplacementEnd_inserted selected NewPort patch.ends e b

/-- An end at a cut socket belongs to the inserted socket assigned to that cut socket in the
    placement. -/
theorem placement_boundaryEnd (b : A.CutSocket selected) :
    let p := patch.ends.symm (.inl b)
    patch.placement.ends.symm (.inl b.val.1,b.val.2) = ⟨.inr p.1,p.2⟩ :=
  A.regionReplacementEnd_boundary selected NewPort patch.ends b

/-- The seam of a retained coupon's port is the exterior socket of that port. -/
theorem placement_retainedSeam (c : {c : C // c ∉ selected}) (p : Port c.val) :
    patch.placement.seam (.inl c) p = .inl (A.exteriorSocket selected c p) := rfl

abbrev Inserted := range (Sum.inr : Y → (Sites (C := C) (Y := Y) (selected := selected)))

/-- The inserted pieces sum only the new internal wires. Every
retained wire keeps an outside socket. -/
theorem placement_internalWires :
    patch.placement.internalWires (Inserted (C := C) (Y := Y) (selected := selected)) = range Sum.inr := by
  ext w
  cases w with
  | inl w =>
    constructor
    · intro inside
      have impossible (b : Bool) (outside : (A.ends.symm (w.val,b)).1 ∉ selected) : False := by
        have h := inside b
        rw [patch.placement_retainedEnd w b outside] at h
        obtain ⟨z,cross⟩ := h
        cases cross
      rcases (A.mem_exteriorWires selected w.val).mp w.property with h | h
      · exact (impossible false h).elim
      · exact (impossible true h).elim
    · rintro ⟨u,h⟩
      cases h
  | inr w =>
    constructor
    · intro _
      exact mem_range_self w
    · intro _ b
      change (patch.placement.ends.symm (.inr w,b)).1 ∈ Inserted
      rw [patch.placement_insertedEnd]
      exact mem_range_self _

/-- The new complement uses exactly the original exterior wires. -/
def exteriorWireEquiv : A.ExteriorWire selected ≃ patch.placement.ExteriorWire
    (Inserted (C := C) (Y := Y) (selected := selected)) := by
  let embed : A.ExteriorWire selected → patch.placement.ExteriorWire Inserted := fun w => ⟨.inl w,by
    rw [patch.placement_internalWires]
    rintro ⟨e,h⟩
    cases h⟩
  refine Equiv.ofBijective embed ⟨?_,?_⟩
  · intro a b eq
    exact Sum.inl.inj (congrArg Subtype.val eq)
  · rintro ⟨w,exterior⟩
    rcases w with w | e
    · exact ⟨w,rfl⟩
    · exact (exterior (patch.placement_internalWires.symm ▸ mem_range_self e)).elim

/-- The exterior wire equivalence keeps shores. -/
theorem exteriorWireEquiv_shore (w : A.ExteriorWire selected) :
    patch.placement.shore (patch.exteriorWireEquiv w).val = A.shore w.val := rfl

end RegionReplacement
end SymPlGH.TwoSorted.NativeSeamPlacement
