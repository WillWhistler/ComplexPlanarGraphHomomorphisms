module

public import SymPlGH.Bridge.Challenge.ChallengePaletteCorolla
public import SymPlGH.Statement.CoefficientChange
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawFormula
public import SymPlGH.Diagram.CodeLabelledBoundaryReverseDependentMachine

/-!
# Two-colour edges in encoded palette gadgets

The local palette-support predicate checks each vertex's side, label, and
arity. The additional edge condition below says that every *internal*
edge joins opposite sides. It is expressed directly on the numeric
pairing and ordered port tables; a boundary-to-boundary wire imposes no
condition until a gadget is substituted into a host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.LabelledCode

/-- Every edge between two vertex ports connects opposite vertex classes.
The statement is meaningful even before the shape's `WellFormed` proof is
attached; that separate proof certifies completeness of the port tables. -/
def BipartiteEdges
    (code : LabelledCode (fun _ => Bool × ℕ)) : Prop :=
  ∀ (first : Fin code.shape.vertexCount)
    (firstPort : Fin (code.shape.arity first))
    (second : Fin code.shape.vertexCount)
    (secondPort : Fin (code.shape.arity second)),
    code.shape.pairing (code.shape.portFlag first firstPort) =
      code.shape.portFlag second secondPort →
      (code.signatureCode first).1 ≠
        (code.signatureCode second).1

/-- Whether `BipartiteEdges code` holds is decidable. -/
instance instDecidableBipartiteEdges
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    Decidable (BipartiteEdges code) := by
  unfold BipartiteEdges
  infer_instance

/-- Every exposed boundary wire reaches a vertex on the requested side.
In particular this excludes a boundary-to-boundary strand at the
interface. For insertion at a host vertex of side `side`, the gadget's
interface must satisfy this condition with that same side. -/
def BoundaryMeetsSide
    (code : LabelledCode (fun _ => Bool × ℕ))
    (side : Bool) : Prop :=
  ∀ boundary : Fin code.shape.boundaryCount,
    ∃ (vertex : Fin code.shape.vertexCount)
      (port : Fin (code.shape.arity vertex)),
      code.shape.pairing (code.shape.boundaryFlag boundary) =
        code.shape.portFlag vertex port ∧
        (code.signatureCode vertex).1 = side

/-- Whether `BoundaryMeetsSide code side` holds is decidable. -/
instance instDecidableBoundaryMeetsSide
    (code : LabelledCode (fun _ => Bool × ℕ)) (side : Bool) :
    Decidable (BoundaryMeetsSide code side) := by
  unfold BoundaryMeetsSide
  infer_instance

/-- Reversing the external boundary keeps all vertex ports, pairings,
and side tags. -/
theorem BipartiteEdges.reverseBoundaryDependent
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcolour : BipartiteEdges code) :
    BipartiteEdges (LabelledCode.reverseBoundaryDependent code) := by
  exact hcolour

/-- A boundary reversal permutes exposed ports without changing the side
of the vertex reached by any of them. -/
theorem BoundaryMeetsSide.reverseBoundaryDependent
    (code : LabelledCode (fun _ => Bool × ℕ)) (side : Bool)
    (hboundary : BoundaryMeetsSide code side) :
    BoundaryMeetsSide
      (LabelledCode.reverseBoundaryDependent code) side := by
  intro boundary
  rcases hboundary (Fin.rev boundary) with
    ⟨vertex, port, hpair, hside⟩
  refine ⟨vertex, port, ?_, hside⟩
  change code.shape.pairing
    (code.shape.boundaryFlag (Fin.rev boundary)) =
      code.shape.portFlag vertex port
  exact hpair

/-- Juxtaposing two colour-valid open gadgets creates no edge between
their flag segments. -/
theorem BipartiteEdges.disjointUnionDependent
    (first second : LabelledCode (fun _ => Bool × ℕ))
    (hfirst : BipartiteEdges first)
    (hsecond : BipartiteEdges second) :
    BipartiteEdges
      (LabelledCode.disjointUnionDependent first second) := by
  intro first_vertex firstPort second_vertex secondPort hpair
  change Fin (first.shape.vertexCount + second.shape.vertexCount) at first_vertex
  change Fin (first.shape.vertexCount + second.shape.vertexCount) at second_vertex
  let join :
      Fin first.shape.vertexCount ⊕ Fin second.shape.vertexCount ≃
        Fin (first.shape.vertexCount + second.shape.vertexCount) :=
    finSumFinEquiv
  have hreconstructFirst :
      join (join.symm first_vertex) = first_vertex :=
    join.apply_symm_apply first_vertex
  have hreconstructSecond :
      join (join.symm second_vertex) = second_vertex :=
    join.apply_symm_apply second_vertex
  cases hfirstCase : join.symm first_vertex with
  | inl left =>
      have hv : first_vertex =
          Fin.castAdd second.shape.vertexCount left := by
        calc
          first_vertex = join (join.symm first_vertex) := hreconstructFirst.symm
          _ = join (Sum.inl left) := by rw [hfirstCase]
          _ = _ := rfl
      subst first_vertex
      cases hsecondCase : join.symm second_vertex with
      | inl other =>
          have hw : second_vertex =
              Fin.castAdd second.shape.vertexCount other := by
            calc
              second_vertex = join (join.symm second_vertex) :=
                hreconstructSecond.symm
              _ = join (Sum.inl other) := by rw [hsecondCase]
              _ = _ := rfl
          subst second_vertex
          change Fin ((first.shape.disjointUnion second.shape).arity
            (Fin.castAdd second.shape.vertexCount left)) at firstPort
          change Fin ((first.shape.disjointUnion second.shape).arity
            (Fin.castAdd second.shape.vertexCount other)) at secondPort
          have hp :
              first.shape.pairing
                (first.shape.portFlag left
                  (Fin.cast
                    (ShapeCode.disjointUnion_arity_castAdd
                      first.shape second.shape left) firstPort)) =
                first.shape.portFlag other
                  (Fin.cast
                    (ShapeCode.disjointUnion_arity_castAdd
                      first.shape second.shape other) secondPort) := by
            change (first.shape.disjointUnion second.shape).pairing
                ((first.shape.disjointUnion second.shape).portFlag
                  (Fin.castAdd second.shape.vertexCount left) firstPort) =
              (first.shape.disjointUnion second.shape).portFlag
                (Fin.castAdd second.shape.vertexCount other) secondPort at hpair
            rw [ShapeCode.disjointUnion_portFlag_castAdd,
              ShapeCode.disjointUnion_pairing_castAdd,
              ShapeCode.disjointUnion_portFlag_castAdd] at hpair
            exact Fin.castAdd_injective _ _ hpair
          have hc := hfirst left _ other _ hp
          simpa [LabelledCode.disjointUnionDependent] using hc
      | inr other =>
          have hw : second_vertex =
              Fin.natAdd first.shape.vertexCount other := by
            calc
              second_vertex = join (join.symm second_vertex) :=
                hreconstructSecond.symm
              _ = join (Sum.inr other) := by rw [hsecondCase]
              _ = _ := rfl
          subst second_vertex
          have hval := congrArg Fin.val hpair
          simp [LabelledCode.disjointUnionDependent,
            ShapeCode.disjointUnion_pairing_castAdd] at hval
          omega
  | inr right =>
      have hv : first_vertex =
          Fin.natAdd first.shape.vertexCount right := by
        calc
          first_vertex = join (join.symm first_vertex) := hreconstructFirst.symm
          _ = join (Sum.inr right) := by rw [hfirstCase]
          _ = _ := rfl
      subst first_vertex
      cases hsecondCase : join.symm second_vertex with
      | inl other =>
          have hw : second_vertex =
              Fin.castAdd second.shape.vertexCount other := by
            calc
              second_vertex = join (join.symm second_vertex) :=
                hreconstructSecond.symm
              _ = join (Sum.inl other) := by rw [hsecondCase]
              _ = _ := rfl
          subst second_vertex
          have hval := congrArg Fin.val hpair
          simp [LabelledCode.disjointUnionDependent,
            ShapeCode.disjointUnion_pairing_natAdd] at hval
          omega
      | inr other =>
          have hw : second_vertex =
              Fin.natAdd first.shape.vertexCount other := by
            calc
              second_vertex = join (join.symm second_vertex) :=
                hreconstructSecond.symm
              _ = join (Sum.inr other) := by rw [hsecondCase]
              _ = _ := rfl
          subst second_vertex
          change Fin ((first.shape.disjointUnion second.shape).arity
            (Fin.natAdd first.shape.vertexCount right)) at firstPort
          change Fin ((first.shape.disjointUnion second.shape).arity
            (Fin.natAdd first.shape.vertexCount other)) at secondPort
          have hp :
              second.shape.pairing
                (second.shape.portFlag right
                  (Fin.cast
                    (ShapeCode.disjointUnion_arity_natAdd
                      first.shape second.shape right) firstPort)) =
                second.shape.portFlag other
                  (Fin.cast
                    (ShapeCode.disjointUnion_arity_natAdd
                      first.shape second.shape other) secondPort) := by
            change (first.shape.disjointUnion second.shape).pairing
                ((first.shape.disjointUnion second.shape).portFlag
                  (Fin.natAdd first.shape.vertexCount right) firstPort) =
              (first.shape.disjointUnion second.shape).portFlag
                (Fin.natAdd first.shape.vertexCount other) secondPort at hpair
            rw [ShapeCode.disjointUnion_portFlag_natAdd,
              ShapeCode.disjointUnion_pairing_natAdd,
              ShapeCode.disjointUnion_portFlag_natAdd] at hpair
            exact Fin.natAdd_injective _ _ hpair
          have hc := hsecond right _ other _ hp
          simpa [LabelledCode.disjointUnionDependent] using hc

/-- Deleting a vertex cannot create an internal edge between the
surviving vertices. Its incident edges become boundary legs. -/
theorem BipartiteEdges.exciseDependent
    (input : ValidVertexExcisionInputDependent (fun _ => Bool × ℕ))
    (hcolour : BipartiteEdges input.code) :
    BipartiteEdges (LabelledCode.exciseDependent input) := by
  intro first firstPort second secondPort hpair
  let oldFirst :=
    ((input.code.shape.survivingVertexEquiv input.removed).symm first).val
  let oldSecond :=
    ((input.code.shape.survivingVertexEquiv input.removed).symm second).val
  let sourceFirstPort := Fin.cast
    (input.code.shape.exciseVertex_arity
      input.wellFormed input.removed first) firstPort
  let sourceSecondPort := Fin.cast
    (input.code.shape.exciseVertex_arity
      input.wellFormed input.removed second) secondPort
  have hcastFirst :
      Fin.cast
        (input.code.shape.exciseVertex_arity
          input.wellFormed input.removed first).symm
        sourceFirstPort = firstPort := by
    apply Fin.ext
    rfl
  have hcastSecond :
      Fin.cast
        (input.code.shape.exciseVertex_arity
          input.wellFormed input.removed second).symm
        sourceSecondPort = secondPort := by
    apply Fin.ext
    rfl
  have hfirstFlag :
      (LabelledCode.exciseDependent input).shape.portFlag
        first firstPort =
      input.code.shape.portFlag oldFirst sourceFirstPort := by
    have h := input.code.shape.exciseVertex_portFlag
      input.wellFormed input.removed first sourceFirstPort
    rw [hcastFirst] at h
    change (input.code.shape.exciseVertex
      input.wellFormed input.removed).portFlag first firstPort =
        input.code.shape.portFlag oldFirst sourceFirstPort
    exact h
  have hsecondFlag :
      (LabelledCode.exciseDependent input).shape.portFlag
        second secondPort =
      input.code.shape.portFlag oldSecond sourceSecondPort := by
    have h := input.code.shape.exciseVertex_portFlag
      input.wellFormed input.removed second sourceSecondPort
    rw [hcastSecond] at h
    change (input.code.shape.exciseVertex
      input.wellFormed input.removed).portFlag second secondPort =
        input.code.shape.portFlag oldSecond sourceSecondPort
    exact h
  have hsourcePair :
      input.code.shape.pairing
        (input.code.shape.portFlag oldFirst sourceFirstPort) =
      input.code.shape.portFlag oldSecond sourceSecondPort := by
    change input.code.shape.pairing
        ((LabelledCode.exciseDependent input).shape.portFlag
          first firstPort) =
      (LabelledCode.exciseDependent input).shape.portFlag
        second secondPort at hpair
    rw [hfirstFlag, hsecondFlag] at hpair
    exact hpair
  have hsource := hcolour oldFirst sourceFirstPort
    oldSecond sourceSecondPort hsourcePair
  simpa [LabelledCode.exciseDependent, oldFirst, oldSecond] using hsource

/-- The side tag at a vertex reached by a closed input dart agrees with
the dart's bipartition tag. -/
private theorem closedVertexLabel_side_of_attach
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (edge : Fin code.edgeCount) (side : Bool)
    (vertex : Fin (code.left.length + code.right.length))
    (hattach : (closedShape code hleft hright).attach
      (dartEquiv code (edge, side)) = Sum.inl vertex) :
    (closedVertexLabel code vertex).1 = side := by
  cases side with
  | false =>
      rw [closedShape_attach_left_edge] at hattach
      have hvertex := Sum.inl.inj hattach
      subst vertex
      simp
  | true =>
      rw [closedShape_attach_right_edge] at hattach
      have hvertex := Sum.inl.inj hattach
      subst vertex
      simp

/-- Every validated closed problem code has alternating vertex colours
along every edge, including parallel edges. Nullary vertices impose no
edge condition. -/
theorem closedLabelledCode_bipartiteEdges
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    BipartiteEdges (closedLabelledCode code hleft hright) := by
  intro first firstPort second secondPort hpair
  let shape := closedShape code hleft hright
  change Fin shape.vertexCount at first
  change Fin shape.vertexCount at second
  change Fin (shape.arity first) at firstPort
  change Fin (shape.arity second) at secondPort
  change shape.pairing (shape.portFlag first firstPort) =
    shape.portFlag second secondPort at hpair
  have hwell := closedShape_wellFormed code hleft hright
  let flag := shape.portFlag first firstPort
  let dart := (dartEquiv code).symm flag
  have hdart : dartEquiv code dart = flag :=
    (dartEquiv code).apply_symm_apply flag
  have hfirstAttach : shape.attach (dartEquiv code dart) =
      Sum.inl first := by
    rw [hdart]
    exact hwell.attach_portFlag first firstPort
  have hfirstSide := closedVertexLabel_side_of_attach
    code hleft hright dart.1 dart.2 first hfirstAttach
  have hflip : shape.pairing (dartEquiv code dart) =
      dartEquiv code (flipDart dart) :=
    closedShape_pairing_dart code hleft hright dart
  have hsecondAttach :
      shape.attach (dartEquiv code (flipDart dart)) =
        Sum.inl second := by
    rw [← hflip, hdart]
    rw [hpair]
    exact hwell.attach_portFlag second secondPort
  have hsecondSide := closedVertexLabel_side_of_attach
    code hleft hright dart.1 (!dart.2) second hsecondAttach
  change (closedVertexLabel code first).1 ≠
    (closedVertexLabel code second).1
  rw [hfirstSide, hsecondSide]
  cases dart.2 <;> decide

/-- The bipartite edge invariant holds for every certified planar input. -/
theorem closedLabelledPlaneInput_bipartiteEdges
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    BipartiteEdges (closedLabelledPlaneInput P input) :=
  closedLabelledCode_bipartiteEdges input.val
    input.property.1.2.2.1 input.property.1.2.2.2

/-- Local source consistency of an encoded open gadget: every vertex is
in the fixed palette at its declared arity, and every internal edge joins
opposite sides. Shape well-formedness, planarity, and boundary behaviour
remain independent obligations. -/
def PaletteColorConsistent {K : Type} {d : ℕ}
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) : Prop :=
  PaletteSupported palette code ∧ BipartiteEdges code

/-- The closed labelled code of a plane input is colour consistent. -/
theorem closedLabelledPlaneInput_colorConsistent
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    PaletteColorConsistent P.palette
      (closedLabelledPlaneInput P input) :=
  ⟨closedLabelledPlaneInput_supported P input,
    closedLabelledPlaneInput_bipartiteEdges P input⟩

/-- Reversing the boundary keeps a code colour consistent with the palette. -/
theorem PaletteColorConsistent.reverseBoundaryDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (h : PaletteColorConsistent palette code) :
    PaletteColorConsistent palette
      (LabelledCode.reverseBoundaryDependent code) :=
  ⟨PaletteSupported.reverseBoundaryDependent palette code h.1,
    BipartiteEdges.reverseBoundaryDependent code h.2⟩

/-- The disjoint union of two colour-consistent codes is colour consistent. -/
theorem PaletteColorConsistent.disjointUnionDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (first second : LabelledCode (fun _ => Bool × ℕ))
    (hfirst : PaletteColorConsistent palette first)
    (hsecond : PaletteColorConsistent palette second) :
    PaletteColorConsistent palette
      (LabelledCode.disjointUnionDependent first second) :=
  ⟨PaletteSupported.disjointUnionDependent palette first second
      hfirst.1 hsecond.1,
    BipartiteEdges.disjointUnionDependent first second
      hfirst.2 hsecond.2⟩

/-- Excising a vertex from a colour-consistent code keeps it colour consistent. -/
theorem PaletteColorConsistent.exciseDependent
    {K : Type} {d : ℕ} (palette : Palette K d)
    (input : ValidVertexExcisionInputDependent (fun _ => Bool × ℕ))
    (h : PaletteColorConsistent palette input.code) :
    PaletteColorConsistent palette
      (LabelledCode.exciseDependent input) :=
  ⟨PaletteSupported.exciseDependent palette input h.1,
    BipartiteEdges.exciseDependent input h.2⟩

end SymPlGH.Bridge
