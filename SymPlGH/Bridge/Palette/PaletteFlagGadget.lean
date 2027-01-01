module

public import SymPlGH.Bridge.Challenge.ChallengePalettePlanarInsertion
public import SymPlGH.Diagram.CodeFlagColour
public import SymPlGH.Diagram.OrderedGadgetOperatorFamily
public import SymPlGH.Diagram.OrderedGadgetTraceAll
public import SymPlGH.Diagram.OrderedGadgetCorolla

/-!
# Palette gadgets with typed boundary endpoints

A fixed-palette gadget has an actual palette label at every vertex. Its
flag colouring includes boundary-to-boundary strands: paired endpoints
have opposite colours, vertex ports carry their vertex side, and each
exposed endpoint has its specified boundary colour. This certificate is
strong enough to include identity strands and to survive typed gluing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

/-- A particular witness that an ordered gadget is built from the
fixed bipartite palette, with colours assigned to all exposed endpoints.
The assignment includes free strands without treating them as vertices. -/
structure PaletteFlagGadget {F : Type} [Field F] {d n : ℕ}
    (palette : Palette F d) (gadget : OrderedGadget F d n) where
  labels : Fin gadget.shape.vertexCount → Bool × ℕ
  supported : PaletteSupported palette ⟨gadget.shape, labels⟩
  decoded : ∀ vertex,
    gadget.signature vertex =
      closedPaletteSignature palette (gadget.shape.arity vertex)
        (labels vertex)
  flagColour : Fin gadget.shape.flag_count → Bool
  boundaryColour : Fin gadget.shape.boundaryCount → Bool
  alternating : gadget.shape.AlternatingFlagColour flagColour
  vertexColour : gadget.shape.VertexFlagColour flagColour
    (fun vertex => (labels vertex).1)
  boundaryColour_eq : gadget.shape.BoundaryFlagColour flagColour boundaryColour

namespace PaletteFlagGadget

variable {F : Type} [Field F] {d n : ℕ}
variable {palette : Palette F d} {gadget : OrderedGadget F d n}

/-- The visible vertex labels give the same palette-supported code used by
the statement bridge. -/
def labelledCode (cert : PaletteFlagGadget palette gadget) :
    LabelledCode (fun _ => Bool × ℕ) :=
  ⟨gadget.shape, cert.labels⟩

/-- Read the boundary colours in the type-level ordered-port convention. -/
def typedColour (cert : PaletteFlagGadget palette gadget) :
    Fin n → Bool :=
  fun port => cert.boundaryColour (gadget.codePort port)

omit [Field F] in
/-- The code port of a boundary port has the same number. -/
theorem codePort_val (port : Fin n) :
    (gadget.codePort port).val = port.val := by
  have h := gadget.boundaryEquiv_val (gadget.codePort port)
  simpa [OrderedGadget.codePort] using h.symm

/-- Alternating flag colours imply opposite palette sides on every edge
whose two ends are vertex ports. -/
theorem bipartite_edges
    (cert : PaletteFlagGadget palette gadget) :
    BipartiteEdges cert.labelledCode := by
  intro first firstPort second secondPort hpair
  have hfirst := cert.vertexColour first firstPort
  have hsecond := cert.vertexColour second secondPort
  have hedge := cert.alternating (gadget.shape.portFlag first firstPort)
  change gadget.shape.pairing (gadget.shape.portFlag first firstPort) =
    gadget.shape.portFlag second secondPort at hpair
  rw [hpair, hsecond, hfirst] at hedge
  exact hedge.symm

/-- Its labelled numeric code is a planar, colour-consistent palette code. -/
theorem palette_plane_code
    (cert : PaletteFlagGadget palette gadget)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    PalettePlaneCode palette cert.labelledCode := by
  refine ⟨gadget.wellFormed, ?_, ⟨cert.supported, cert.bipartite_edges⟩⟩
  exact (SymPlGH.Source.MapCode.isPlanar_iff_hasTotalGenus_zero
    (SymPlGH.Source.canonicalMap gadget.shape gadget.wellFormed)).2
      hplanar

/-- Gluing two exposed endpoints of opposite colours preserves every
palette label and the alternating flag certificate, even when one or both
exposed legs belong to free strands. -/
def closePair
    (cert : PaletteFlagGadget palette gadget)
    (first second : Fin n) (hdistinct : first ≠ second)
    (hopposite : cert.boundaryColour (gadget.codePort first) ≠
      cert.boundaryColour (gadget.codePort second)) :
    PaletteFlagGadget palette
      (gadget.closePair first second hdistinct) := by
  let firstCode := gadget.codePort first
  let secondCode := gadget.codePort second
  let hcode := gadget.codePort_ne hdistinct
  let newFlag := gadget.shape.survivingFlagColour gadget.wellFormed
    firstCode secondCode hcode cert.flagColour
  let newBoundary : Fin (gadget.shape.boundaryCount - 2) → Bool :=
    fun boundary => cert.boundaryColour
      ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        firstCode secondCode hcode).symm boundary).val
  refine {
    labels := cert.labels
    supported := ?_
    decoded := ?_
    flagColour := newFlag
    boundaryColour := newBoundary
    alternating := ?_
    vertexColour := ?_
    boundaryColour_eq := ?_ }
  · change PaletteSupported palette
      (gluePairPalette cert.labelledCode gadget.wellFormed
        firstCode secondCode hcode)
    exact gluePairPalette_supported palette cert.labelledCode
      gadget.wellFormed firstCode secondCode hcode cert.supported
  · intro vertex
    change gadget.signature vertex =
      closedPaletteSignature palette (gadget.shape.arity vertex)
        (cert.labels vertex)
    exact cert.decoded vertex
  · exact ShapeCode.AlternatingFlagColour.gluePair
      gadget.shape gadget.wellFormed firstCode secondCode hcode
      cert.flagColour cert.alternating
      (by
        rw [cert.boundaryColour_eq firstCode,
          cert.boundaryColour_eq secondCode]
        exact hopposite)
  · exact ShapeCode.VertexFlagColour.gluePair
      gadget.shape gadget.wellFormed firstCode secondCode hcode
      cert.flagColour (fun vertex => (cert.labels vertex).1)
      cert.vertexColour
  · exact ShapeCode.BoundaryFlagColour.gluePair
      gadget.shape gadget.wellFormed firstCode secondCode hcode
      cert.flagColour cert.boundaryColour cert.boundaryColour_eq

/-- Reordering the external ports transports only the boundary-colour
table. In particular, cyclic rotation keeps all palette and edge data. -/
def relabel
    (cert : PaletteFlagGadget palette gadget)
    (permutation : Equiv.Perm (Fin n)) :
    PaletteFlagGadget palette (gadget.relabel permutation) := by
  refine {
    labels := cert.labels
    supported := ?_
    decoded := ?_
    flagColour := cert.flagColour
    boundaryColour := fun boundary =>
      cert.boundaryColour
        ((gadget.codePermutation permutation).symm boundary)
    alternating := cert.alternating
    vertexColour := cert.vertexColour
    boundaryColour_eq := ?_ }
  · intro vertex
    exact cert.supported vertex
  · intro vertex
    exact cert.decoded vertex
  · intro boundary
    exact cert.boundaryColour_eq
      ((gadget.codePermutation permutation).symm boundary)

/-- At a typed port, relabelling reads the old colour at the inverse
permutation of that port. -/
theorem boundaryColour_relabel_codePort
    (cert : PaletteFlagGadget palette gadget)
    (permutation : Equiv.Perm (Fin n)) (port : Fin n) :
    (cert.relabel permutation).boundaryColour
        ((gadget.relabel permutation).codePort port) =
      cert.boundaryColour (gadget.codePort (permutation.symm port)) := by
  simp [relabel, OrderedGadget.codePort,
    OrderedGadget.codePermutation, Function.comp_def]
  have h := gadget.boundaryEquiv.apply_symm_apply port
  exact congrArg
    (fun x => cert.boundaryColour
      (gadget.boundaryEquiv.symm (permutation.symm x))) h

/-- Relabelling acts on the typed colour word by the inverse permutation. -/
theorem typedColour_relabel
    (cert : PaletteFlagGadget palette gadget)
    (permutation : Equiv.Perm (Fin n)) :
    (cert.relabel permutation).typedColour =
      cert.typedColour ∘ permutation.symm := by
  funext port
  exact boundaryColour_relabel_codePort cert permutation port

/-- A type-level reassociation of the port count changes no numeric
certificate data. -/
def castPortCount {m : ℕ}
    (cert : PaletteFlagGadget palette gadget)
    (hcount : n = m) :
    PaletteFlagGadget palette (gadget.castPortCount hcount) := by
  cases hcount
  exact cert

/-- Palette decoding commutes with transport across a proven arity
equality. -/
theorem cast_closedPaletteSignature
    {source target : ℕ} (h : target = source)
    (label : Bool × ℕ) :
    SymPlGH.Tensor.castArity h
      (closedPaletteSignature palette source label) =
      closedPaletteSignature palette target label := by
  cases h
  rfl

/-- Side-by-side placement combines certificates, including free strands,
by concatenating their flag, vertex and boundary colour tables. -/
def juxtapose {m : ℕ}
    {second : OrderedGadget F d m}
    (firstCert : PaletteFlagGadget palette gadget)
    (secondCert : PaletteFlagGadget palette second) :
    PaletteFlagGadget palette (gadget.juxtapose second) := by
  let firstCode := firstCert.labelledCode
  let secondCode := secondCert.labelledCode
  refine {
    labels := Fin.addCases firstCert.labels secondCert.labels
    supported := ?_
    decoded := ?_
    flagColour := gadget.shape.disjointUnionFlagColour second.shape
      firstCert.flagColour secondCert.flagColour
    boundaryColour :=
      Fin.addCases firstCert.boundaryColour secondCert.boundaryColour
    alternating := ShapeCode.AlternatingFlagColour.disjointUnion
      gadget.shape second.shape firstCert.flagColour secondCert.flagColour
      firstCert.alternating secondCert.alternating
    vertexColour := ?_
    boundaryColour_eq := ?_ }
  · have h := PaletteSupported.disjointUnionDependent palette
      firstCode secondCode firstCert.supported secondCert.supported
    simpa [PaletteSupported, firstCode, secondCode, labelledCode,
      LabelledCode.disjointUnionDependent, OrderedGadget.juxtapose] using h
  · intro vertex
    refine Fin.addCases (fun old => ?_) (fun old => ?_) vertex
    · dsimp only [OrderedGadget.juxtapose,
        ShapeCode.disjointUnionSignature]
      simp only [Fin.addCases_left]
      change SymPlGH.Tensor.castArity
        (ShapeCode.disjointUnion_arity_castAdd gadget.shape second.shape old)
        (gadget.signature old) =
        closedPaletteSignature palette
          ((gadget.shape.disjointUnion second.shape).arity
            (Fin.castAdd second.shape.vertexCount old))
          (firstCert.labels old)
      rw [firstCert.decoded old]
      exact cast_closedPaletteSignature
        (ShapeCode.disjointUnion_arity_castAdd gadget.shape second.shape old)
        (firstCert.labels old)
    · dsimp only [OrderedGadget.juxtapose,
        ShapeCode.disjointUnionSignature]
      simp only [Fin.addCases_right]
      change SymPlGH.Tensor.castArity
        (ShapeCode.disjointUnion_arity_natAdd gadget.shape second.shape old)
        (second.signature old) =
        closedPaletteSignature palette
          ((gadget.shape.disjointUnion second.shape).arity
            (Fin.natAdd gadget.shape.vertexCount old))
          (secondCert.labels old)
      rw [secondCert.decoded old]
      exact cast_closedPaletteSignature
        (ShapeCode.disjointUnion_arity_natAdd gadget.shape second.shape old)
        (secondCert.labels old)
  · intro vertex
    refine Fin.addCases (fun old port => ?_)
      (fun old port => ?_) vertex
    · simpa [OrderedGadget.juxtapose,
        ShapeCode.disjointUnion_portFlag_castAdd,
        ShapeCode.disjointUnionFlagColour] using
          firstCert.vertexColour old
            (ShapeCode.leftPort gadget.shape second.shape old port)
    · simpa [OrderedGadget.juxtapose,
        ShapeCode.disjointUnion_portFlag_natAdd,
        ShapeCode.disjointUnionFlagColour] using
          secondCert.vertexColour old
            (ShapeCode.rightPort gadget.shape second.shape old port)
  · exact ShapeCode.BoundaryFlagColour.disjointUnion
      gadget.shape second.shape firstCert.flagColour secondCert.flagColour
      firstCert.boundaryColour secondCert.boundaryColour
      firstCert.boundaryColour_eq secondCert.boundaryColour_eq

/-- Juxtaposition concatenates the two ordered boundary-colour words. -/
theorem typedColour_juxtapose {m : ℕ}
    {second : OrderedGadget F d m}
    (firstCert : PaletteFlagGadget palette gadget)
    (secondCert : PaletteFlagGadget palette second) :
    (firstCert.juxtapose secondCert).typedColour =
      Fin.append firstCert.typedColour secondCert.typedColour := by
  funext port
  refine Fin.addCases (fun old => ?_) (fun old => ?_) port
  · have hport :
        (gadget.juxtapose second).codePort (Fin.castAdd m old) =
          Fin.castAdd second.shape.boundaryCount
            (gadget.codePort old) := by
      apply Fin.ext
      calc
        ((gadget.juxtapose second).codePort (Fin.castAdd m old)).val =
            (Fin.castAdd m old).val :=
          codePort_val (gadget := gadget.juxtapose second) _
        _ = old.val := rfl
        _ = (gadget.codePort old).val :=
          (codePort_val (gadget := gadget) old).symm
        _ = (Fin.castAdd second.shape.boundaryCount
            (gadget.codePort old)).val := rfl
    change (Fin.addCases firstCert.boundaryColour
      secondCert.boundaryColour :
        Fin (gadget.shape.boundaryCount + second.shape.boundaryCount) → Bool)
        ((gadget.juxtapose second).codePort (Fin.castAdd m old)) = _
    rw [hport]
    simp [typedColour]
  · have hport :
        (gadget.juxtapose second).codePort (Fin.natAdd n old) =
          Fin.natAdd gadget.shape.boundaryCount
            (second.codePort old) := by
      apply Fin.ext
      calc
        ((gadget.juxtapose second).codePort (Fin.natAdd n old)).val =
            (Fin.natAdd n old).val :=
          codePort_val (gadget := gadget.juxtapose second) _
        _ = n + old.val := rfl
        _ = gadget.shape.boundaryCount + (second.codePort old).val := by
          rw [gadget.boundaryCount_eq,
            codePort_val (gadget := second) old]
        _ = (Fin.natAdd gadget.shape.boundaryCount
            (second.codePort old)).val := rfl
    change (Fin.addCases firstCert.boundaryColour
      secondCert.boundaryColour :
        Fin (gadget.shape.boundaryCount + second.shape.boundaryCount) → Bool)
        ((gadget.juxtapose second).codePort (Fin.natAdd n old)) = _
    rw [hport]
    simp [typedColour]

/-- Any finite cyclic boundary rotation retains the palette certificate. -/
def rotateExternalN (steps : ℕ)
    (cert : PaletteFlagGadget palette gadget) :
    PaletteFlagGadget palette (gadget.rotateExternalN steps) := by
  induction steps generalizing gadget with
  | zero => exact cert
  | succ steps ih =>
      exact ih (cert.relabel (finRotate n))

/-- Side-by-side operator placement is a pair of cyclic rotations around
an ordinary disjoint union. -/
def horizontalJuxtapose {firstWidth secondWidth : ℕ}
    {first : OrderedGadget F d (firstWidth + firstWidth)}
    {second : OrderedGadget F d (secondWidth + secondWidth)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second) :
    PaletteFlagGadget palette (first.horizontalJuxtapose second) := by
  exact (((firstCert.rotateExternalN firstWidth).juxtapose secondCert)
    |>.rotateExternalN (firstWidth + secondWidth + secondWidth)).castPortCount
      (by omega)

/-- The empty diagram has no palette vertices and no coloured endpoints. -/
def empty (palette : Palette F d) :
    PaletteFlagGadget palette (OrderedGadget.empty F d) where
  labels := Fin.elim0
  supported := by intro vertex; exact vertex.elim0
  decoded := by intro vertex; exact vertex.elim0
  flagColour := Fin.elim0
  boundaryColour := Fin.elim0
  alternating := by intro flag; exact flag.elim0
  vertexColour := by intro vertex; exact vertex.elim0
  boundaryColour_eq := by intro boundary; exact boundary.elim0

/-- A free strand has opposite endpoint colours and no palette vertices. -/
def strand (palette : Palette F d) :
    PaletteFlagGadget palette (OrderedGadget.strand F d) := by
  classical
  exact {
    labels := Fin.elim0
    supported := by intro vertex; exact vertex.elim0
    decoded := by intro vertex; exact vertex.elim0
    flagColour := fun flag : Fin 2 => decide (flag = 1)
    boundaryColour := fun boundary : Fin 2 => decide (boundary = 1)
    alternating := by
      intro flag
      change Fin 2 at flag
      fin_cases flag <;>
        simp [OrderedGadget.strand, ShapeCode.strand]
    vertexColour := by intro vertex; exact vertex.elim0
    boundaryColour_eq := by intro boundary; rfl }

/-- A selected source signature is a one-vertex palette gadget. Its
boundary endpoints have the colour opposite to the vertex side. -/
def corolla (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    PaletteFlagGadget palette
      (LabelledCode.decodedOrderedGadgetDependent
        (paletteCorolla palette side index)
        (paletteCorolla_wellFormed palette side index)
        (closedPaletteSignature palette)) := by
  let arity := ((paletteSide palette side).get index).arity
  refine {
    labels := (paletteCorolla palette side index).signatureCode
    supported := paletteCorolla_supported palette side index
    decoded := by intro vertex; rfl
    flagColour := Fin.addCases (fun _ : Fin arity => side)
      (fun _ : Fin arity => !side)
    boundaryColour := fun _ => !side
    alternating := ?_
    vertexColour := ?_
    boundaryColour_eq := ?_ }
  · intro flag
    refine Fin.addCases (fun old => ?_) (fun old => ?_) flag
    · dsimp only [LabelledCode.decodedOrderedGadgetDependent,
        paletteCorolla, LabelledCode.corollaDependent]
      simp only [Fin.addCases_left,
        Fin.addCases_right]
      cases side <;> decide
    · dsimp only [LabelledCode.decodedOrderedGadgetDependent,
        paletteCorolla, LabelledCode.corollaDependent]
      simp only [Fin.addCases_left,
        Fin.addCases_right]
      cases side <;> decide
  · intro vertex port
    dsimp only [LabelledCode.decodedOrderedGadgetDependent,
      paletteCorolla, LabelledCode.corollaDependent]
    change Fin arity at port
    simp only [Fin.addCases_left]
  · intro boundary
    dsimp only [LabelledCode.decodedOrderedGadgetDependent,
      paletteCorolla, LabelledCode.corollaDependent]
    change Fin arity at boundary
    simp only [Fin.addCases_right]

/-- A row of identity strands carries a palette certificate at every
width. It contains no source vertices, and every strand's endpoints have
opposite colours. -/
def identity (palette : Palette F d) :
    (width : ℕ) →
      PaletteFlagGadget palette (OrderedGadget.identity F d width)
  | 0 => empty palette
  | width + 1 =>
      (identity palette width).horizontalJuxtapose (strand palette)

end PaletteFlagGadget

end SymPlGH.Bridge
