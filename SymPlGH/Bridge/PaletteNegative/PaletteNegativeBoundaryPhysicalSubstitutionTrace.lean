module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPlanarCSPRawGeometry
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily
public import SymPlGH.Diagram.CodeOrientedSubstitutionPhysicalEdges
public import SymPlGH.Diagram.CodeLabelledInsertionConstantRows
public import SymPlGH.Bridge.ActualInsertionLabelBlocks

/-!
# One-step physical vertex provenance for foreign-label elimination

The repeated `eliminateForeignLabels` result retains the final code and
scalar, but no occurrence-index ledger. The replacement step used by
that recursion is exactly reversed-boundary shape substitution. This
module exposes the source-level survivor/gadget vertex equivalence so
a later trace induction can map every inserted vertex to a specific
source occurrence without guessing final indices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- The per-step ledger needed by a repeated substitution printer.
It records a complete vertex partition and the two ordered-port
transports; later rows and physical edge IDs can be indexed through
these maps. -/
structure OrientedReplacementVertexLedger
    (host : ShapeCode) (removed : Fin host.vertexCount)
    (gadget output : ShapeCode) where
  vertices :
    (Fin (host.vertexCount - 1) ⊕ Fin gadget.vertexCount) ≃
      Fin output.vertexCount
  survivorArity : ∀ vertex : Fin (host.vertexCount - 1),
    output.arity (vertices (Sum.inl vertex)) =
      host.arity ((host.survivingVertexEquiv removed).symm vertex).val
  gadgetArity : ∀ vertex : Fin gadget.vertexCount,
    output.arity (vertices (Sum.inr vertex)) = gadget.arity vertex

namespace OrientedReplacementVertexLedger

variable {host : ShapeCode} {removed : Fin host.vertexCount}
  {gadget output : ShapeCode}
  (ledger : OrientedReplacementVertexLedger host removed gadget output)

/-- The output vertex of a surviving host vertex. -/
def survivor (vertex : Fin (host.vertexCount - 1)) :
    Fin output.vertexCount := ledger.vertices (Sum.inl vertex)

/-- The output vertex of an inserted gadget vertex. -/
def inserted (vertex : Fin gadget.vertexCount) :
    Fin output.vertexCount := ledger.vertices (Sum.inr vertex)

/-- Every output vertex comes from a host vertex or a gadget vertex. -/
theorem every_output_vertex
    (vertex : Fin output.vertexCount) :
    ∃ origin : Fin (host.vertexCount - 1) ⊕
        Fin gadget.vertexCount,
      ledger.vertices origin = vertex :=
  ⟨ledger.vertices.symm vertex, ledger.vertices.apply_symm_apply vertex⟩

end OrientedReplacementVertexLedger

/-- A per-step physical provenance packet for a labelled insertion.
It packages the complete vertex partition, unchanged ordered ports,
and literal left/right label transport. A repeated printer can compose
these packets while retaining the chosen source occurrence. -/
structure OrientedReplacementLabelLedger
    (host : LabelledCode (fun _ => Bool × ℕ))
    (removed : Fin host.shape.vertexCount)
    (gadget output : LabelledCode (fun _ => Bool × ℕ)) where
  vertices : OrientedReplacementVertexLedger
    host.shape removed gadget.shape output.shape
  survivorLabel : ∀ vertex : Fin (host.shape.vertexCount - 1),
    output.signatureCode (vertices.survivor vertex) =
      host.signatureCode
        ((host.shape.survivingVertexEquiv removed).symm vertex).val
  gadgetLabel : ∀ vertex : Fin gadget.shape.vertexCount,
    output.signatureCode (vertices.inserted vertex) =
      gadget.signatureCode vertex

namespace OrientedReplacementLabelLedger

variable {host : LabelledCode (fun _ => Bool × ℕ)}
  {removed : Fin host.shape.vertexCount}
  {gadget output : LabelledCode (fun _ => Bool × ℕ)}
  (ledger : OrientedReplacementLabelLedger
    host removed gadget output)

end OrientedReplacementLabelLedger

variable {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))

namespace ClosedPalettePlaneCode

variable (family : FixedPaletteSubstitution P newLeft newRight)
  (host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight))
  (removed : Fin host.code.shape.vertexCount)
  (hforeign : IsForeignLabel P.palette
    (host.code.signatureCode removed))

/-- The replacement's physical vertex labels delete exactly the
selected host label and append every gadget label in gadget order. -/
theorem replaceForeign_paletteLabels :
    paletteLabels
        (host.replaceForeign P newLeft newRight family
          removed hforeign).code =
      (paletteLabels host.code).eraseIdx removed.val ++
        paletteLabels
          (host.replacement P newLeft newRight family
            removed hforeign).gadget := by
  have hflat := congrArg Prod.snd
    (LabelledCode.flat_insertOrientedDependent_constant
      (host.replacementInput P newLeft newRight family
        removed hforeign))
  simpa [ClosedPalettePlaneCode.replaceForeign,
    ClosedPalettePlaneCode.replacementInput,
    paletteLabels, LabelledCode.flat] using hflat

/-- The actual source-paid replacement step uses the same oriented
shape substitution as the one-step physical edge lemmas. -/
theorem replaceForeign_shape :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape =
    host.code.shape.substituteReversedBoundary
      host.plane.wellFormed removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape
      (host.replacement P newLeft newRight family
        removed hforeign).plane.wellFormed
      (host.replacement P newLeft newRight family
        removed hforeign).interfaceEq := by
  simp [ClosedPalettePlaneCode.replaceForeign,
    LabelledCode.insertOrientedDependent_shape,
    ClosedPalettePlaneCode.replacementInput]

/-- Each replacement removes one host vertex and appends every
gadget vertex, including nullary vertices. -/
theorem replaceForeign_vertexCount :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.vertexCount =
      (host.code.shape.vertexCount - 1) +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.vertexCount := by
  rw [host.replaceForeign_shape P newLeft newRight family
    removed hforeign]
  exact host.code.shape.substituteReversedBoundary_vertexCount
    host.plane.wellFormed removed
    (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape
    (host.replacement P newLeft newRight family
      removed hforeign).plane.wellFormed
    (host.replacement P newLeft newRight family
      removed hforeign).interfaceEq

/-- Complete one-step provenance: each output vertex is either an
old surviving host vertex or one inserted gadget vertex, with no
identification between the two blocks. -/
noncomputable def replaceForeignVertexEquiv :
    (Fin (host.code.shape.vertexCount - 1) ⊕
      Fin (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.vertexCount) ≃
      Fin (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape.vertexCount :=
  finSumFinEquiv.trans
    (finCongr (host.replaceForeign_vertexCount P newLeft newRight
      family removed hforeign).symm)

/-- The vertex equivalence keeps the index of a surviving host vertex. -/
@[simp] theorem replaceForeignVertexEquiv_survivor
    (vertex : Fin (host.code.shape.vertexCount - 1)) :
    host.replaceForeignVertexEquiv P newLeft newRight family
        removed hforeign (Sum.inl vertex) =
      Fin.cast
        (host.replaceForeign_vertexCount P newLeft newRight
          family removed hforeign).symm
        (Fin.castAdd _ vertex) := by
  rfl

/-- The vertex equivalence places gadget vertex `vertex` after the surviving host vertices. -/
@[simp] theorem replaceForeignVertexEquiv_gadget
    (vertex : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    host.replaceForeignVertexEquiv P newLeft newRight family
        removed hforeign (Sum.inr vertex) =
      Fin.cast
        (host.replaceForeign_vertexCount P newLeft newRight
          family removed hforeign).symm
        (Fin.natAdd (host.code.shape.vertexCount - 1) vertex) := by
  rfl

/-- A surviving vertex retains its ordered port count through the
actual source-level replacement. -/
theorem replaceForeign_arity_survivor
    (vertex : Fin (host.code.shape.vertexCount - 1)) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.arity
        (host.replaceForeignVertexEquiv P newLeft newRight family
          removed hforeign (Sum.inl vertex)) =
      host.code.shape.arity
        ((host.code.shape.survivingVertexEquiv removed).symm
          vertex).val := by
  rw [host.replaceForeignVertexEquiv_survivor P newLeft newRight
    family removed hforeign]
  exact host.code.shape.substituteReversedBoundary_arity_survivor
    host.plane.wellFormed removed
    (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape
    (host.replacement P newLeft newRight family
      removed hforeign).plane.wellFormed
    (host.replacement P newLeft newRight family
      removed hforeign).interfaceEq vertex

/-- Every inserted gadget vertex retains its ordered port count,
including a right vertex with a nullary signature. -/
theorem replaceForeign_arity_gadget
    (vertex : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.arity
        (host.replaceForeignVertexEquiv P newLeft newRight family
          removed hforeign (Sum.inr vertex)) =
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.arity vertex := by
  rw [host.replaceForeignVertexEquiv_gadget P newLeft newRight
    family removed hforeign]
  exact host.code.shape.substituteReversedBoundary_arity_gadget
    host.plane.wellFormed removed
    (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape
    (host.replacement P newLeft newRight family
      removed hforeign).plane.wellFormed
    (host.replacement P newLeft newRight family
      removed hforeign).interfaceEq vertex

/-- The actual replacement preserves the complete ordered host and
gadget label blocks under the same vertex equivalence. In particular,
the Boolean left/right shore of each physical vertex is unchanged. -/
theorem replaceForeign_labelBlocks :
    (fun vertex : Fin
      ((host.code.shape.vertexCount - 1) +
        (host.replacement P newLeft newRight family
          removed hforeign).gadget.shape.vertexCount) =>
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code.signatureCode
          (Fin.cast
            (host.replaceForeign_vertexCount P newLeft newRight
              family removed hforeign).symm vertex)) =
    Fin.addCases
      (fun survivor : Fin (host.code.shape.vertexCount - 1) =>
        host.code.signatureCode
          ((host.code.shape.survivingVertexEquiv removed).symm
            survivor).val)
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.signatureCode := by
  funext vertex
  have hblock := congrFun
    (insertOrientedDependent_labelBlocks
      (host.replacementInput P newLeft newRight family
        removed hforeign)) vertex
  have hindex :
      Fin.cast
        (host.replaceForeign_vertexCount P newLeft newRight
          family removed hforeign).symm vertex =
      Fin.cast
        (insertOrientedDependent_vertexCount
          (host.replacementInput P newLeft newRight family
            removed hforeign)).symm vertex := Fin.ext rfl
  rw [hindex]
  exact hblock

/-- Pointwise label transport for one surviving host vertex. -/
theorem replaceForeign_survivor_label
    (vertex : Fin (host.code.shape.vertexCount - 1)) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.signatureCode
        (host.replaceForeignVertexEquiv P newLeft newRight
          family removed hforeign (Sum.inl vertex)) =
      host.code.signatureCode
        ((host.code.shape.survivingVertexEquiv removed).symm
          vertex).val := by
  have hblock := congrFun
    (host.replaceForeign_labelBlocks P newLeft newRight
      family removed hforeign)
    (Fin.castAdd _ vertex)
  simpa [ClosedPalettePlaneCode.replaceForeignVertexEquiv,
    Fin.addCases] using hblock

/-- Pointwise label transport for one inserted gadget vertex. -/
theorem replaceForeign_gadget_label
    (vertex : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.signatureCode
        (host.replaceForeignVertexEquiv P newLeft newRight
          family removed hforeign (Sum.inr vertex)) =
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.signatureCode vertex := by
  have hblock := congrFun
    (host.replaceForeign_labelBlocks P newLeft newRight
      family removed hforeign)
    (Fin.natAdd (host.code.shape.vertexCount - 1) vertex)
  simpa [ClosedPalettePlaneCode.replaceForeignVertexEquiv,
    Fin.addCases] using hblock

/-- The actual `replaceForeign` step supplies the complete typed
vertex/ordered-port ledger, with no source-order assumption. -/
noncomputable def replaceForeignVertexLedger :
    OrientedReplacementVertexLedger host.code.shape removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code.shape where
  vertices := host.replaceForeignVertexEquiv P newLeft newRight
    family removed hforeign
  survivorArity := host.replaceForeign_arity_survivor P newLeft
    newRight family removed hforeign
  gadgetArity := host.replaceForeign_arity_gadget P newLeft
    newRight family removed hforeign

/-- The actual source-level replacement supplies a complete
vertex, port and left/right label ledger for this one insertion. -/
noncomputable def replaceForeignLabelLedger :
    OrientedReplacementLabelLedger host.code removed
      (host.replacement P newLeft newRight family
        removed hforeign).gadget
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code where
  vertices := host.replaceForeignVertexLedger P newLeft newRight
    family removed hforeign
  survivorLabel := host.replaceForeign_survivor_label P newLeft
    newRight family removed hforeign
  gadgetLabel := host.replaceForeign_gadget_label P newLeft
    newRight family removed hforeign

end ClosedPalettePlaneCode
end SymPlGH.Bridge
