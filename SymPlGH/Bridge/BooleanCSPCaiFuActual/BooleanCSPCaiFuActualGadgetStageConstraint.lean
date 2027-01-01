module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalOriginLexOrder
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryActualSubstitution
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryOpenCSP

/-!
# Selected physical gadget rows and open-CSP constraint vertices

The same fixed actual all-negative ternary boundary is inserted at
every foreign occurrence. This file identifies each selected gadget
vertex with the physical vertex named by the open-CSP witness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- The substitution family of the actual ternary gadget. -/
noncomputable abbrev caiFuActualTernaryPhysicalFamily :=
  caiFuActualTernarySubstitutionFamily Q table actual scalar hscalar htable

private theorem actualTernaryFamily_realization_gadget
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (Q.palette.extend [] [caiFuActualTernarySignature table])
      arity label)
    (hforeign : IsForeignLabel Q.palette label) :
    ((caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable).realization
      arity label hvalid hforeign).gadget =
        actual.cert.labelledCode := by
  unfold caiFuActualTernaryPhysicalFamily caiFuActualTernarySubstitutionFamily
  generalize_proofs hunique htableProof hreverse at ⊢
  dsimp only
  cases hunique arity label hvalid hforeign with
  | intro harity hlabel =>
      cases harity
      cases hlabel
      simp [AdjoinedGadgetRealization.ofScaledActualBoundary]

/-- The gadget inserted when a foreign vertex of the host is replaced is the labelled code of the
    fixed actual gadget. -/
theorem actualReplacement_gadget_eq
    (host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table]))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel Q.palette
      (host.code.signatureCode removed)) :
    (host.replacement Q [] [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      removed hforeign).gadget = actual.cert.labelledCode := by
  exact actualTernaryFamily_realization_gadget
    Q table actual scalar hscalar htable
    (host.code.shape.arity removed)
    (host.code.signatureCode removed)
    (host.plane.colorConsistent.1 removed) hforeign

/-- A selected physical gadget vertex is literally an ordered vertex
of the fixed actual boundary, regardless of elimination depth. -/
noncomputable def actualStageVertexEquiv
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal) :
    PhysicalInsertionStage.GadgetVertex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage ≃ Fin actual.gadget.shape.vertexCount := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      exact Equiv.cast (congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          Fin code.shape.vertexCount)
        (actualReplacement_gadget_eq Q table actual scalar hscalar htable
          currentHost (firstForeignVertex Q.palette currentHost.code hpositive)
          (firstForeignVertex_foreign Q.palette currentHost.code hpositive)))
  | later hpositive rest ih =>
      exact ih

private theorem code_label_transport_equiv
    {first second : LabelledCode (fun _ => Bool × ℕ)}
    (hcode : first = second)
    (vertex : Fin first.shape.vertexCount) :
    first.signatureCode vertex =
      second.signatureCode
        (Equiv.cast (congrArg
          (fun code : LabelledCode (fun _ => Bool × ℕ) =>
            Fin code.shape.vertexCount) hcode) vertex) := by
  cases hcode
  rfl

private theorem code_arity_transport_equiv
    {first second : LabelledCode (fun _ => Bool × ℕ)}
    (hcode : first = second)
    (vertex : Fin first.shape.vertexCount) :
    first.shape.arity vertex =
      second.shape.arity
        (Equiv.cast (congrArg
          (fun code : LabelledCode (fun _ => Bool × ℕ) =>
            Fin code.shape.vertexCount) hcode) vertex) := by
  cases hcode
  rfl

private theorem code_vertex_val_transport_equiv
    {first second : LabelledCode (fun _ => Bool × ℕ)}
    (hcode : first = second)
    (vertex : Fin first.shape.vertexCount) :
    (Equiv.cast (congrArg
      (fun code : LabelledCode (fun _ => Bool × ℕ) =>
        Fin code.shape.vertexCount) hcode) vertex).val =
      vertex.val := by
  cases hcode
  rfl

/-- Each selected vertex retains the actual boundary's physical
label, including its left or right shore and row label. -/
theorem actualStage_sourceLabel
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal)
    (vertex : PhysicalInsertionStage.GadgetVertex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage) :
    (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage vertex).sourceLabel =
        actual.cert.labels
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            stage vertex) := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      simp only [PhysicalInsertionStage.toOrigin,
        PhysicalInsertedOrigin.sourceLabel]
      have hGadget := actualReplacement_gadget_eq Q table actual scalar hscalar htable
        currentHost (firstForeignVertex Q.palette currentHost.code hpositive)
        (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
      exact code_label_transport_equiv hGadget vertex
  | later hpositive rest ih =>
      exact ih vertex

/-- Ordered port count of every selected physical vertex equals the
port count of its fixed actual-boundary vertex. -/
theorem actualStage_sourceArity
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal)
    (vertex : PhysicalInsertionStage.GadgetVertex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage) :
    (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage vertex).sourceArity =
        actual.gadget.shape.arity
          (actualStageVertexEquiv Q table actual scalar hscalar htable
            stage vertex) := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      simp only [PhysicalInsertionStage.toOrigin,
        PhysicalInsertedOrigin.sourceArity]
      have hGadget := actualReplacement_gadget_eq Q table actual scalar hscalar htable
        currentHost (firstForeignVertex Q.palette currentHost.code hpositive)
        (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
      exact code_arity_transport_equiv hGadget vertex
  | later hpositive rest ih =>
      exact ih vertex

/-- The physical local vertex ordinal is the actual boundary's
ordered vertex ordinal, even after earlier substitutions. -/
theorem actualStage_localVertexIndex
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal)
    (vertex : PhysicalInsertionStage.GadgetVertex Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage) :
    (PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage vertex).localVertexIndex =
        (actualStageVertexEquiv Q table actual scalar hscalar htable
          stage vertex).val := by
  rw [PhysicalInsertionStage.toOrigin_localVertexIndex]
  induction stage with
  | now hpositive =>
      rename_i currentHost
      have hGadget := actualReplacement_gadget_eq Q table actual scalar hscalar htable
        currentHost (firstForeignVertex Q.palette currentHost.code hpositive)
        (firstForeignVertex_foreign Q.palette currentHost.code hpositive)
      exact (code_vertex_val_transport_equiv hGadget vertex).symm
  | later hpositive rest ih =>
      exact ih vertex

/-- At each physical substitution stage, the right-shore vertices
are exactly the constraints of the same fixed open-CSP witness.
The equivalence keeps the gadget's ordered numeric vertex index. -/
noncomputable def actualStageConstraintEquiv
    {host : ClosedPalettePlaneCode
      (Q.palette.extend [] [caiFuActualTernarySignature table])}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      host ordinal) :
    {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage vertex).sourceLabel.1 = true} ≃
      (actual.toOpenCSPWitness).Constraint := by
  apply Equiv.subtypeEquiv
    (actualStageVertexEquiv Q table actual scalar hscalar htable stage)
  intro vertex
  rw [actualStage_sourceLabel Q table actual scalar hscalar htable stage vertex]

end SymPlGH.Bridge
