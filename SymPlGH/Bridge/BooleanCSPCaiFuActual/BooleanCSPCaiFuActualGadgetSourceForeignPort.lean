module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetBoundaryPair
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalCanonicalSelectedForeignVertex

/-!
# Original source occurrence of an actual gadget boundary port

The selected gadget boundary variable has an original physical right
port. The cumulative substitution trace identifies its right row by
occurrence index, even when several rows have the same foreign label.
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

/-- Every row with the sole adjoined right label has exactly three
ordered ports. This uses source well-formedness, not a numerical
assumption about the raw input. -/
theorem caiFuActualSourceForeignRow_arity
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (index : Fin source.val.right.length)
    (hforeign : IsForeignLabel Q.palette
      (true, (source.val.right.get index).label)) :
    (source.val.right.get index).ports.length = 3 := by
  obtain ⟨hlabel, harity⟩ := source.property.1.2.1
    (source.val.right.get index) (List.get_mem _ _)
  have hlow : Q.palette.right.length ≤
      (source.val.right.get index).label := by
    simpa [IsForeignLabel, paletteSide] using hforeign
  have hhigh : (source.val.right.get index).label <
      Q.palette.right.length + 1 := by
    simpa [Presentation.extend, Palette.extend] using hlabel
  have heq : (source.val.right.get index).label =
      Q.palette.right.length := by omega
  have hget :
      (Q.extend [] [caiFuActualTernarySignature table]).palette.right.get
        ⟨(source.val.right.get index).label, hlabel⟩ =
      caiFuActualTernarySignature table := by
    change (Q.palette.right ++ [caiFuActualTernarySignature table]).get
      ⟨(source.val.right.get index).label, hlabel⟩ = _
    have hfin :
        (⟨(source.val.right.get index).label, hlabel⟩ :
          Fin (Q.palette.right ++ [caiFuActualTernarySignature table]).length) =
        ⟨Q.palette.right.length, by simp⟩ := Fin.ext heq
    rw [hfin]
    simp [List.get_eq_getElem, List.getElem_append_right]
  rw [hget] at harity
  exact harity

/-- The physical source port of a generated external scope entry is
at the canonical indexed original foreign right row. Its port number
is the reversal of the ternary boundary variable number. -/
theorem actualStage_boundaryScope_canonicalSourceRightPort
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source) ordinal)
    (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage vertex).sourceLabel.1 = true})
    (port : Fin ((languageOfList Q.palette.right).arity
      ((actual.toOpenCSPWitness).label
        (actualStageConstraintEquiv Q table actual scalar hscalar htable
          stage right))))
    (boundaryVariable : Fin 3)
    (hboundary : (actual.toOpenCSPWitness).variableAt
      (actualStageConstraintEquiv Q table actual scalar hscalar htable
        stage right) port = Sum.inl boundaryVariable) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let original := Fin.natAdd source.val.left.length
      ((PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1
        ).canonicalSourceRightIndex Q
          [caiFuActualTernarySignature table] source family)
    ∃ foreignPort : Fin (host.code.shape.arity original),
      PhysicalInsertionStage.SelectedGadgetConnection Q []
        [caiFuActualTernarySignature table] family stage original
          foreignPort right.1
          (Fin.rev (Fin.cast
            (actualStage_constraint_sourceArity Q table actual scalar
              hscalar htable stage right).symm port)) ∧
      foreignPort.val + boundaryVariable.val + 1 = 3 := by
  dsimp only
  obtain ⟨foreign, foreignPort, _, hconnection, hindex⟩ :=
    actualStage_boundaryScope_foreignPortIndex Q table actual scalar
      hscalar htable stage right port boundaryVariable hboundary
  have hvertex :=
    PhysicalInsertionStage.selectedGadgetConnection_canonicalForeignVertex
      Q [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      stage foreign foreignPort right.1
      (Fin.rev (Fin.cast
        (actualStage_constraint_sourceArity Q table actual scalar
          hscalar htable stage right).symm port)) hconnection
  subst foreign
  exact ⟨foreignPort, hconnection, hindex⟩

/-- The original source right-row port occupied by a generated
external variable has exactly that variable's ordinal position in
the stored CSP scope. The physical flag uses its reversed position. -/
theorem actualStage_boundaryScope_sourceRowPort
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source) ordinal)
    (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table actual scalar hscalar htable)
        stage vertex).sourceLabel.1 = true})
    (port : Fin ((languageOfList Q.palette.right).arity
      ((actual.toOpenCSPWitness).label
        (actualStageConstraintEquiv Q table actual scalar hscalar htable
          stage right))))
    (boundaryVariable : Fin 3)
    (hboundary : (actual.toOpenCSPWitness).variableAt
      (actualStageConstraintEquiv Q table actual scalar hscalar htable
        stage right) port = Sum.inl boundaryVariable) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let origin := PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family stage right.1
    let index := origin.canonicalSourceRightIndex Q
      [caiFuActualTernarySignature table] source family
    let original := Fin.natAdd source.val.left.length index
    ∃ sourcePort : Fin (source.val.right.get index).ports.length,
      sourcePort.val = boundaryVariable.val ∧
      ∃ foreignPort : Fin (host.code.shape.arity original),
        PhysicalInsertionStage.SelectedGadgetConnection Q []
          [caiFuActualTernarySignature table] family stage original
            foreignPort right.1
            (Fin.rev (Fin.cast
              (actualStage_constraint_sourceArity Q table actual scalar
                hscalar htable stage right).symm port)) ∧
        foreignPort.val = (Fin.rev sourcePort).val := by
  dsimp only
  let family := caiFuActualTernaryPhysicalFamily Q table actual scalar
    hscalar htable
  let origin := PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family stage right.1
  let index := origin.canonicalSourceRightIndex Q
    [caiFuActualTernarySignature table] source family
  have hforeign := origin.canonicalSourceRightIndex_foreign Q
    [caiFuActualTernarySignature table] source family
  have harity := caiFuActualSourceForeignRow_arity Q table source index
    hforeign
  obtain ⟨foreignPort, hconnection, hindex⟩ :=
    actualStage_boundaryScope_canonicalSourceRightPort Q table actual
      scalar hscalar htable source stage right port boundaryVariable hboundary
  let sourcePort : Fin (source.val.right.get index).ports.length :=
    Fin.cast harity.symm boundaryVariable
  refine ⟨sourcePort, rfl, foreignPort, hconnection, ?_⟩
  simp only [Fin.val_rev]
  have hsourceBound := sourcePort.isLt
  have hboundaryBound := boundaryVariable.isLt
  have hsourceVal : sourcePort.val = boundaryVariable.val := rfl
  dsimp only [index, origin, family] at harity
  omega

end SymPlGH.Bridge
