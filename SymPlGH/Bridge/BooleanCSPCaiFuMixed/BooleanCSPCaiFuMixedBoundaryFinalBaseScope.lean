module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialRightScope
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedBoundPhysicalSource
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialRightLeftScope
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalCanonicalRightMate

/-!
# Mixed boundary ports retain their source variable in the final gadget code

An external port of an inserted actual ternary gadget meets the same
physical base-left variable as the corresponding original exceptional
constraint port. The source constraint occurrence and its ordered scope
position are retained, including repeated variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- A boundary variable in the scope of an inserted gadget constraint comes from a port of the
    source constraint at the same position, and the final pairing joins a port of the corresponding
    old base vertex to the origin's final flag of that port. -/
theorem caiFuMixedShared_boundaryScope_finalBaseVariable
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily Q table actualWide
      scalar hscalar htableWide
    ∀ {ordinal : ℕ}
      (stage : PhysicalInsertionStage Q []
        [caiFuActualTernarySignature table] family host ordinal)
      (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
          [caiFuActualTernarySignature table] family stage //
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family stage vertex
          ).sourceLabel.1 = true})
      (port : Fin ((languageOfList Q.palette.right).arity
        ((actualWide.toOpenCSPWitness).label
          (actualStageConstraintEquiv Q table actualWide scalar
            hscalar htableWide stage right))))
      (boundaryVariable : Fin 3),
      (actualWide.toOpenCSPWitness).variableAt
          (actualStageConstraintEquiv Q table actualWide scalar
            hscalar htableWide stage right) port =
          Sum.inl boundaryVariable →
      let origin := PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1
      let index := origin.canonicalSourceRightIndex Q
        [caiFuActualTernarySignature table] source family
      ∃ sourcePort : Fin (source.val.right.get index).ports.length,
        sourcePort.val = boundaryVariable.val ∧
        let hleft := source.property.1.2.2.1
        let rightPort : RowPort source.val.right := ⟨index, sourcePort⟩
        let left := (sidePortEquiv source.val.left hleft).symm
          (edgeAt source.val.right rightPort)
        let old := (canonicalBaseLeftVertexEquiv Q
          [caiFuActualTernarySignature table] source left.1).1
        ∃ occurrence : Fin input.val.1.constraints.length,
          occurrence.val = index.val ∧
          ∃ scopePort : Fin
              (input.val.1.constraints.get occurrence).scope.length,
            scopePort.val = boundaryVariable.val ∧
            (input.val.1.constraints.get occurrence).scope.get scopePort =
              left.1.val ∧
            ∃ oldPort : Fin (host.code.shape.arity old.1),
              let final := eliminateForeignLabels Q []
                [caiFuActualTernarySignature table] family host
              final.final.code.shape.pairing
                (final.final.code.shape.portFlag
                  (eliminateForeignLabelsBaseVertex Q []
                    [caiFuActualTernarySignature table] family host old)
                  (Fin.cast (eliminateForeignLabelsBaseVertex_arity Q []
                    [caiFuActualTernarySignature table] family host
                    old).symm oldPort)) =
                  origin.finalFlag Q []
                    [caiFuActualTernarySignature table]
                    (Fin.rev (Fin.cast
                      (actualStage_constraint_sourceArity Q table
                        actualWide scalar hscalar htableWide stage
                        right).symm port)) := by
  dsimp only
  intro ordinal stage right port boundaryVariable hboundary
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table])
    extended gadgetBound
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table])
    extended gadgetBound
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
    actual.widenCaiFuCopyBound hle
  let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
    caiFuMixedSharedActual_sourceValue P table input
      gadgetBound actual scalar htable
  let family := caiFuActualTernaryPhysicalFamily Q table actualWide
    scalar hscalar htableWide
  let origin := PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family stage right.1
  let index := origin.canonicalSourceRightIndex Q
    [caiFuActualTernarySignature table] source family
  obtain ⟨sourcePort, hsourcePort, foreignPort, hconnection, hphysical⟩ :=
    actualStage_boundaryScope_sourceRowPort Q table actualWide scalar
      hscalar htableWide source stage right port boundaryVariable hboundary
  let rightPort : RowPort source.val.right := ⟨index, sourcePort⟩
  obtain ⟨occurrence, hoccurrence, scopePort, hscopePort, hscope⟩ :=
    caiFuMixedForwardCopyShared_rightPort_sourceVariable P table input
      gadgetBound rightPort
  obtain ⟨oldPort, hfinal⟩ :=
    canonicalForeignRightPort_finalBaseLeft Q
      [caiFuActualTernarySignature table] source family stage right.1
      (Fin.rev (Fin.cast
        (actualStage_constraint_sourceArity Q table actualWide scalar
          hscalar htableWide stage right).symm port))
      index sourcePort foreignPort hphysical hconnection
  refine ⟨sourcePort, hsourcePort, occurrence, hoccurrence,
    scopePort, ?_, hscope, oldPort, hfinal⟩
  exact hscopePort.trans hsourcePort

end SymPlGH.Bridge
