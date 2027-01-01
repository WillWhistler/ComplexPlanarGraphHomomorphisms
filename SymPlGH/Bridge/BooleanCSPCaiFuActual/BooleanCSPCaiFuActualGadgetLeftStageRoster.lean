module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginInverseRoster
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftOrigins

/-!
# The actual gadget's left vertices in the cumulative origin roster

For each eliminated foreign occurrence, the selected actual gadget
contains one physical vertex for every left vertex of the fixed
boundary. The left-origin equivalence sends that cumulative inserted
vertex to exactly the same occurrence ordinal and gadget vertex,
including zero-arity left rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ bits, actual.sourceValue bits = scalar * table bits)
  (host : ClosedPalettePlaneCode
    (Q.palette.extend [] [caiFuActualTernarySignature table]))

/-- The exact cumulative origin of one actual gadget left vertex at
one selected foreign occurrence. -/
noncomputable def actualStageLeftOrigin
    (ordinal : Fin (foreignVertexCount Q.palette host.code))
    (left : {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}) :
    {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = false} := by
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let stage := PhysicalInsertionStage.atOrdinal Q []
    [caiFuActualTernarySignature table] family host ordinal
  let leftStage :=
    (actualStageVertexEquiv Q table actual scalar hscalar htable
      stage).symm left.1
  refine ⟨PhysicalInsertionStage.toOrigin Q []
    [caiFuActualTernarySignature table] family stage leftStage, ?_⟩
  rw [actualStage_sourceLabel Q table actual scalar hscalar
    htable stage leftStage]
  simpa only [leftStage, Equiv.apply_symm_apply] using left.2

/-- The global left-origin roster reads the exact occurrence ordinal
and exact typed actual-gadget left vertex, without a local permutation
or a shifted physical index. -/
theorem actualStage_leftOrigin_roster
    (ordinal : Fin (foreignVertexCount Q.palette host.code))
    (left : {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}) :
    actualOriginLeftEquiv Q table actual scalar hscalar htable
      host (actualStageLeftOrigin Q table actual scalar hscalar
        htable host ordinal left) = (ordinal, left) := by
  apply Prod.ext
  · apply Fin.ext
    rw [actualOriginLeftEquiv_depth]
    exact PhysicalInsertionStage.toOrigin_depth Q []
      [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily
        Q table actual scalar hscalar htable)
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host ordinal)
      ((actualStageVertexEquiv Q table actual scalar hscalar htable
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable) host ordinal)).symm left.1)
  · apply Subtype.ext
    apply Fin.ext
    have hindex := actualOriginLeftEquiv_localVertexIndex
      Q table actual scalar hscalar htable host
      (actualStageLeftOrigin Q table actual scalar hscalar
        htable host ordinal left)
    have hlocal := actualStage_localVertexIndex
      Q table actual scalar hscalar htable
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host ordinal)
      ((actualStageVertexEquiv Q table actual scalar hscalar htable
        (PhysicalInsertionStage.atOrdinal Q []
          [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily
            Q table actual scalar hscalar htable) host ordinal)).symm left.1)
    simp only [Equiv.apply_symm_apply] at hlocal
    simp only [actualStageLeftOrigin] at hindex
    simpa only [actualStageLeftOrigin] using hindex.trans hlocal

end SymPlGH.Bridge
