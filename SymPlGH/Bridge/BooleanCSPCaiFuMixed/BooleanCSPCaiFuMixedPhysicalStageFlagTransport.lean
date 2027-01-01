module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalSelectedScope
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftStageRoster

/-!
# Literal final flags of canonical physical vertices

The cumulative physical endpoint theorems name flags through their
stage origins. The numeric scope lemmas name the same flags through
the complete canonical left and right vertex equivalences. These
equalities expose the shared final ShapeCode ports.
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
  (htable : ∀ bits, actual.sourceValue bits = scalar * table bits)
  (source : PlaneInput
    (Q.extend [] [caiFuActualTernarySignature table]))

/-- A right inserted origin's canonical final vertex and port are
literally its cumulative final physical flag. -/
theorem actualCanonicalTrueInserted_finalFlag
    (origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable))
    (port : Fin origin.1.sourceArity) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)).final
    let right := canonicalFinalTrueVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inr origin)
    final.code.shape.portFlag right.1
      (Fin.cast origin.1.finalVertex_arity.symm port) =
        origin.1.finalFlag Q [] [caiFuActualTernarySignature table] port := by
  rfl

/-- A left inserted origin's canonical final vertex and port are
literally its cumulative final physical flag. -/
theorem actualCanonicalFalseInserted_finalFlag
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable))
    (port : Fin origin.1.sourceArity) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source)).final
    let left := canonicalFinalFalseVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inr origin)
    final.code.shape.portFlag left.1
      (Fin.cast origin.1.finalVertex_arity.symm port) =
        origin.1.finalFlag Q [] [caiFuActualTernarySignature table] port := by
  rfl

/-- An original source left vertex has the same final flag through
the canonical left-vertex equivalence and the cumulative base-vertex
transport. -/
theorem actualCanonicalBaseLeft_finalFlag
    (index : Fin source.val.left.length)
    (port : Fin ((canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source).code.shape.arity
        ((canonicalBaseLeftVertexEquiv Q
          [caiFuActualTernarySignature table] source index).1.1))) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let left := canonicalFinalFalseVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inl index)
    final.code.shape.portFlag left.1
      (Fin.cast (eliminateForeignLabelsBaseVertex_arity Q []
        [caiFuActualTernarySignature table] family host
        (canonicalBaseLeftVertexEquiv Q
          [caiFuActualTernarySignature table] source index).1).symm port) =
      final.code.shape.portFlag
        (eliminateForeignLabelsBaseVertex Q []
          [caiFuActualTernarySignature table] family host
          (canonicalBaseLeftVertexEquiv Q
            [caiFuActualTernarySignature table] source index).1)
        (Fin.cast (eliminateForeignLabelsBaseVertex_arity Q []
          [caiFuActualTernarySignature table] family host
          (canonicalBaseLeftVertexEquiv Q
            [caiFuActualTernarySignature table] source index).1).symm port) := by
  rfl

end SymPlGH.Bridge
