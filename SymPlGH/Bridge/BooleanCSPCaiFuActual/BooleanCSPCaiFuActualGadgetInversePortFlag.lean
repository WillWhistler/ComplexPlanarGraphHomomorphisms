module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginInverseRoster
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginPortArity

/-!
# Final physical ports at an inverse actual-gadget origin

The inverse stage roster selects the physical gadget vertex from a
cumulative true-side origin. Its inserted origin and every final
physical flag are exactly the cumulative ones, with the arity cast
made explicit for dependent ordered ports.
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

/-- The typed inverse right vertex names the very same cumulative
inserted origin. -/
theorem actualOriginInverseStageRightVertex_toOrigin
    (origin : {origin : PhysicalInsertedOrigin Q []
        [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily
          Q table actual scalar hscalar htable) host //
      origin.sourceLabel.1 = true}) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
      [caiFuActualTernarySignature table] family host).symm origin.1
    PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family
      (PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host pair.1)
      (actualOriginInverseStageRightVertex
        Q table actual scalar hscalar htable host origin).1 = origin.1 := by
  exact actualOriginInverseStage_toOrigin
    Q table actual scalar hscalar htable host origin

end SymPlGH.Bridge
