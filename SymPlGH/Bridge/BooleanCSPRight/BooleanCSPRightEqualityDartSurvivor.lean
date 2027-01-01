module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityEulerBridge
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSpliceCode

/-!
# Exact surviving dart carrier for EQ₂ deletion

The physical splice deletes two complete incidence edges, so both
shores of each edge disappear.  This equivalence fixes the exact
dart renumbering for the terminal rotation-system comparison.  It
does not depend on which of the two variable IDs is repeated.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The printed dart carrier is precisely the old carrier with both
selected physical edges removed, preserving the left/right flag. -/
def rightEqualitySurvivorDartEquiv
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount) :
    (Fin (edgeCount - 2) × Bool) ≃
      {old : Fin edgeCount × Bool //
        old.1.val ≠ blockStart ∧ old.1.val ≠ blockStart + 1} where
  toFun dart :=
    ⟨((rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary
      dart.1).val, dart.2),
      (rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary
        dart.1).property⟩
  invFun old :=
    ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart hbinary).symm
      ⟨old.1.1, old.2⟩, old.1.2)
  left_inv dart := by
    cases dart with
    | mk edge side =>
      apply Prod.ext
      · exact (rightEqualitySurvivorEdgeEquiv edgeCount blockStart
          hbinary).symm_apply_apply edge
      · rfl
  right_inv old := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((rightEqualitySurvivorEdgeEquiv edgeCount blockStart
          hbinary).apply_symm_apply ⟨old.1.1, old.2⟩)
    · rfl

/-- The survivor dart equivalence sends a dart to the corresponding old dart. -/
@[simp] theorem rightEqualitySurvivorDartEquiv_val
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (dart : Fin (edgeCount - 2) × Bool) :
    (rightEqualitySurvivorDartEquiv edgeCount blockStart hbinary dart).val =
      (rightEqualityOldEdge edgeCount blockStart hbinary dart.1,
        dart.2) := rfl

end SymPlGH.Bridge
