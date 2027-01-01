module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedMaskedFold

/-!
# Endpoint cancellation for ordered parity targets

Each adjacent sector toggles the parity targets of its two incident
left rows. In a contiguous right-row path, interior ports occur in
two sectors and cancel, including when several ports meet one left row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A Boolean row-mask action for two endpoints. Coincident endpoints
cancel, as happens when two ports meet the same left row. -/
def caiFuTwoRowMaskAction {m : ℕ}
    (a b : Fin m) (mask : Fin m → Bool) : Fin m → Bool :=
  if a = b then mask else caiFuToggleTwoRows a b mask

/-- The two-row mask action toggles the mask at the two rows. -/
theorem caiFuTwoRowMaskAction_xor {m : ℕ}
    (a b : Fin m) (mask : Fin m → Bool) (row : Fin m) :
    caiFuTwoRowMaskAction a b mask row =
      ((mask row ^^ decide (row = a)) ^^ decide (row = b)) := by
  by_cases hab : a = b
  · subst b
    by_cases hr : row = a
    · subst row
      cases hm : mask a <;> simp [caiFuTwoRowMaskAction, hm]
    · cases hm : mask row <;> simp [caiFuTwoRowMaskAction, hm, hr]
  · by_cases ha : row = a <;> by_cases hb : row = b <;>
      cases hm : mask row <;>
        simp_all [caiFuTwoRowMaskAction, caiFuToggleTwoRows]

/-- The physical action is the abstract two-row toggle. -/
theorem caiFuOriginalAdjacentMaskAction_eq_twoRow
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (mask : Fin original.val.left.length → Bool) :
    caiFuOriginalAdjacentMaskAction original pair mask =
      caiFuTwoRowMaskAction
        (caiFuLeftSiteOfRight original.val
          original.property.leftOnce pair.first).1
        (caiFuLeftSiteOfRight original.val
          original.property.leftOnce pair.second).1 mask := rfl

end SymPlGH.Bridge
