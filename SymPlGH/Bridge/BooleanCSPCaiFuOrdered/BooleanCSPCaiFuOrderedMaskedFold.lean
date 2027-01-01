module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPhysicalStep

/-!
# Whole-path scalar and parity-mask recurrence

The masked one-step law telescopes through every sector of an
ordered original right boundary. No virtual table is added to the
physical palette. The result retains a concrete Boolean mask on
the original left rows for the final selected-table comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- One original adjacent sector changes the left parity target
exactly when its two ports meet distinct left rows. -/
def caiFuOriginalAdjacentMaskAction
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (mask : Fin original.val.left.length → Bool) :
    Fin original.val.left.length → Bool :=
  if (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.first).1 =
     (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.second).1 then mask
  else caiFuToggleTwoRows
    (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.first).1
    (caiFuLeftSiteOfRight original.val
      original.property.leftOnce pair.second).1 mask

/-- Reverse-time mask propagation along the physical path. -/
def caiFuOriginalAdjacentMaskFold
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val))
    (mask : Fin original.val.left.length → Bool) :
    Fin original.val.left.length → Bool :=
  pairs.foldr (fun pair current =>
    caiFuOriginalAdjacentMaskAction original pair current) mask

/-- Number of actually printed double-one binary rows in the
ordered path; same-variable adjacent pairs cost no scalar. -/
def caiFuOriginalAdjacentChordCount
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right) :
    List (CaiFuOriginalAdjacentRightPair original.val) → ℕ
  | [] => 0
  | pair :: rest =>
      (if (caiFuLeftSiteOfRight original.val
          original.property.leftOnce pair.first).1 =
         (caiFuLeftSiteOfRight original.val
          original.property.leftOnce pair.second).1 then 0 else 1) +
      caiFuOriginalAdjacentChordCount original rest

/-- Every source-level adjacent path has an exact physical value
law for every incoming original left-row parity target. -/
theorem caiFuOrderedPhysicalFold_maskedValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (state : CaiFuOrderedPhysicalState right original)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val))
    (mask : Fin original.val.left.length → Bool) :
    let final := pairs.foldl
      (caiFuOrderedPhysicalStateStep right original scalar
        binaryLabel htable) state
    caiFuMaskedRawValue right final.1.val
        (final.2.1.liftMask mask) =
      scalar ^ (caiFuOriginalAdjacentChordCount original pairs) *
        caiFuMaskedRawValue right state.1.val
          (state.2.1.liftMask
            (caiFuOriginalAdjacentMaskFold original pairs mask)) := by
  induction pairs generalizing state with
  | nil =>
      simp [caiFuOriginalAdjacentChordCount,
        caiFuOriginalAdjacentMaskFold]
  | cons pair tail ih =>
      let next := caiFuOrderedPhysicalStateStep right original scalar
        binaryLabel htable state pair
      have htail := ih next
      change
        caiFuMaskedRawValue right
          ((tail.foldl
            (caiFuOrderedPhysicalStateStep right original scalar
              binaryLabel htable) next).1).val
          ((tail.foldl
            (caiFuOrderedPhysicalStateStep right original scalar
              binaryLabel htable) next).2.1.liftMask mask) =
        scalar ^ caiFuOriginalAdjacentChordCount original tail *
          caiFuMaskedRawValue right next.1.val
            (next.2.1.liftMask
              (caiFuOriginalAdjacentMaskFold original tail mask)) at htail
      dsimp only [List.foldl_cons]
      rw [htail]
      by_cases hsame :
          (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.first).1 =
          (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.second).1
      · have hstep := caiFuOrderedPhysicalStateStep_maskedValue
          right original scalar binaryLabel htable state pair
          (caiFuOriginalAdjacentMaskFold original tail mask)
        simp only [ite_eq_left hsame] at hstep
        rw [hstep]
        simp [caiFuOriginalAdjacentChordCount,
          caiFuOriginalAdjacentMaskFold,
          caiFuOriginalAdjacentMaskAction, hsame]
      · have hstep := caiFuOrderedPhysicalStateStep_maskedValue
          right original scalar binaryLabel htable state pair
          (caiFuOriginalAdjacentMaskFold original tail mask)
        simp only [ite_eq_right hsame] at hstep
        rw [hstep]
        simp only [caiFuOriginalAdjacentChordCount,
          caiFuOriginalAdjacentMaskFold, List.foldr_cons,
          caiFuOriginalAdjacentMaskAction, ite_eq_right hsame,
          Nat.zero_add]
        rw [add_comm 1 (caiFuOriginalAdjacentChordCount original tail)]
        rw [pow_succ]
        ring

/-- The actual fixed-language path, started at the original
certified source, obeys the same explicit scalar/mask equation. -/
theorem caiFuOrderedPhysicalPath_maskedValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val))
    (mask : Fin original.val.left.length → Bool) :
    let final := caiFuOrderedPhysicalPath right original scalar
      binaryLabel htable pairs
    caiFuMaskedRawValue right final.1.val
        (final.2.1.liftMask mask) =
      scalar ^ (caiFuOriginalAdjacentChordCount original pairs) *
        caiFuMaskedRawValue right original.val
          (caiFuOriginalAdjacentMaskFold original pairs mask) := by
  have hmask (currentMask : Fin original.val.left.length → Bool) :
      (CaiFuOriginalRightPortTransport.refl right original).liftMask
        currentMask = currentMask := by
    funext row
    apply congrArg currentMask
    apply Fin.ext
    rfl
  simpa only [caiFuOrderedPhysicalPath, hmask] using
    caiFuOrderedPhysicalFold_maskedValue right original scalar
      binaryLabel htable
      ⟨original, CaiFuOriginalRightPortTransport.refl right original,
        []⟩ pairs mask

end SymPlGH.Bridge
