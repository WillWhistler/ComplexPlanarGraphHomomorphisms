module

public import SymPlGH.Source.Map.MapReverseRotationPlane
public import SymPlGH.Source.Map.MapRootedAttachmentIncidence
public import SymPlGH.Source.FinRotateFirstReturn
public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbeddingComposition

/-!
# Marked face walks under reflection

The numbered occurrences and endpoint bits are fixed. The reading of
an oriented face at a vertex is carried by inverse rotation at that
vertex, which preserves its incidence and reverses the face order.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open PlanarHom PlanarHom.MultiGraph

/-- Reversing the rotation of a planar map gives a planar map. -/
theorem reverseRotation_isPlanar (code : MapCode) (hplane : code.IsPlanar) :
    (code.reverseRotation hplane.1).IsPlanar := by
  let hwell := hplane.1
  let reflected := code.reverseRotation hwell
  let hrev := code.reverseRotation_wellFormed hwell
  have hcount : reflected.componentCount = code.componentCount := by
    rw [reflected.componentCount_eq_natCard_componentQuotient hrev,
      code.componentCount_eq_natCard_componentQuotient hwell]
    apply Nat.card_congr
    apply Quotient.congr (Equiv.refl _)
    exact code.reverseRotation_eqvGen_iff hwell
  apply (reflected.isPlanar_iff_componentEulerMeasure_eq_zero hrev).mpr
  have hzero := (code.isPlanar_iff_componentEulerMeasure_eq_zero hwell).mp hplane
  have heuler : reflected.eulerCharacteristic = code.eulerCharacteristic :=
    code.reverseRotation_eulerCharacteristic hwell
  rw [componentEulerMeasure, hcount, heuler]
  exact hzero

/-- Reflection leaves the exact directed occurrence numbering unchanged. -/
noncomputable def EdgeOccurrenceAlignment.reverseRotation
    {V E : Type*} {G : MultiGraph V E}
    {code : MapCode} {hwell : code.WellFormed} (old : EdgeOccurrenceAlignment code hwell G) :
    EdgeOccurrenceAlignment (code.reverseRotation hwell) (code.reverseRotation_wellFormed hwell) G where
  dart := old.dart
  pairing_eq := old.pairing_eq
  sameCycle_iff d e := by
    rw [code.reverseRotation_rotationPermutation hwell]
    exact Equiv.Perm.sameCycle_inv.trans (old.sameCycle_iff d e)

end SymPlGH.Source.MapCode
