module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationSign

/-!
# Matching predicates and signs depend only on edge geometry

Replacing edge weights leaves every perfect selection and its intrinsic
sign unchanged when labelled sources and targets stay fixed.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- Two edge families with the same endpoints have the same matching choices. -/
theorem isMatchingChoice_congr_geometry
    {K L : Type} {m e : ℕ}
    (first : Fin e → Edge K (2 * m))
    (second : Fin e → Edge L (2 * m))
    (hsource : ∀ row, (first row).source = (second row).source)
    (htarget : ∀ row, (first row).target = (second row).target)
    (σ : Equiv.Perm (Fin (2 * m)))
    (choice : Fin m → Fin e) :
    IsMatchingChoice first σ choice ↔
      IsMatchingChoice second σ choice := by
  simp only [IsMatchingChoice, Edge.Fits, hsource, htarget]

/-- Two edge families with the same endpoints have the same perfect selections. -/
theorem isPerfectSelection_congr_geometry
    {K L : Type} {m e : ℕ}
    (first : Fin e → Edge K (2 * m))
    (second : Fin e → Edge L (2 * m))
    (hsource : ∀ row, (first row).source = (second row).source)
    (htarget : ∀ row, (first row).target = (second row).target)
    (selected : Finset (Fin e)) :
    IsPerfectSelection first selected ↔
      IsPerfectSelection second selected := by
  simp only [IsPerfectSelection, Edge.Incident, hsource, htarget]

/-- Two edge families with the same endpoints have the same matching signs. -/
theorem matchingSign_congr_geometry
    {K L : Type} {m e : ℕ}
    (first : Fin e → Edge K (2 * m))
    (second : Fin e → Edge L (2 * m))
    (hsource : ∀ row, (first row).source = (second row).source)
    (htarget : ∀ row, (first row).target = (second row).target)
    (σ : Equiv.Perm (Fin (2 * m)))
    (choice : Fin m → Fin e) :
    matchingSign first σ choice =
      matchingSign second σ choice := by
  unfold matchingSign directionSign
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hsource (choice i), htarget (choice i)]

/-- The sign of a matching set depends only on the endpoints of its edges. -/
theorem matchingSetSign_congr_geometry
    {K L : Type} {m e : ℕ}
    (first : Fin e → Edge K (2 * m))
    (second : Fin e → Edge L (2 * m))
    (hsource : ∀ row, (first row).source = (second row).source)
    (htarget : ∀ row, (first row).target = (second row).target)
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection first selected) :
    matchingSetSign first selected hperfect =
      matchingSetSign second selected
        ((isPerfectSelection_congr_geometry
          first second hsource htarget selected).mp hperfect) := by
  let representation :=
    canonicalOrderedRepresentation first selected hperfect
  let representation' : OrderedRepresentation second selected :=
    ⟨representation.val,
      (isMatchingChoice_congr_geometry
        first second hsource htarget _ _).mp
          representation.property.1,
      representation.property.2⟩
  calc
    matchingSetSign first selected hperfect =
        matchingSign first representation.val.1
          representation.val.2 :=
      (matchingSign_eq_matchingSetSign first selected
        hperfect representation).symm
    _ = matchingSign second representation'.val.1
          representation'.val.2 :=
      matchingSign_congr_geometry first second
        hsource htarget _ _
    _ = matchingSetSign second selected
          ((isPerfectSelection_congr_geometry
            first second hsource htarget selected).mp
              hperfect) :=
      matchingSign_eq_matchingSetSign second selected _
        representation'

end
end SymPlGH.Algorithm.Pfaffian
