module

public import SymPlGH.Statement.DisjointUnion
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import SymPlGH.Source.GeneratedComponentSum

/-!
# Disjoint union and the statement's planar rotation system

The concrete edge renaming in `Statement.DisjointUnion` induces a canonical
sum equivalence on darts. The proofs below connect it to the finite
permutation and component calculus.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- Darts of the two inputs are exactly the darts of their disjoint union. -/
def unionDartEquiv (first second : RawCode) :
    Dart first ⊕ Dart second ≃ Dart (first.disjointUnion second) where
  toFun
    | Sum.inl dart => (Fin.castAdd second.edgeCount dart.1, dart.2)
    | Sum.inr dart => (Fin.natAdd first.edgeCount dart.1, dart.2)
  invFun dart :=
    match (finSumFinEquiv.symm dart.1) with
    | Sum.inl edge => Sum.inl (edge, dart.2)
    | Sum.inr edge => Sum.inr (edge, dart.2)
  left_inv := by
    intro dart
    rcases dart with ⟨edge, side⟩ | ⟨edge, side⟩ <;>
      simp [finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
  right_inv := by
    intro dart
    rcases dart with ⟨edge, side⟩
    induction edge using Fin.addCases with
    | left edge => simp [finSumFinEquiv_symm_apply_castAdd]; rfl
    | right edge => simp [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- A dart of the first code keeps its edge index and side in the union. -/
@[simp] theorem unionDartEquiv_inl (first second : RawCode)
    (dart : Dart first) :
    unionDartEquiv first second (Sum.inl dart) =
      (Fin.castAdd second.edgeCount dart.1, dart.2) := rfl

/-- A dart of the second code keeps its side in the union, with its edge index shifted up by the
    edge count of the first code. -/
@[simp] theorem unionDartEquiv_inr (first second : RawCode)
    (dart : Dart second) :
    unionDartEquiv first second (Sum.inr dart) =
      (Fin.natAdd first.edgeCount dart.1, dart.2) := rfl

/-- Rotate independently in the two summands, then use the combined dart
numbering. -/
def unionRotation (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second)) :
    Equiv.Perm (Dart (first.disjointUnion second)) :=
  transportPerm (unionDartEquiv first second)
    (Equiv.Perm.sumCongr firstRotation secondRotation)

/-- The union rotation acts on darts of the first code by the first rotation. -/
@[simp] theorem unionRotation_castAdd (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (dart : Dart first) :
    unionRotation first second firstRotation secondRotation
      (Fin.castAdd second.edgeCount dart.1, dart.2) =
      (Fin.castAdd second.edgeCount (firstRotation dart).1,
        (firstRotation dart).2) := by
  change unionRotation first second firstRotation secondRotation
      (unionDartEquiv first second (Sum.inl dart)) =
    unionDartEquiv first second (Sum.inl (firstRotation dart))
  simp only [unionRotation, transportPerm, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply]
  rfl

/-- The union rotation acts on darts of the second code by the second rotation. -/
@[simp] theorem unionRotation_natAdd (first second : RawCode)
    (firstRotation : Equiv.Perm (Dart first))
    (secondRotation : Equiv.Perm (Dart second))
    (dart : Dart second) :
    unionRotation first second firstRotation secondRotation
      (Fin.natAdd first.edgeCount dart.1, dart.2) =
      (Fin.natAdd first.edgeCount (secondRotation dart).1,
        (secondRotation dart).2) := by
  change unionRotation first second firstRotation secondRotation
      (unionDartEquiv first second (Sum.inr dart)) =
    unionDartEquiv first second (Sum.inr (secondRotation dart))
  simp only [unionRotation, transportPerm, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply]
  rfl

end SymPlGH.Bridge
