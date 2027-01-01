module

public import SymPlGH.Source.Permutation.PermutationSelectedFaceReturn
public import SymPlGH.Source.Permutation.PermutationEulerBound

/-!
# Components after suppressing the discarded rotation positions

The retained rotation visits the same original sites. Project any
discarded dart to an active dart at its site. An active pairing
still connects the same two active darts, while a discarded
pairing fixes its dart and creates no extra connection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable (rot mate : Equiv.Perm A) (keep : A → Prop)
variable (stable : ∀ d, keep (mate d) ↔ keep d)
variable (fixed : ∀ d, ¬ keep d → mate d = d)

abbrev PermutationSelectedReturnComponents.trimmed := selectedReturn rot keep
open PermutationSelectedReturnComponents
abbrev trimmedMate := mate.subtypePerm stable

theorem generatorConnected_of_sameCycle {C : Type} [Finite C] (p q : Equiv.Perm C)
    {x y : C} (cycle : p.SameCycle x y) :
    (eulerComponentSystem p q).Connected x y := by
  have walk := (eqvGen_orbitStep_iff_sameCycle p x y).mpr cycle
  exact eqvGen_map_of_rel id (sourceRelation := OrbitStep p)
    (targetRelation := (eulerComponentSystem p q).Step)
    (fun x y edge => Relation.EqvGen.rel x y (Or.inl edge)) walk

/-- If every original site has an active flag, suppressing its
discarded positions preserves the exact connected components. -/
def selectedReturnComponentEquiv (covers : ∀ d, ∃ a : {d // keep d}, rot.SameCycle d a.val) :
    (eulerComponentSystem (trimmed rot keep) (trimmedMate mate keep stable)).ComponentQuotient ≃
      (eulerComponentSystem rot mate).ComponentQuotient := by
  let R := trimmed rot keep
  let Q := trimmedMate mate keep stable
  let small := eulerComponentSystem R Q
  let large := eulerComponentSystem rot mate
  let chooseActive (a : A) : {d // keep d} :=
    if live : keep a then ⟨a,live⟩ else (covers a).choose
  have atActive (a : {d // keep d}) : chooseActive a.val = a := by
    unfold chooseActive
    rw [dite_eq_left a.property]
  have sameSite (a : A) : rot.SameCycle a (chooseActive a).val := by
    unfold chooseActive
    split
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact (covers a).choose_spec
  have firstReturn := selectedReturn_firstReturn rot keep
  have route (first last : {d // keep d}) :
      rot.SameCycle first.val last.val ↔ R.SameCycle first last :=
    firstReturn.sameCycle_iff rot R Subtype.val Subtype.val_injective first last
  have lift (a b : {d // keep d}) (s : small.Step a b) : large.Connected a.val b.val := by
    rcases s with turn | pair
    · have cycle := (eqvGen_orbitStep_iff_sameCycle R a b).mp (Relation.EqvGen.rel _ _ turn)
      exact generatorConnected_of_sameCycle rot mate ((route a b).mpr cycle)
    · exact Relation.EqvGen.rel _ _ (Or.inr (congrArg Subtype.val pair))
  have project (a b : A) (s : large.Step a b) : small.Connected (chooseActive a) (chooseActive b) := by
    rcases s with turn | pair
    · have cycle := (eqvGen_orbitStep_iff_sameCycle rot a b).mp (Relation.EqvGen.rel _ _ turn)
      have together := (sameSite a).symm.trans (cycle.trans (sameSite b))
      exact generatorConnected_of_sameCycle R Q ((route _ _).mp together)
    · change mate a = b at pair
      subst b
      by_cases live : keep a
      · let first : {d // keep d} := ⟨a,live⟩
        have left := atActive first
        have right := atActive (Q first)
        change chooseActive a = first at left
        change chooseActive (mate a) = Q first at right
        rw [left,right]
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · rw [fixed a live]
        exact Relation.EqvGen.refl _
  refine
    { toFun := Quotient.lift (fun a : {d // keep d} => ⟦a.val⟧)
        (fun _ _ h => Quotient.sound (eqvGen_map_of_rel Subtype.val lift h))
      invFun := Quotient.lift (fun a : A => ⟦chooseActive a⟧)
        (fun _ _ h => Quotient.sound (eqvGen_map_of_rel chooseActive project h))
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    refine Quotient.inductionOn q (fun a => ?_)
    exact congrArg (Quotient.mk _) (atActive a)
  · intro q
    refine Quotient.inductionOn q (fun a => ?_)
    apply Quotient.sound
    exact generatorConnected_of_sameCycle rot mate (sameSite a).symm

include fixed in
/-- The component counts agree after compressing the retained
rotation and retaining the actual pairing on the same support. -/
theorem selectedReturn_componentCount (covers : ∀ d, ∃ a : {d // keep d}, rot.SameCycle d a.val) :
    (eulerComponentSystem (trimmed rot keep) (trimmedMate mate keep stable)).componentCount =
      (eulerComponentSystem rot mate).componentCount :=
  Nat.card_congr (selectedReturnComponentEquiv rot mate keep stable fixed covers)

end SymPlGH.Source.Permutation
