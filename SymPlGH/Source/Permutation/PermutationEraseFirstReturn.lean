module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbeddingComposition
public import SymPlGH.Source.Substitution.PermutationSplice

/-!
# Bypass deletion is exact first return

Deleting one point skips at most one step. Successive deletions
compose through the literal nested carrier and its flat numbering.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {A B C : Type*}

/-- Renumber the retained index without changing its ambient route. -/
theorem FirstReturnOnEmbedding.relabel_index
    {ambient : Perm A} {returned : Perm B} {embed : B → A}
    (read : FirstReturnOnEmbedding ambient returned embed)
    (index : C ≃ B) (next : Perm C) (commute : ∀ c, index (next c) = returned (index c)) :
    FirstReturnOnEmbedding ambient next (embed ∘ index) := by
  intro c
  obtain ⟨length,positive,finish,skip⟩ := read (index c)
  refine ⟨length,positive,?_,?_⟩
  · change _ = embed (index (next c))
    rwa [commute]
  · intro step stepPositive shorter other
    exact skip step stepPositive shorter (index other)

/-- Point erasure is first return to the exact one-point complement. -/
theorem erasePoint_firstReturn [DecidableEq A] (rotation : Perm A) (d : A) :
    FirstReturnOnEmbedding rotation (erasePoint rotation d) Subtype.val := by
  intro point
  by_cases hit : rotation point.val = d
  · refine ⟨2,by decide,?_,?_⟩
    · rw [pow_two,Equiv.Perm.mul_apply,hit,erasePoint_apply_val,ite_eq_left hit]
    · intro k positive early other equal
      have one : k = 1 := by omega
      rw [one,pow_one,hit] at equal
      exact other.prop equal.symm
  · refine ⟨1,by decide,?_,?_⟩
    · rw [pow_one,erasePoint_apply_val,ite_eq_right hit]
    · intro k positive early
      omega

/-- Flat two-point erasure is first return on the literal common complement. -/
theorem erasePair_firstReturn [DecidableEq A] (rotation : Perm A) (a b : A) (different : a ≠ b) :
    FirstReturnOnEmbedding rotation (erasePair rotation a b different) Subtype.val := by
  let map := nestedPairSurvivorEquiv different
  have route := FirstReturnOnEmbedding.trans rotation (erasePoint rotation a)
    (erasePairNested rotation a b different) Subtype.val Subtype.val Subtype.val_injective
    (erasePoint_firstReturn rotation a) (erasePoint_firstReturn (erasePoint rotation a) (secondAfterFirst different))
  have relabel := route.relabel_index map.symm (erasePair rotation a b different) (fun z => by
    change map.symm (map (erasePairNested rotation a b different (map.symm z))) = _
    rw [Equiv.symm_apply_apply])
  exact relabel

/-- The local transposition on an exact retained pair agrees with
its original-address transposition. -/
theorem embedded_swap [DecidableEq A] [DecidableEq B]
    (embed : B → A) (injective : Function.Injective embed) (a b x : B) :
    swap (embed a) (embed b) (embed x) = embed (swap a b x) := by
  by_cases first : x = a
  · subst x
    simp
  by_cases last : x = b
  · subst x
    simp
  rw [swap_apply_of_ne_of_ne first last,swap_apply_of_ne_of_ne (injective.ne first) (injective.ne last)]

end SymPlGH.Source.Permutation
