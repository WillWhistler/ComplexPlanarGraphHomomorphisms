module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradTab
public import SymPlGH.Decision.Compile.Bal.OddCol.ProgBound

/-!
# The membership maps of the grading part

Lemma 43.2 with Theorem 45.2, completeness direction. The memberships of the grading part read maps between
words of the shape in the balanced data with outer letters (`MemMap`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

/-! ### Concatenated blocks -/

/-- In a flat map, the entries of the image of entry `i` start after the images of the first `i`
    entries. -/
theorem getD_flatMap_take {α β : Type*} (f : α → List β) (d : β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (j : ℕ), j < (f l[i]).length →
      (l.flatMap f).getD (((l.take i).flatMap f).length + j) d = (f l[i]).getD j d
  | [], _, hi, _, _ => absurd hi (by simp)
  | a :: l, 0, _, j, hj => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, List.flatMap_cons]
    exact List.getD_append (f a) _ _ _ hj
  | a :: l, i + 1, hi, j, hj => by
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
    exact getD_flatMap_take f d l i (by simpa using hi) j hj

/-- The images of the first `i` entries and the image of entry `i` fit in the flat map. -/
theorem length_flatMap_take_add {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      ((l.take i).flatMap f).length + (f l[i]).length ≤ (l.flatMap f).length
  | [], _, hi => absurd hi (by simp)
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, hi => by
    simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.getElem_cons_succ]
    have := length_flatMap_take_add f l i (by simpa using hi)
    omega

/-! ### Membership maps -/

section Wit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

variable (G R D z O) in
/-- **A membership map**: a map between words of the shape in the balanced data with outer letters. -/
abbrev MemMap : Type :=
  Σ X Y : Word (Bool ⊕ κ), real (gl (extR G R D z O) (extD G R D z O)) X ⟶ real (gl (extR G R D z O) (extD G R D z O)) Y

end Wit

end SymPlGH.Decision.Compile.Bal.OddCol
