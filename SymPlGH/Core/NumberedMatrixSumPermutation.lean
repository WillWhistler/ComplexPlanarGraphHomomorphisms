module

public import SymPlGH.Core.NumberedMatrixSumCategory

/-!
# Reindexing numbered matrix sums

A bijection of summand addresses and one component morphism at each
address give a matrix supported on that bijection. Composition
selects its unique matching summand. Component isomorphisms therefore
give an isomorphism of the finite sums.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NumberedMatrixSum

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Preadditive C]

/-- The morphism with one allowed block per input summand, along the
specified permutation of addresses. -/
def reindexMap {X Y : NumberedMatrixSum C} (e : Fin X.size ≃ Fin Y.size)
    (f : ∀ i, X.summand i ⟶ Y.summand (e i)) : X ⟶ Y :=
  ofEntries fun i j =>
    if h : e i = j then f i ≫ eqToHom (congrArg Y.summand h) else 0

/-- The reindexing map along `e` has the component `f i` at entry `(i, e i)`. -/
@[simp]
theorem entry_reindexMap {X Y : NumberedMatrixSum C} (e : Fin X.size ≃ Fin Y.size)
    (f : ∀ i, X.summand i ⟶ Y.summand (e i)) (i : Fin X.size) :
    entry (reindexMap e f) i (e i) = f i := by
  rw [reindexMap, entry_ofEntries, dite_eq_left rfl, eqToHom_refl, Category.comp_id]

/-- The entries of a reindexing map off the permutation vanish. -/
theorem entry_reindexMap_of_ne {X Y : NumberedMatrixSum C} (e : Fin X.size ≃ Fin Y.size)
    (f : ∀ i, X.summand i ⟶ Y.summand (e i)) (i : Fin X.size) (j : Fin Y.size)
    (h : e i ≠ j) : entry (reindexMap e f) i j = 0 := by
  rw [reindexMap, entry_ofEntries, dite_eq_right h]

/-- Entry `(i, k)` of the reindexing map along `e` followed by `g` is `f i` followed by entry `(e
    i, k)` of `g`. -/
theorem entry_reindexMap_comp {X Y Z : NumberedMatrixSum C} (e : Fin X.size ≃ Fin Y.size)
    (f : ∀ i, X.summand i ⟶ Y.summand (e i)) (g : Y ⟶ Z) (i : Fin X.size) (k : Fin Z.size) :
    entry (reindexMap e f ≫ g) i k = f i ≫ entry g (e i) k := by
  rw [entry_comp, Finset.sum_eq_single (e i)]
  · rw [entry_reindexMap]
  · intro j _ distinct
    rw [entry_reindexMap_of_ne e f i j distinct.symm, zero_comp]
  · simp

/-- Reindexing maps compose. -/
@[simp]
theorem reindexMap_comp {X Y Z : NumberedMatrixSum C}
    (e : Fin X.size ≃ Fin Y.size) (d : Fin Y.size ≃ Fin Z.size)
    (f : ∀ i, X.summand i ⟶ Y.summand (e i))
    (g : ∀ j, Y.summand j ⟶ Z.summand (d j)) :
    reindexMap e f ≫ reindexMap d g =
      reindexMap (e.trans d) (fun i => f i ≫ g (e i)) := by
  apply hom_ext
  intro i k
  rw [entry_reindexMap_comp]
  by_cases equal : d (e i) = k
  · subst k
    rw [entry_reindexMap]
    exact (entry_reindexMap (e.trans d) (fun i => f i ≫ g (e i)) i).symm
  · rw [entry_reindexMap_of_ne d g _ _ equal, comp_zero]
    exact (entry_reindexMap_of_ne (e.trans d) (fun i => f i ≫ g (e i)) i k equal).symm

/-- Reindexing by the identity with identity blocks is the identity. -/
@[simp]
theorem reindexMap_refl (X : NumberedMatrixSum C) :
    reindexMap (Equiv.refl (Fin X.size)) (fun i => 𝟙 (X.summand i)) = 𝟙 X := by
  apply hom_ext
  intro i j
  by_cases equal : i = j
  · subst j
    exact (entry_reindexMap (Equiv.refl (Fin X.size)) (fun i => 𝟙 (X.summand i)) i).trans
      (entry_id_self X i).symm
  · exact (entry_reindexMap_of_ne (Equiv.refl (Fin X.size))
      (fun i => 𝟙 (X.summand i)) i j equal).trans (entry_id_of_ne X equal).symm

end SymPlGH.NumberedMatrixSum
