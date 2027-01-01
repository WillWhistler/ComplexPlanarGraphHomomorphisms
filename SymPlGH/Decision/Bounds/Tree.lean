module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Order.Monoid.OrderDual
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# The tree of leading monomials is finite

See Lemma 43.8. Consider finite lists of
exponent vectors in `ℕ^k` in which no earlier vector is coordinatewise at most
a later one, and whose `j`-th vector has coordinate sum at most `B j`. These
lists form a finitely branching tree. It has finite height
(`exists_no_valid_list`): an infinite branch would be an infinite sequence with
no increasing pair, against Dickson's lemma (`Pi.wellQuasiOrderedLE`), and an
infinite finitely branching tree has an infinite branch (König's lemma, here
`nonempty_sections_of_finite_inverse_system`). `treeHeight` is the first empty
level, the `b` of Lemma 43.8.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounds

open CategoryTheory

variable (k : ℕ) (B : ℕ → ℕ)

/-- A list of `ℓ` exponent vectors with no increasing pair and the degree bounds. -/
def ValidList (ℓ : ℕ) : Type :=
  {v : Fin ℓ → Fin k → ℕ // (∀ i j : Fin ℓ, i < j → ¬ v i ≤ v j) ∧ ∀ j, ∑ c, v j c ≤ B j}

instance (ℓ : ℕ) : Finite (ValidList k B ℓ) := by
  refine Finite.of_injective (β := ∀ j : Fin ℓ, Fin k → Fin (B j + 1))
    (fun v j c => ⟨v.1 j c, Nat.lt_succ_of_le ((Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (v.2.2 j))⟩) ?_
  intro v w h
  apply Subtype.ext
  funext j c
  exact congrArg Fin.val (congrFun (congrFun h j) c)

/-- Truncation of a valid list. -/
def ValidList.restrict {ℓ ℓ' : ℕ} (h : ℓ' ≤ ℓ) (v : ValidList k B ℓ) : ValidList k B ℓ' :=
  ⟨fun j => v.1 (Fin.castLE h j),
    fun i j hij => v.2.1 _ _ (by simp only [Fin.lt_def, Fin.val_castLE] at hij ⊢; exact hij),
    fun j => by simpa using v.2.2 (Fin.castLE h j)⟩

/-- The inverse system of levels. -/
def levels : ℕᵒᵖ ⥤ Type where
  obj ℓ := ValidList k B ℓ.unop
  map f := TypeCat.ofHom fun v => ValidList.restrict k B (leOfHom f.unop) v
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Finite height** (Lemma 43.8): some level of the tree is empty. -/
theorem exists_no_valid_list : ∃ b, IsEmpty (ValidList k B b) := by
  by_contra! h
  have hne : ∀ ℓ : ℕᵒᵖ, Nonempty ((levels k B).obj ℓ) := fun ℓ => h ℓ.unop
  have hfin : ∀ ℓ : ℕᵒᵖ, Finite ((levels k B).obj ℓ) := fun ℓ =>
    inferInstanceAs (Finite (ValidList k B ℓ.unop))
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system (levels k B)
  -- the infinite branch
  let w : ℕ → Fin k → ℕ := fun i => (s (Opposite.op (i + 1))).1 (Fin.last i)
  have coh : ∀ {ℓ ℓ' : ℕ} (hl : ℓ' ≤ ℓ) (j : Fin ℓ'),
      (s (Opposite.op ℓ)).1 (Fin.castLE hl j) = (s (Opposite.op ℓ')).1 j := by
    intro ℓ ℓ' hl j
    have := hs (homOfLE hl).op
    rw [← this]
    rfl
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := Fin k → ℕ)) w
  have hi : w i = (s (Opposite.op (j + 1))).1 (⟨i, by omega⟩ : Fin (j + 1)) := by
    have := coh (show i + 1 ≤ j + 1 by omega) (Fin.last i)
    exact this.symm
  have bad := (s (Opposite.op (j + 1))).2.1 (⟨i, by omega⟩ : Fin (j + 1)) (Fin.last j)
    (by simp [Fin.lt_def, hij])
  exact bad (hi ▸ hle)

/-- The height `b`: the first empty level. -/
def treeHeight : ℕ := by
  classical
  exact Nat.find (exists_no_valid_list k B)

/-- There is no valid list of exponent vectors of length `treeHeight k B`: the tree of leading
    monomials has height below `treeHeight k B`. See Lemma 43.8. -/
theorem treeHeight_spec : IsEmpty (ValidList k B (treeHeight k B)) := by
  classical
  unfold treeHeight
  convert Nat.find_spec (exists_no_valid_list k B)

/-- Every valid list is shorter than the height. -/
theorem length_lt_treeHeight {ℓ : ℕ} (v : ValidList k B ℓ) : ℓ < treeHeight k B := by
  by_contra h
  exact (treeHeight_spec k B).false (ValidList.restrict k B (not_lt.1 h) v)

end SymPlGH.Decision.Bounds
