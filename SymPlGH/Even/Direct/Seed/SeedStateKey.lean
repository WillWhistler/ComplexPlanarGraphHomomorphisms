module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Basic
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The key of the marks of a site

Lemmas 14.3 and 14.13: the vertex state of a site is the
product of its field marks, scaled so that its nonzero values have modulus one. The fields of
an even datum take the value `0` or a root of unity of a fixed order `T`, so the product of the
marks depends only on the number of occurrences of each field, read as `0` or as a residue in
`{1, …, T}` (`markClass`). The list of these classes (`markKey`) is a finite datum; the normalized
state of a site and its recorded scalar are functions of it and of the grade of the site.

* `pow_markClass`: `z ^ c = z ^ markClass T c` for `z = 0` or `z ^ T = 1`;
* `prod_marks_eq_of_markKey`: two lists of marks with the same key have the same product.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open scoped BigOperators

/-- The class of a number of occurrences: `0`, or the residue in `{1, …, T}`. -/
def markClass (T c : ℕ) : ℕ := if c = 0 then 0 else (c - 1) % T + 1

/-- The key of a list of marks among `L` fields: the class of the number of occurrences of each
field. -/
def markKey (T L : ℕ) (marks : List ℕ) : List ℕ := (List.range L).map fun k => markClass T (marks.count k)

/-- The mark class is at most `T`. -/
theorem markClass_le (T c : ℕ) (hT : 0 < T) : markClass T c ≤ T := by
  unfold markClass
  split_ifs
  · omega
  · have := Nat.mod_lt (c - 1) hT
    omega

/-- **A power of `0` or of a root of unity of order dividing `T`** depends only on the class of
the exponent. -/
theorem pow_markClass {K : Type} [MonoidWithZero K] [NoZeroDivisors K] (T : ℕ) (z : K)
    (hz : z = 0 ∨ z ^ T = 1) (c : ℕ) : z ^ c = z ^ markClass T c := by
  unfold markClass
  split_ifs with hc
  · rw [hc]
  · rcases hz with rfl | hz
    · rw [zero_pow hc,zero_pow (by omega)]
    · have split : c = T * ((c - 1) / T) + ((c - 1) % T + 1) := by
        have := Nat.div_add_mod (c - 1) T
        omega
      conv_lhs => rw [split,pow_add,pow_mul,hz,one_pow,one_mul]

/-- The product of the marks as a product over the fields. -/
theorem prod_marks_eq_range {M : Type} [CommMonoid M] (L : ℕ) (marks : List ℕ) (bound : ∀ k ∈ marks, k < L)
    (g : ℕ → M) : (marks.map g).prod = ∏ k ∈ Finset.range L, g k ^ marks.count k := by
  rw [Finset.prod_list_map_count]
  refine Finset.prod_subset (fun k hk => Finset.mem_range.mpr (bound k (List.mem_toFinset.mp hk))) ?_
  intro k _ hk
  rw [List.count_eq_zero_of_not_mem (fun h => hk (List.mem_toFinset.mpr h)),pow_zero]

/-- **Two lists of marks with the same key have the same product** of field values, when every
field value is `0` or a root of unity of order dividing `T`. -/
theorem prod_marks_eq_of_markKey {K : Type} [CommMonoidWithZero K] [NoZeroDivisors K] (T L : ℕ)
    (g : ℕ → K) (roots : ∀ k < L, g k = 0 ∨ g k ^ T = 1) (marks marks' : List ℕ)
    (bound : ∀ k ∈ marks, k < L) (bound' : ∀ k ∈ marks', k < L)
    (key : markKey T L marks = markKey T L marks') : (marks.map g).prod = (marks'.map g).prod := by
  rw [prod_marks_eq_range L marks bound,prod_marks_eq_range L marks' bound']
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have e : markClass T (marks.count k) = markClass T (marks'.count k) := by
    have := congrArg (fun l : List ℕ => l[k]?) key
    simpa [markKey,hk'] using this
  rw [pow_markClass T _ (roots k hk') (marks.count k),pow_markClass T _ (roots k hk') (marks'.count k),e]

end SymPlGH.Record.Direct
