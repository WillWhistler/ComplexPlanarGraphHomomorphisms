module

public import SymPlGH.Core.MalTsevCoPrefixTransport
public import Mathlib.Data.List.OfFn
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# Common prefixes of lexicographically least Mal'tsev witnesses

The shared Mal'tsev operation transports either least row to the
other coordinate fibre with its earlier prefix intact. Leastness
in both fibres forces the two prefixes to agree.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH.Core

variable {D : Type} {n : ℕ}

private theorem listLex_firstDifference (rank : D → ℕ) {first second : List D}
    (ordered : List.Lex (fun x y => rank x < rank y) first second) (sameLength : first.length = second.length) :
    ∃ (i : ℕ) (hi : i < first.length) (hj : i < second.length), rank first[i] < rank second[i] ∧
      ∀ j (before : j < i), first[j]'(by omega) = second[j]'(by omega) := by
  induction ordered with
  | nil => simp at sameLength
  | rel less => exact ⟨0, by simp, by simp, less, by omega⟩
  | @cons a left right _ ih =>
      obtain ⟨i, hi, hj, less, earlier⟩ := ih (by simpa using sameLength)
      refine ⟨i + 1, by simp; omega, by simp; omega, ?_, ?_⟩
      · simpa using less
      · intro j before
        cases j with
        | zero => rfl
        | succ j => exact earlier j (by omega)

private theorem tupleLex_firstDifference (rank : D → ℕ) (first second : Fin n → D)
    (ordered : List.Lex (fun x y => rank x < rank y) (List.ofFn first) (List.ofFn second)) :
    ∃ i : Fin n, rank (first i) < rank (second i) ∧ ∀ j : Fin n, j < i → first j = second j := by
  obtain ⟨i, hi, hj, less, earlier⟩ := listLex_firstDifference rank ordered (by simp)
  let index : Fin n := ⟨i, by simpa using hi⟩
  refine ⟨index, by simpa [index] using less, ?_⟩
  intro j before
  simpa using earlier j.val (show j.val < i from before)

private theorem earlierRank_of_prefixDisagreement (rank : D → ℕ) (index : Fin n)
    (first reference compared : Fin n → D)
    (agreesReference : ∀ j : Fin n, j < index → compared j = reference j)
    (ordered : List.ofFn first = List.ofFn compared ∨
      List.Lex (fun x y => rank x < rank y) (List.ofFn first) (List.ofFn compared))
    (disagree : ∃ j : Fin n, j < index ∧ first j ≠ reference j) :
    ∃ i : Fin n, i < index ∧ rank (first i) < rank (reference i) ∧
      ∀ j : Fin n, j < i → first j = reference j := by
  obtain ⟨j, before, different⟩ := disagree
  rcases ordered with equal | ordered
  · exact (different ((congrFun (List.ofFn_injective equal) j).trans (agreesReference j before))).elim
  · obtain ⟨i, less, agrees⟩ := tupleLex_firstDifference rank first compared ordered
    have earlier : i < index := by
      by_contra! later
      exact different ((agrees j (lt_of_lt_of_le before later)).trans (agreesReference j before))
    refine ⟨i, earlier, ?_, ?_⟩
    · rwa [agreesReference i earlier] at less
    · intro k hk
      exact (agrees k hk).trans (agreesReference k (lt_trans hk earlier))

/-- A common-prefix pair forces the least related row in each fibre to
have the same earlier prefix. The rank gives the supplied alphabet order. -/
theorem lexLeast_commonPrefix (rank : D → ℕ) (operation : D → D → D → D)
    (malTsev : SymPlGH.IsMalTsev operation) (relation : (Fin n → D) → Prop)
    (preserves : SymPlGH.PreservesRelation operation relation)
    (index : Fin n) {a b : D} (connected : CoPrefixAt relation index a b) (first second : Fin n → D)
    (firstRelated : relation first) (secondRelated : relation second) (firstValue : first index = a)
    (secondValue : second index = b)
    (firstLeast : ∀ other, relation other → other index = a → List.ofFn first = List.ofFn other ∨
      List.Lex (fun x y => rank x < rank y) (List.ofFn first) (List.ofFn other))
    (secondLeast : ∀ other, relation other → other index = b → List.ofFn second = List.ofFn other ∨
      List.Lex (fun x y => rank x < rank y) (List.ofFn second) (List.ofFn other)) :
    ∀ j : Fin n, j < index → first j = second j := by
  intro j before
  by_contra different
  obtain ⟨intoSecond, relatedSecond, valueSecond, prefixFirst⟩ :=
    coPrefixAt_transport operation malTsev relation preserves index a b first firstRelated firstValue connected
  obtain ⟨intoFirst, relatedFirst, valueFirst, prefixSecond⟩ :=
    coPrefixAt_transport operation malTsev relation preserves index b a second secondRelated secondValue
      (coPrefixAt_symm connected)
  obtain ⟨i, _, firstSmaller, commonFirst⟩ := earlierRank_of_prefixDisagreement rank index first second intoFirst
    prefixSecond (firstLeast intoFirst relatedFirst valueFirst) ⟨j, before, different⟩
  obtain ⟨k, _, secondSmaller, commonSecond⟩ := earlierRank_of_prefixDisagreement rank index second first intoSecond
    prefixFirst (secondLeast intoSecond relatedSecond valueSecond) ⟨j, before, Ne.symm different⟩
  rcases lt_trichotomy i k with less | rfl | more
  · rw [commonSecond i less] at firstSmaller
    exact (Nat.lt_irrefl _ firstSmaller)
  · exact Nat.lt_asymm firstSmaller secondSmaller
  · rw [commonFirst k more] at secondSmaller
    exact (Nat.lt_irrefl _ secondSmaller)

end SymPlGH.Record
