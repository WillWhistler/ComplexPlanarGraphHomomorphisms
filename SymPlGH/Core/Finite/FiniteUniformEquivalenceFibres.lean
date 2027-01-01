module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Numbering finite uniform equivalence fibres

If every fibre of a finite quotient has the same cardinality, the
original finite type is equivalent to a quotient class paired with a
numbered fibre coordinate. A support-cardinality condition on the
equivalence relation supplies the quotient-fibre cardinality premise.
-/

@[expose] public section

open scoped Classical BigOperators

namespace SymPlGH.Core

/-- Number each equivalence class by `Fin n` when every class has
cardinality `n`. -/
noncomputable def uniformQuotientIndexEquiv
    {Y : Type*} [Fintype Y] (S : Setoid Y) (n : ℕ)
    (hcard : ∀ c : Quotient S,
      Fintype.card {y : Y // Quotient.mk S y = c} = n) :
    Y ≃ Quotient S × Fin n := by
  classical
  exact (Equiv.sigmaFiberEquiv (Quotient.mk S)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun c =>
      Fintype.equivOfCardEq (by simpa using hcard c)))

/-- The quotient coordinate of the uniform-fibre numbering is the
original equivalence class. -/
theorem uniformQuotientIndexEquiv_fst
    {Y : Type*} [Fintype Y] (S : Setoid Y) (n : ℕ)
    (hcard : ∀ c : Quotient S,
      Fintype.card {y : Y // Quotient.mk S y = c} = n)
    (y : Y) :
    (uniformQuotientIndexEquiv S n hcard y).1 = Quotient.mk S y := by
  rfl

/-- A function constant on equivalence classes sums over the quotient
with one factor for the common fibre size. -/
theorem sum_uniformQuotient
    {Y K : Type*} [Fintype Y] [CommSemiring K]
    (S : Setoid Y) (n : ℕ)
    (hcard : ∀ c : Quotient S,
      Fintype.card {y : Y // Quotient.mk S y = c} = n)
    (f : Quotient S → K) :
    (∑ y : Y, f (Quotient.mk S y)) =
      (n : K) * ∑ c : Quotient S, f c := by
  classical
  let e := uniformQuotientIndexEquiv S n hcard
  calc
    _ = ∑ p : Quotient S × Fin n, f p.1 := by
      apply Fintype.sum_equiv e
      intro y
      simp [e, uniformQuotientIndexEquiv_fst]
    _ = ∑ c : Quotient S, ∑ _ : Fin n, f c := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]

/-- The total cardinality is the number of classes times their common
size. -/
theorem uniformQuotient_card_mul
    {Y : Type*} [Fintype Y] (S : Setoid Y) (n : ℕ)
    (hcard : ∀ c : Quotient S,
      Fintype.card {y : Y // Quotient.mk S y = c} = n) :
    Fintype.card (Quotient S) * n = Fintype.card Y := by
  classical
  simpa [Fintype.card_prod] using
    (Fintype.card_congr (uniformQuotientIndexEquiv S n hcard)).symm

end SymPlGH.Core
