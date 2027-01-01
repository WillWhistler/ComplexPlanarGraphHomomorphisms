module

public import SymPlGH.Decision.Bounds.Tree
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Strict decreases of a family of sets witnessed by polynomials of bounded degree

Lemma 43.8: some real or imaginary part of that equation is a polynomial of degree at most `m_{a+1}` in `2n²`
real coordinates that vanishes on `G_{m_{a+1}}` and is nonzero at that unitary. At each such increase this
polynomial is chosen and reduced against the previously retained polynomials in graded lexicographic order;
the leading exponent vectors, in their order of selection, have no earlier member coordinatewise at most a
later member.

Let `S` be a decreasing family of sets of real points in `K` coordinates, and let `a₁ < a₂ < …` be indices at
each of which some polynomial (complex coefficients, real variables) of total degree at most `bnd j` (for the
`j`-th index, from one) vanishes on `S (aⱼ + 1)` and not at some point of `S aⱼ`. Reducing each witness by the
earlier retained polynomials (`MonomialOrder.div` for `degLex`) gives polynomials whose leading exponents form
a valid list of the tree of leading monomials (`Bounds.treeHeight`), so there are fewer such indices than
`Bounds.treeHeight K (j ↦ bnd (j + 1))` (`length_lt_treeHeight_of_witnesses`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open MvPolynomial MonomialOrder

variable {K : ℕ}

/-- Evaluation of a polynomial with complex coefficients at a real point. -/
def evalR (x : Fin K → ℝ) : MvPolynomial (Fin K) ℂ →+* ℂ := MvPolynomial.eval fun v => (x v : ℂ)

/-- Monomials ordered by degree-lexicographic order have ordered total degrees. -/
theorem degree_le_of_degLex_le {a b : Fin K →₀ ℕ} (h : a ≼[degLex] b) : a.degree ≤ b.degree := by
  rw [degLex_le_iff, Finsupp.DegLex.le_iff] at h
  simp only [ofDegLex_toDegLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-- The degree of the leading monomial of a polynomial is at most its total degree. -/
theorem degree_degLex_le_totalDegree (f : MvPolynomial (Fin K) ℂ) :
    ((degLex : MonomialOrder (Fin K)).degree f).degree ≤ f.totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · exact le_totalDegree ((degLex : MonomialOrder (Fin K)).degree_mem_support hf)

/-- The data retained after `J` witnesses. -/
structure Retained (S : ℕ → Set (Fin K → ℝ)) (bnd : ℕ → ℕ) (as : List ℕ) where
  /-- The retained polynomials. -/
  Q : List (MvPolynomial (Fin K) ℂ)
  length_eq : Q.length = as.length
  vanish : ∀ j (hj : j < Q.length), ∀ x ∈ S (as[j]'(length_eq ▸ hj) + 1), evalR x (Q[j]) = 0
  nonzero : ∀ j (hj : j < Q.length), Q[j] ≠ 0
  good : ∀ j (hj : j < Q.length), ((degLex : MonomialOrder (Fin K)).degree Q[j]).degree ≤ bnd (j + 1) ∧
    ∀ i (hi : i < j), ¬ (degLex : MonomialOrder (Fin K)).degree (Q[i]'(hi.trans hj)) ≤
      (degLex : MonomialOrder (Fin K)).degree Q[j]

/-- For a decreasing family of real sets cut out by bounded-degree polynomials, a strictly
    increasing list of strict decreases yields a retained list of leading monomials. -/
theorem exists_retained (S : ℕ → Set (Fin K → ℝ)) (hS : Antitone S) (bnd : ℕ → ℕ) :
    ∀ (as : List ℕ), as.Pairwise (· < ·) →
      (∀ j (hj : j < as.length), ∃ P : MvPolynomial (Fin K) ℂ, P.totalDegree ≤ bnd (j + 1) ∧
        (∀ x ∈ S (as[j] + 1), evalR x P = 0) ∧ ∃ x ∈ S as[j], evalR x P ≠ 0) →
      Nonempty (Retained S bnd as) := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro _ _; exact ⟨⟨[], rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  | append_singleton as a ih =>
    intro hsort hP
    rw [List.pairwise_append] at hsort
    have hsort' : as.Pairwise (· < ·) := hsort.1
    have hlt : ∀ b ∈ as, b < a := fun b hb => hsort.2.2 b hb a (List.mem_singleton_self a)
    obtain ⟨R⟩ := ih hsort' fun j hj => by
      obtain ⟨P, h1, h2, h3⟩ := hP j (by simp; omega)
      refine ⟨P, h1, ?_, ?_⟩
      · simpa [List.getElem_append_left hj] using h2
      · simpa [List.getElem_append_left hj] using h3
    obtain ⟨P, hdeg, hvan, x, hx, hPx⟩ := hP as.length (by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hvan hx
    -- divide `P` by the retained polynomials
    let b : Fin R.Q.length → MvPolynomial (Fin K) ℂ := fun i => R.Q[i]
    have hb : ∀ i, IsUnit ((degLex : MonomialOrder (Fin K)).leadingCoeff (b i)) := fun i =>
      isUnit_iff_ne_zero.2 (by
        rw [Ne, MonomialOrder.leadingCoeff_eq_zero_iff]; exact R.nonzero i.1 i.2)
    obtain ⟨g, r, hfr, hdegr, hsupp⟩ := (degLex : MonomialOrder (Fin K)).div hb P
    -- every retained polynomial vanishes on `S a`
    have hQa : ∀ i : Fin R.Q.length, ∀ y ∈ S a, evalR y (b i) = 0 := fun i y hy => by
      have hi : i.1 < as.length := R.length_eq ▸ i.2
      exact R.vanish i.1 i.2 y (hS (Nat.succ_le_of_lt (hlt _ (List.getElem_mem hi))) hy)
    have hsum : ∀ y ∈ S a, evalR y (Finsupp.linearCombination _ b g) = 0 := fun y hy => by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_eq_mul, map_mul, hQa i y hy, mul_zero]
    have hr_eq : r = P - Finsupp.linearCombination _ b g := by rw [hfr]; ring
    have hrx : evalR x r ≠ 0 := by rw [hr_eq, map_sub, hsum x hx, sub_zero]; exact hPx
    have hr0 : r ≠ 0 := fun h => hrx (by rw [h, map_zero])
    have hrvan : ∀ y ∈ S (a + 1), evalR y r = 0 := fun y hy => by
      rw [hr_eq, map_sub, hvan y hy, hsum y (hS (Nat.le_succ a) hy), sub_zero]
    -- the degree of `r` is at most that of `P`
    have hdr : (degLex : MonomialOrder (Fin K)).degree r ≼[degLex] (degLex : MonomialOrder (Fin K)).degree P := by
      rw [hr_eq]
      refine (degree_sub_le).trans (max_le le_rfl ?_)
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine (degree_sum_le).trans (Finset.sup_le fun i _ => ?_)
      rw [smul_eq_mul, mul_comm]
      exact hdegr i
    refine ⟨⟨R.Q ++ [r], by simp [R.length_eq], ?_, ?_, ?_⟩⟩
    · intro j hj y hy
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hj) with hj' | rfl
      · rw [List.getElem_append_left hj']
        have hja : j < as.length := R.length_eq ▸ hj'
        exact R.vanish j hj' y (by simpa [List.getElem_append_left hja] using hy)
      · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        simp only [R.length_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hy
        exact hrvan y hy
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hj) with hj' | rfl
      · rw [List.getElem_append_left hj']; exact R.nonzero j hj'
      · simpa using hr0
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hj) with hj' | rfl
      · rw [List.getElem_append_left hj']
        obtain ⟨g1, g2⟩ := R.good j hj'
        refine ⟨g1, fun i hi => ?_⟩
        rw [List.getElem_append_left (hi.trans hj')]
        exact g2 i hi
      · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        refine ⟨?_, fun i hi => ?_⟩
        · rw [R.length_eq]
          exact (degree_le_of_degLex_le hdr).trans ((degree_degLex_le_totalDegree P).trans hdeg)
        · rw [List.getElem_append_left hi]
          intro hle
          exact hsupp _ ((degLex : MonomialOrder (Fin K)).degree_mem_support hr0) ⟨i, hi⟩ hle

/-- **Fewer witnessed strict decreases than the height of the tree** (Lemma 43.8). -/
theorem length_lt_treeHeight_of_witnesses (S : ℕ → Set (Fin K → ℝ)) (hS : Antitone S) (bnd : ℕ → ℕ)
    (as : List ℕ) (hsort : as.Pairwise (· < ·))
    (hP : ∀ j (hj : j < as.length), ∃ P : MvPolynomial (Fin K) ℂ, P.totalDegree ≤ bnd (j + 1) ∧
      (∀ x ∈ S (as[j] + 1), evalR x P = 0) ∧ ∃ x ∈ S as[j], evalR x P ≠ 0) :
    as.length < SymPlGH.Decision.Bounds.treeHeight K (fun j => bnd (j + 1)) := by
  obtain ⟨R⟩ := exists_retained S hS bnd as hsort hP
  rw [← R.length_eq]
  refine SymPlGH.Decision.Bounds.length_lt_treeHeight K _
    ⟨fun j c => (degLex : MonomialOrder (Fin K)).degree R.Q[j] c, fun i j hij hle => ?_, fun j => ?_⟩
  · exact (R.good j.1 j.2).2 i.1 hij (fun c => hle c)
  · rw [← Finsupp.degree_eq_sum]
    exact (R.good j.1 j.2).1

end SymPlGH.Decision.Bounded
