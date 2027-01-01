module

public import SymPlGH.Problem.Ising.IsingSpinSiteExpansion
public import SymPlGH.Problem.Ising.IsingSpinInsertionIdentity
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Lemmas 5.3 and 5.4 for every graph

The graph `G` is a multigraph `MultiGraph V E` with finitely many vertices and
edges, loops and parallel edges allowed, and no drawing: planarity plays no
part in either lemma. The signed Ising sum `I(G, S; (κ_e))` is
`siteInsertedIsingSum G κ S`; the Ising sum without signs is the case
`S = ∅`.

* Lemma 5.3 (signs moved to edges): if `E₀` is an `S`-join of `G`, then
  `I(G, S; κ)` is the Ising sum without signs with the coupling `-κ` on the
  edges of `E₀` and `κ` on the other edges; if `G` has no `S`-join, then
  `I(G, S; κ) = 0`.
* Lemma 5.4 (two couplings): the Ising sum without signs with the coupling `y`
  on `E₀` and `x` on the other edges is a polynomial `P(x, y)` of degree at most
  `|E ∖ E₀|` in `x` and at most `|E₀|` in `y`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- The two-state spin `+1` or `-1` of a colour. -/
private def spinSign {K : Type} [Field K] (c : Fin 2) : K := if c = 0 then 1 else -1

private theorem spinSign_sq {K : Type} [Field K] (c : Fin 2) : (spinSign c : K) ^ 2 = 1 := by
  fin_cases c <;> simp [spinSign]

private theorem spinSign_pow_mod {K : Type} [Field K] (c : Fin 2) (n : ℕ) :
    (spinSign c : K) ^ n = spinSign c ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, spinSign_sq, one_pow, one_mul]

private theorem edge_factor_signed {K : Type} [Field K] (κ : K) (inE : Prop) [Decidable inE]
    (a b : Fin 2) :
    (if a = b then (1 : K) else if inE then -κ else κ) =
      (if inE then spinSign a * spinSign b else 1) * (if a = b then 1 else κ) := by
  by_cases h : inE <;> fin_cases a <;> fin_cases b <;> simp [h, spinSign]

/-- **Lemma 5.3 (signs moved to edges), for every graph.** Let `G` be a graph,
`S` a set of its vertices (`sites`) and `κ` a coupling. If `E₀` is an `S`-join of
`G`, then `I(G, S; κ)` is the Ising sum without signs in which the edges of `E₀`
have the coupling `-κ` and all other edges the coupling `κ`; and if `G` has no
`S`-join, then `I(G, S; κ) = 0`. -/
theorem siteInsertedIsingSum_signs_to_edges {V E K : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Field K] [CharZero K]
    (G : MultiGraph V E) (sites : V → Bool) (κ : K) :
    (∀ E₀ : Finset E, SiteBoundary G sites E₀ →
      siteInsertedIsingSum G (fun _ => κ) sites =
        siteInsertedIsingSum G (fun e => if e ∈ E₀ then -κ else κ) (fun _ => false)) ∧
    ((¬ ∃ E₀ : Finset E, SiteBoundary G sites E₀) →
      siteInsertedIsingSum G (fun _ => κ) sites = 0) := by
  refine ⟨fun E₀ hE₀ => ?_, fun hnone => siteInsertedIsingSum_zero_of_no_boundary _ _ sites hnone⟩
  unfold siteInsertedIsingSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∏ v, (spinSign (σ v) : K) ^ (if sites v = true then 1 else 0)) *
      (∏ e, if σ (G.src e) = σ (G.dst e) then (1 : K) else κ) =
    (∏ v, (spinSign (σ v) : K) ^ (if (false : Bool) = true then 1 else 0)) *
      (∏ e, if σ (G.src e) = σ (G.dst e) then (1 : K) else if e ∈ E₀ then -κ else κ)
  simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, Finset.prod_const_one, one_mul]
  rw [Finset.prod_congr rfl fun e _ => edge_factor_signed κ (e ∈ E₀) (σ (G.src e)) (σ (G.dst e)),
    Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    prod_spin_endpoints_any G.src G.dst E₀ (fun v => (spinSign (σ v) : K))]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hpar := hE₀ v
  rw [spinSign_pow_mod]
  conv_rhs => rw [spinSign_pow_mod]
  change Even (siteIncidenceDegree G E₀ v + if sites v = true then 1 else 0) at hpar
  unfold siteIncidenceDegree at hpar
  congr 1
  have h2 := Nat.even_iff.mp hpar
  cases hs : sites v <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> omega

/-- The number of edges of a set `F` whose ends have different spins. -/
def disagreeCount {V E : Type} [Fintype E] [DecidableEq E] (G : MultiGraph V E)
    (σ : V → Fin 2) (F : Finset E) : ℕ :=
  (F.filter fun e => σ (G.src e) ≠ σ (G.dst e)).card

/-- The polynomial `P(x, y)` of Lemma 5.4, in the variables `X 0 = x` and `X 1 = y`:
the sum over the spins of `x` to the number of disagreeing edges outside `E₀`
times `y` to the number of disagreeing edges in `E₀`. -/
def twoCouplingPolynomial {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Field K] (G : MultiGraph V E) (E₀ : Finset E) : MvPolynomial (Fin 2) K :=
  ∑ σ : V → Fin 2, MvPolynomial.X 0 ^ disagreeCount G σ (Finset.univ \ E₀) *
    MvPolynomial.X 1 ^ disagreeCount G σ E₀

private theorem prod_ite_eq_pow {E K : Type} [Fintype E] [CommMonoid K] (p : E → Prop)
    [DecidablePred p] (c : K) :
    (∏ e, if p e then c else 1) = c ^ (Finset.univ.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- **Lemma 5.4 (two couplings), for every graph.** Let `G` be a graph and `E₀` a set
of its edges, and let `P(x, y)` be the Ising sum of `G` without signs in which the
edges of `E₀` have the coupling `y` and the other edges the coupling `x`. Then `P`
is a polynomial in `x` and `y`, of degree at most `|E ∖ E₀|` in `x` and at most
`|E₀|` in `y`. -/
theorem twoCouplings {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Field K] (G : MultiGraph V E) (E₀ : Finset E) :
    ∃ P : MvPolynomial (Fin 2) K,
      (∀ x y : K, MvPolynomial.eval ![x, y] P =
        siteInsertedIsingSum G (fun e => if e ∈ E₀ then y else x) (fun _ => false)) ∧
      P.degreeOf 0 ≤ (Finset.univ \ E₀).card ∧ P.degreeOf 1 ≤ E₀.card := by
  refine ⟨twoCouplingPolynomial G E₀, fun x y => ?_, ?_, ?_⟩
  · unfold twoCouplingPolynomial siteInsertedIsingSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ = (∏ v, (spinSign (σ v) : K) ^ (if (false : Bool) = true then 1 else 0)) * _
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, Finset.prod_const_one, one_mul,
      map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsplit : ∀ e : E, (if σ (G.src e) = σ (G.dst e) then (1 : K) else
        if e ∈ E₀ then y else x) =
        (if e ∈ Finset.univ \ E₀ ∧ σ (G.src e) ≠ σ (G.dst e) then x else 1) *
          (if e ∈ E₀ ∧ σ (G.src e) ≠ σ (G.dst e) then y else 1) := by
      intro e
      by_cases h₀ : e ∈ E₀ <;> by_cases hs : σ (G.src e) = σ (G.dst e) <;> simp [h₀, hs]
    rw [Finset.prod_congr rfl fun e _ => hsplit e, Finset.prod_mul_distrib, prod_ite_eq_pow,
      prod_ite_eq_pow]
    have hcount : ∀ F : Finset E, disagreeCount G σ F =
        (Finset.univ.filter fun e => e ∈ F ∧ σ (G.src e) ≠ σ (G.dst e)).card := by
      intro F
      unfold disagreeCount
      congr 1
      ext e
      simp
    rw [hcount, hcount]
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X_pow_of_ne _ (by decide : (0 : Fin 2) ≠ 1), add_zero,
      MvPolynomial.degreeOf_X_self_pow]
    exact Finset.card_filter_le _ _
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X_pow_of_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_add,
      MvPolynomial.degreeOf_X_self_pow]
    exact Finset.card_filter_le _ _

end SymPlGH.GHStatement
