module

public import SymPlGH.Statement.PlanarCountingCore

/-!
# A star spin for unary weights on one face

Section 48. An Ising sum with edge tables, sign insertions
at a set `S` of sites and unary weights at some vertices is half of an Ising
sum without unary weights on a larger graph. Add a new spin `t` and one spoke
from `t` to each vertex that carries a unary weight `u`; the spoke has the edge
table `(u(0), u(1))`. Put `t` into the sign set exactly when `|S|` is odd.
Substituting `σ_v ↦ σ_v + t` keeps every edge difference and the total sign,
so both values of `t` give the requested sum (`starIsingSum_eq`).

Spins are `Fin 2`; the difference of two spins is their sum in `Fin 2`, and an
edge table `T : Fin 2 → K` gives the factor `T(σ_i + σ_j)` of an edge `ij`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open scoped BigOperators

variable {K : Type} [Field K]

/-- The sign insertion of one vertex: `-1` on spin one at a site, `1`
otherwise. -/
def siteSign (site : Bool) (c : Fin 2) : K :=
  if site = true ∧ c = 1 then -1 else 1

/-- The Ising sum with an edge table `table e` on every edge and sign
insertions at the sites:
`∑_σ ∏_{v ∈ S} (-1)^{σ_v} ∏_{ij ∈ E} T_{ij}(σ_i + σ_j)`. -/
def tableIsingSum {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E) (table : E → Fin 2 → K) (sites : V → Bool) : K :=
  ∑ σ : V → Fin 2, (∏ v, siteSign (sites v) (σ v)) *
    ∏ e, table e (σ (G.src e) + σ (G.dst e))

/-- The graph `G` with a new vertex `none` joined by one spoke to the vertex
`spoke p` for every `p`. -/
def isingStarGraph {V E P : Type} (G : MultiGraph V E) (spoke : P → V) :
    MultiGraph (Option V) (E ⊕ P) where
  src := Sum.elim (fun e => some (G.src e)) (fun _ => none)
  dst := Sum.elim (fun e => some (G.dst e)) (fun p => some (spoke p))

/-- The sites of the star: the old sites, and the centre exactly when the
number of old sites is odd. -/
def starSites {V : Type} [Fintype V] (sites : V → Bool) : Option V → Bool
  | none => decide (Odd (Finset.univ.filter fun v => sites v = true).card)
  | some v => sites v

theorem siteSign_add (site : Bool) (a b : Fin 2) :
    (siteSign site (a + b) : K) = siteSign site a * siteSign site b := by
  unfold siteSign
  cases site <;> fin_cases a <;> fin_cases b <;> simp

theorem fin_two_shift_add (a b t : Fin 2) : (a + t) + (b + t) = a + b := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> rfl

theorem fin_two_shift_shift (a t : Fin 2) : t + (a + t) = a := by
  fin_cases a <;> fin_cases t <;> rfl

/-- The centre's sign cancels the total sign of a constant shift. -/
theorem starSites_sign_cancel {V : Type} [Fintype V] [DecidableEq V] (sites : V → Bool)
    (t : Fin 2) :
    (siteSign (starSites sites none) t : K) * ∏ v, siteSign (sites v) t = 1 := by
  fin_cases t
  · simp [siteSign]
  · have hprod : (∏ v, (siteSign (sites v) 1 : K)) =
        (-1) ^ (Finset.univ.filter fun v => sites v = true).card := by
      simp only [siteSign, and_true]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp only [Fin.mk_one, Fin.isValue]
    rw [hprod]
    rcases Nat.even_or_odd (Finset.univ.filter fun v => sites v = true).card with h | h
    · have hn : ¬Odd (Finset.univ.filter fun v => sites v = true).card :=
        Nat.not_odd_iff_even.mpr h
      simp [siteSign, starSites, hn, h.neg_one_pow]
    · simp [siteSign, starSites, h, h.neg_one_pow]

/-- **The star spin** (Section 48). The Ising sum on the
star, with the spoke tables `spokeTable p` and the centre in the sign set
exactly when the number of sites is odd, is twice the Ising sum on `G` with
the unary weight `spokeTable p (σ_{spoke p})` at every spoke. -/
theorem starIsingSum_eq {V E P : Type} [Fintype V] [Fintype E] [Fintype P] [DecidableEq V]
    (G : MultiGraph V E) (spoke : P → V) (table : E → Fin 2 → K)
    (spokeTable : P → Fin 2 → K) (sites : V → Bool) :
    tableIsingSum (isingStarGraph G spoke) (Sum.elim table spokeTable) (starSites sites) =
      2 * ∑ σ : V → Fin 2, (∏ v, siteSign (sites v) (σ v)) *
        (∏ e, table e (σ (G.src e) + σ (G.dst e))) * ∏ p, spokeTable p (σ (spoke p)) := by
  let R : K := ∑ σ : V → Fin 2, (∏ v, siteSign (sites v) (σ v)) *
    (∏ e, table e (σ (G.src e) + σ (G.dst e))) * ∏ p, spokeTable p (σ (spoke p))
  -- the summand for a fixed centre spin `t` and spins `σ` on `V`
  let f : Fin 2 × (V → Fin 2) → K := fun q =>
    (siteSign (starSites sites none) q.1 * ∏ v, siteSign (sites v) (q.2 v)) *
      ((∏ e, table e (q.2 (G.src e) + q.2 (G.dst e))) *
        ∏ p, spokeTable p (q.1 + q.2 (spoke p)))
  have hsplit : tableIsingSum (isingStarGraph G spoke) (Sum.elim table spokeTable)
      (starSites sites) = ∑ q : Fin 2 × (V → Fin 2), f q := by
    unfold tableIsingSum
    refine Fintype.sum_equiv (Equiv.piOptionEquivProd) _ _ fun σ => ?_
    simp only [f, Equiv.piOptionEquivProd_apply, Fintype.prod_option, Fintype.prod_sum_type,
      isingStarGraph, Sum.elim_inl, Sum.elim_inr, starSites]
  have hfix (t : Fin 2) : ∑ σ : V → Fin 2, f (t, σ) = R := by
    rw [← Fintype.sum_equiv (Equiv.addRight (fun _ : V => t)) (fun σ => f (t, σ + fun _ => t)) _
      (fun σ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [f, Pi.add_apply, fin_two_shift_shift]
    have hs : (∏ v, (siteSign (sites v) (σ v + t) : K)) =
        (∏ v, siteSign (sites v) (σ v)) * ∏ v, siteSign (sites v) t := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => siteSign_add _ _ _
    have he : (∏ e, table e ((σ (G.src e) + t) + (σ (G.dst e) + t))) =
        ∏ e, table e (σ (G.src e) + σ (G.dst e)) :=
      Finset.prod_congr rfl fun e _ => by rw [fin_two_shift_add]
    rw [hs, he]
    have hc := starSites_sign_cancel (K := K) sites t
    have key : ∀ x y a d e : K, x * y = 1 → (x * (a * y)) * (d * e) = a * d * e :=
      fun x y a d e h => by
        calc (x * (a * y)) * (d * e) = (x * y) * (a * d * e) := by ring
          _ = a * d * e := by rw [h, one_mul]
    exact key _ _ _ _ _ hc
  rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_two, hfix, hfix]
  ring

end SymPlGH.Paper.Witnesses
