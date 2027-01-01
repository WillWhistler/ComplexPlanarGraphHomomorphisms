module

public import SymPlGH.Problem.Balanced.BalancedColourPullback

/-!
# Charged colour lifts with phase moments

Lift a graph over class tables to physical colours: an edge of charge `c`
from `x` to `y` takes the gauge `(amplitude x / amplitude y) ^ c`. In every
physical colouring the gauge product is the product over vertices of
`amplitude ^ (net charge)`. Summing the colourings fibre by fibre, a vertex
of class `t` with net charge `n` contributes the phase moment
`Σ_{π x = t} amplitude x ^ n` (Section 28). A vertex balanced modulo the
order of the amplitudes contributes the size of its fibre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Pump

open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [Fintype E]

/-- The net charge at a vertex: outgoing minus incoming. -/
def netCharge (src dst : E → V) (charge : E → ℤ) (v : V) : ℤ :=
  (∑ e, if src e = v then charge e else 0) - ∑ e, if dst e = v then charge e else 0

/-- The gauge product of a colouring, regrouped by vertices. -/
theorem gaugeProduct_eq {G : Type} [CommGroup G] (src dst : E → V) (charge : E → ℤ)
    (amplitude : V → G) :
    (∏ e, (amplitude (src e) / amplitude (dst e)) ^ charge e) =
      ∏ v, amplitude v ^ netCharge src dst charge v := by
  have read (endpt : E → V) :
      (∏ e, amplitude (endpt e) ^ charge e) =
        ∏ v, amplitude v ^ (∑ e, if endpt e = v then charge e else 0) := by
    calc
      _ = ∏ e, ∏ v, amplitude v ^ (if endpt e = v then charge e else 0) := by
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Finset.prod_eq_single (endpt e)]
        · simp only [ite_true]
        · intro v _ ne
          simp [Ne.symm ne]
        · simp
      _ = ∏ v, ∏ e, amplitude v ^ (if endpt e = v then charge e else 0) := Finset.prod_comm
      _ = _ := by
        refine Finset.prod_congr rfl fun v _ => ?_
        induction (Finset.univ : Finset E) using Finset.induction_on with
        | empty => simp
        | insert e s absent ih =>
          rw [Finset.prod_insert absent, Finset.sum_insert absent, zpow_add, ih]
  simp only [div_zpow, Finset.prod_div_distrib, read src, read dst, netCharge, zpow_sub]
  rw [← Finset.prod_div_distrib]
  simp only [div_eq_mul_inv]

/-- A product over vertices of fibre sums is the sum over the lifts of a
class colouring. -/
theorem sum_lifts_prod {C D R : Type} [Fintype C] [Fintype D] [CommSemiring R]
    (projection : C → D) (τ : V → D) (g : V → C → R) :
    (∑ σ : V → C, if projection ∘ σ = τ then ∏ v, g v (σ v) else 0) =
      ∏ v, ∑ x : C, if projection x = τ v then g v x else 0 := by
  have h := (Finset.prod_univ_sum (fun v => Finset.univ.filter fun x : C => projection x = τ v)
    (fun v x => g v x)).symm
  simp only [Finset.sum_filter] at h
  rw [← h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp [Fintype.mem_piFinset, funext_iff]

/-- **The weighted moment pullback.** A physical unary factor at every
vertex, such as a side restriction or a pin, enters the fibre sum of its
vertex. -/
theorem chargedLift_eq_moments_weighted {C D K : Type} [Fintype C] [Fintype D] [Field K]
    (src dst : E → V) (charge : E → ℤ) (projection : C → D) (amplitude : C → Kˣ)
    (Y : E → Matrix D D K) (weight : V → C → K) :
    (∑ σ : V → C, (∏ e, ((amplitude (σ (src e)) / amplitude (σ (dst e))) ^ charge e : Kˣ).val *
        Y e (projection (σ (src e))) (projection (σ (dst e)))) * ∏ v, weight v (σ v)) =
      ∑ τ : V → D, (∏ e, Y e (τ (src e)) (τ (dst e))) *
        ∏ v, ∑ x : C, if projection x = τ v then
          weight v x * ((amplitude x ^ netCharge src dst charge v : Kˣ) : K) else 0 := by
  have regroup : ∀ σ : V → C,
      (∏ e, ((amplitude (σ (src e)) / amplitude (σ (dst e))) ^ charge e : Kˣ).val *
        Y e (projection (σ (src e))) (projection (σ (dst e)))) * ∏ v, weight v (σ v) =
      (∏ e, Y e (projection (σ (src e))) (projection (σ (dst e)))) *
        ∏ v, (weight v (σ v) * ((amplitude (σ v) ^ netCharge src dst charge v : Kˣ) : K)) := by
    intro σ
    have hg : (∏ e, ((amplitude (σ (src e)) / amplitude (σ (dst e))) ^ charge e : Kˣ).val) =
        ∏ v, ((amplitude (σ v) ^ netCharge src dst charge v : Kˣ) : K) := by
      have := gaugeProduct_eq src dst charge (amplitude ∘ σ)
      simp only [Function.comp] at this
      rw [← Units.coe_prod, ← Units.coe_prod, this]
    rw [Finset.prod_mul_distrib, hg, Finset.prod_mul_distrib]
    ring
  simp_rw [regroup]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun σ : V → C => projection ∘ σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← sum_lifts_prod projection τ, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · subst h
    rfl
  · simp

end SymPlGH.Hardness.Sorted.Pump
