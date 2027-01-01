module

public import SymPlGH.Paper.Witnesses.OrdinaryPinCorrection

/-!
# Class indicators from a cyclic twin extension

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of Section 48:
the class indicators `1_{C_i}` are freely placed fields of the library of `M`. They are realized
without new fields by an
extension of the twins. Every colour `x` gets the copies `(x, α)`, `α : C → Fin B`, with the
extra phase `g(x, α) = ∏_{c ≠ a x} ζ_c^{α_c}`, where `ζ_c` is a primitive root of unity of a
prime order `p_c` dividing `B`:
`A♯((x, α), (y, β)) = A(x, y) g(x, α) g(y, β)`.

At a vertex of degree `d` the sum over the copies of `g(x, α)^d` is
`B^{|C|} [p_c ∣ d for every c ≠ a x]`. For distinct primes, a degree divisible by every `p_c`
gives the field one, and a degree divisible by every `p_c` except `p_i` gives the indicator of
the class `i`. Degrees are adjusted by loops.

* `weightedValue_twinExtension`: the value of the extension is the value of `A` with the copy
  sums at the vertices, for weights that are powers of the copy phases times weights of the
  original colours.
* `copySum_of_all`, `copySum_of_exists`: the copy sum is `B^{|C|}` when `ζ_c^d = 1` for every
  class `c ≠ a x`, and zero otherwise.
* `copySum_eq_of_primitive`: the same with `p_c ∣ d`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open scoped BigOperators

section Extension

variable {V E Q Z K : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Q] [Fintype Z]
  [CommRing K]

/-- Colourings by pairs as pairs of colourings. -/
def arrowProdSplit (V Q Z : Type) : (V → Q × Z) ≃ (V → Q) × (V → Z) where
  toFun f := (fun v => (f v).1, fun v => (f v).2)
  invFun p v := (p.1 v, p.2 v)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The twin extension of `A` by the extra phases `g`. -/
def twinExtension (A : Matrix Q Q K) (g : Q → Z → K) : Matrix (Q × Z) (Q × Z) K :=
  fun p p' => A p.1 p'.1 * g p.1 p.2 * g p'.1 p'.2

/-- **The value of a twin extension.** Let the copy `(x, α)` at a vertex `v` carry the weight
`g(x, α)^{m_v} ρ_v(x)`. The value of the extension is the value of `A` with the weight
`ρ_v(x) ∑_α g(x, α)^{m_v + deg v}` at every vertex. -/
theorem weightedValue_twinExtension (G : MultiGraph V E) (A : Matrix Q Q K) (g : Q → Z → K)
    (m : V → ℕ) (ρ : V → Q → K) :
    weightedValue G (twinExtension A g) (fun v p => g p.1 p.2 ^ m v * ρ v p.1) =
      weightedValue G A (fun v x => ρ v x * ∑ α, g x α ^ (m v + G.degree v)) := by
  unfold weightedValue
  rw [← (arrowProdSplit V Q Z).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm : ∀ τ : V → Z,
      (∏ v, g ((arrowProdSplit V Q Z).symm (σ, τ) v).1
          ((arrowProdSplit V Q Z).symm (σ, τ) v).2 ^ m v *
        ρ v ((arrowProdSplit V Q Z).symm (σ, τ) v).1) *
        ∏ e, twinExtension A g ((arrowProdSplit V Q Z).symm (σ, τ) (G.src e))
          ((arrowProdSplit V Q Z).symm (σ, τ) (G.dst e)) =
      ((∏ v, ρ v (σ v)) * ∏ e, A (σ (G.src e)) (σ (G.dst e))) *
        ∏ v, g (σ v) (τ v) ^ (m v + G.degree v) := by
    intro τ
    simp only [twinExtension, arrowProdSplit, Equiv.coe_fn_symm_mk,
      Finset.prod_mul_distrib, pow_add]
    rw [MultiGraph.prod_pow_degree G (fun v => g (σ v) (τ v)), Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun v α => g (σ v) α ^ (m v + G.degree v)),
    Finset.prod_mul_distrib]
  ring

end Extension

section CopySum

variable {Q C K : Type} [Fintype Q] [Fintype C] [DecidableEq C] [Field K]

/-- The extra phase `∏_{c ≠ a x} ζ_c^{α_c}` of the copy `α` of the colour `x`. -/
def copyPhase {B : ℕ} (a : Q → C) (ζ : C → K) (x : Q) (α : C → Fin B) : K :=
  ∏ c, if c = a x then 1 else ζ c ^ (α c : ℕ)

/-- A full period of the powers of a root of unity other than one sums to zero. -/
theorem sum_fin_pow_eq_zero {B : ℕ} {w : K} (hw : w ^ B = 1) (h1 : w ≠ 1) :
    ∑ k : Fin B, w ^ (k : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k)]
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  have := geom_sum_mul w B
  rw [hw, sub_self] at this
  exact (mul_eq_zero.mp this).resolve_right hsub

theorem copyPhase_pow {B : ℕ} (a : Q → C) (ζ : C → K) (x : Q) (α : C → Fin B) (d : ℕ) :
    copyPhase a ζ x α ^ d = ∏ c, (if c = a x then 1 else (ζ c ^ d) ^ (α c : ℕ)) := by
  rw [copyPhase, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs
  · exact one_pow d
  · rw [← pow_mul, ← pow_mul, mul_comm]

/-- **The copy sum when every other root is killed**: `B^{|C|}`. -/
theorem copySum_of_all {B : ℕ} (a : Q → C) (ζ : C → K) (x : Q) (d : ℕ)
    (h : ∀ c, c ≠ a x → ζ c ^ d = 1) :
    ∑ α : C → Fin B, copyPhase a ζ x α ^ d = (B : K) ^ Fintype.card C := by
  simp_rw [copyPhase_pow]
  rw [← Fintype.prod_sum (fun c (k : Fin B) => if c = a x then (1 : K) else (ζ c ^ d) ^ (k : ℕ))]
  rw [Finset.prod_congr rfl (g := fun _ => (B : K)) (fun c _ => by
      by_cases hc : c = a x
      · simp [hc]
      · simp [hc, h c hc]),
    Finset.prod_const, Finset.card_univ]

/-- **The copy sum when another root survives**: zero. -/
theorem copySum_of_exists {B : ℕ} (a : Q → C) (ζ : C → K) (hζ : ∀ c, ζ c ^ B = 1) (x : Q) (d : ℕ)
    {c : C} (hc : c ≠ a x) (hne : ζ c ^ d ≠ 1) :
    ∑ α : C → Fin B, copyPhase a ζ x α ^ d = 0 := by
  simp_rw [copyPhase_pow]
  rw [← Fintype.prod_sum (fun c (k : Fin B) => if c = a x then (1 : K) else (ζ c ^ d) ^ (k : ℕ))]
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  simp only [hc, ite_false]
  have hw : (ζ c ^ d) ^ B = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  exact sum_fin_pow_eq_zero hw hne

/-- **The copy sum at primitive roots** of orders `p_c`: `B^{|C|}` when `p_c ∣ d` for every
class `c ≠ a x`, and zero otherwise. -/
theorem copySum_eq_of_primitive {B : ℕ} (a : Q → C) (ζ : C → K) (p : C → ℕ)
    (hprim : ∀ c, IsPrimitiveRoot (ζ c) (p c)) (hB : ∀ c, p c ∣ B) (x : Q) (d : ℕ) :
    ∑ α : C → Fin B, copyPhase a ζ x α ^ d =
      if ∀ c, c ≠ a x → p c ∣ d then (B : K) ^ Fintype.card C else 0 := by
  split_ifs with h
  · exact copySum_of_all a ζ x d fun c hc => ((hprim c).pow_eq_one_iff_dvd d).mpr (h c hc)
  · push Not at h
    obtain ⟨c, hc, hnd⟩ := h
    exact copySum_of_exists a ζ (fun c => ((hprim c).pow_eq_one_iff_dvd B).mpr (hB c)) x d hc
      (fun h1 => hnd (((hprim c).pow_eq_one_iff_dvd d).mp h1))

end CopySum

end SymPlGH.Paper.Witnesses
