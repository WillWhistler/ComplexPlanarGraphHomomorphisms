module

public import SymPlGH.Paper.Section14C8Strands

/-!
# Passages that are label permutations on the eigenvectors of `X`

A passage `L` of a label wire through a colour wire, from the label `J` at the colour `x` to the label `K` at the colour
`f`, of the form `L f K J x = c Σ_q [K = σ q J] χ_q(f) conj χ_q(x)` (the label `J` goes to `σ q J` on the eigenvector
`χ_q`), passes the vector `χ_q` by `σ q` (`mulVec_of_decomp`), and the passage it induces on the matrices of a matrix
wire, `Z ↦ Σ_K L_{KJ} Z L_{KJ'}`, is a label permutation `τ` on `Z` as soon as every coordinate of `Z` in the basis
`χ_q χ_{q'}ᴴ` that is not zero has `σ q J = σ q' J'` exactly when `J' = τ J` (`induced_of_decomp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.Paper.ExamplesC8

local notation "Q" => Fin 2 × ZMod 4

variable (L : Fin 8 → ZMod 4 → ZMod 4 → Fin 8 → GaussianInt) (c : GaussianInt) (σ : Q → ZMod 4 → ZMod 4)
  (hL : ∀ f k J x, L f k J x = c * ∑ q : Q, if k = σ q J then chiC q f * star (chiC q x) else 0)

theorem decomp_ind (hL : ∀ f k J x, L f k J x = c * ∑ q : Q, if k = σ q J then chiC q f * star (chiC q x) else 0)
    (f : Fin 8) (k J : ZMod 4) (x : Fin 8) :
    L f k J x = ∑ q : Q, c * ((if k = σ q J then 1 else 0) * (chiC q f * star (chiC q x))) := by
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

include hL in
/-- **The passage of an eigenvector**: `Σ_x L f K J x χ_{q₀}(x) = 4c [K = σ q₀ J] χ_{q₀}(f)`. -/
theorem mulVec_of_decomp (q₀ : Q) (f : Fin 8) (k J : ZMod 4) :
    ∑ x : Fin 8, L f k J x * chiC q₀ x = 4 * c * (if k = σ q₀ J then chiC q₀ f else 0) := by
  simp only [decomp_ind L c σ hL, Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner : ∀ q : Q, ∑ x : Fin 8, c * ((if k = σ q J then 1 else 0) * (chiC q f * star (chiC q x))) *
      chiC q₀ x = c * ((if k = σ q J then 1 else 0) * chiC q f) * ∑ x : Fin 8, star (chiC q x) * chiC q₀ x := by
    intro q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp only [inner, chiC_orth]
  rw [Finset.sum_eq_single q₀]
  · simp only [if_true]
    split_ifs <;> ring
  · intro q _ hq
    simp [hq]
  · simp

variable (Z : Fin 8 → Fin 8 → GaussianInt) (s : Q → Q → GaussianInt)
  (hs : ∀ q q', sOf Z q q' = s q q')
  (hcomp : ∀ u w, ∑ q : Q, ∑ q' : Q, chiC q u * s q q' * star (chiC q' w) = 16 * Z u w)
  (τ : ZMod 4 → ZMod 4) (hsupp : ∀ q q', s q q' ≠ 0 → ∀ J J', (σ q J = σ q' J' ↔ J' = τ J))

theorem sum_four_swap {A B M : Type} [Fintype A] [Fintype B] [AddCommMonoid M] (F : A → A → B → B → M) :
    ∑ a, ∑ b, ∑ q, ∑ q', F a b q q' = ∑ q, ∑ q', ∑ a, ∑ b, F a b q q' := by
  calc ∑ a, ∑ b, ∑ q, ∑ q', F a b q q' = ∑ a, ∑ q, ∑ b, ∑ q', F a b q q' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ q, ∑ q', ∑ b, F a b q q' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ q, ∑ a, ∑ q', ∑ b, F a b q q' := Finset.sum_comm
    _ = ∑ q, ∑ q', ∑ a, ∑ b, F a b q q' := Finset.sum_congr rfl fun q _ => Finset.sum_comm

include hL hs in
theorem induced_fixed (u w : Fin 8) (k J J' : ZMod 4) :
    ∑ a : Fin 8, ∑ b : Fin 8, L u k J a * Z a b * L b k J' w =
      ∑ q : Q, ∑ q' : Q, c ^ 2 * ((if k = σ q J then 1 else 0) * (if k = σ q' J' then 1 else 0)) *
        (chiC q u * s q q' * star (chiC q' w)) := by
  have step : ∀ a b : Fin 8, L u k J a * Z a b * L b k J' w = ∑ q : Q, ∑ q' : Q,
      (c * ((if k = σ q J then 1 else 0) * (chiC q u * star (chiC q a)))) * Z a b *
        (c * ((if k = σ q' J' then 1 else 0) * (chiC q' b * star (chiC q' w)))) := by
    intro a b
    rw [decomp_ind L c σ hL u k J a, decomp_ind L c σ hL b k J' w, Finset.sum_mul, Finset.sum_mul_sum]
  simp only [step]
  rw [sum_four_swap]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [← hs q q']
  simp only [sOf, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

include hL hs hcomp hsupp in
/-- **The induced passage on a matrix wire is the label permutation `τ`**:
`Σ_K Σ_{a,b} L u K J a Z a b L b K J' w = 16 c² [J' = τ J] Z u w`. -/
theorem induced_of_decomp (J J' : ZMod 4) (u w : Fin 8) :
    ∑ k : ZMod 4, ∑ a : Fin 8, ∑ b : Fin 8, L u k J a * Z a b * L b k J' w =
      16 * c ^ 2 * (if J' = τ J then Z u w else 0) := by
  simp only [induced_fixed L c σ hL Z s hs]
  have hk : ∀ q : Q, ∑ k : ZMod 4, ∑ q' : Q, c ^ 2 * ((if k = σ q J then 1 else 0) *
      (if k = σ q' J' then 1 else 0)) * (chiC q u * s q q' * star (chiC q' w)) =
      ∑ q' : Q, c ^ 2 * (if J' = τ J then 1 else 0) * (chiC q u * s q q' * star (chiC q' w)) := by
    intro q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have e : ∑ k : ZMod 4, ((if k = σ q J then (1 : GaussianInt) else 0) * (if k = σ q' J' then 1 else 0)) =
        if σ q J = σ q' J' then 1 else 0 := by
      rw [Finset.sum_eq_single (σ q J)]
      · simp only [if_true, one_mul]
      · intro k _ hk
        simp [hk]
      · simp
    rw [e]
    by_cases hz : s q q' = 0
    · simp [hz]
    · by_cases h : σ q J = σ q' J'
      · rw [if_pos h, if_pos ((hsupp q q' hz J J').mp h)]
      · rw [if_neg h, if_neg (fun e => h ((hsupp q q' hz J J').mpr e))]
  calc _ = ∑ q : Q, ∑ q' : Q, c ^ 2 * (if J' = τ J then 1 else 0) * (chiC q u * s q q' * star (chiC q' w)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => hk q
    _ = c ^ 2 * (if J' = τ J then 1 else 0) * ∑ q : Q, ∑ q' : Q, chiC q u * s q q' * star (chiC q' w) := by
        simp only [Finset.mul_sum]
    _ = _ := by
        rw [hcomp]
        split_ifs <;> ring

end SymPlGH.Paper.RouteC8
