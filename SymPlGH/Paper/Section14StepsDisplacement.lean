module

public import Mathlib

/-!
# The algebra of a side and its displacement wires (Section 14.6, Step 4)

The colours of a side are indexed by `ι`, `n = |ι|`. The **algebra of the side** (`SideAlgebra`, the
paragraph `The algebra of a side' before Lemma 14.17) is spanned by its minimal projections `E_g`,
`g < r`: the colours fall into `d` *parts* of `r` colours each; on each part `E_g` is the projection onto a
vector `v_g` all of whose entries have the absolute value `r^{-1/2}`, and `E_g` vanishes between different
parts; `E_0` is the sum of the averaging projections of the parts; the `E_g` are pairwise orthogonal with sum
`I`.

A **displacement wire** (`DisplacementWire`) is the space `𝕄 = W 𝒜` for a unitary `W` with `W 𝟙 = 𝟙` that
maps the span of the colours of each part onto that of a part (the permutation `τ` of the parts) and
normalises the algebra (`W E_g W^* = E_{π(g)}`). Its orthonormal basis is `X_g = W E_g / √d` (`basis`); an
element is `∑_g c_g X_g` (`elt`). The **passage of the own colour** through `𝕄` has the entries
`(P_{zx}[𝕄])_{gg'} = n conj(X_g(x, z)) X_{g'}(x, z)` (`pass`).

* `elt_vanish`: every element of `𝕄` vanishes outside the rectangles from a part to its image under `W`.
* `basis_inner_col` (D1): `∑_g conj(X_g(x, x')) X_g(u, x') = n⁻¹ [u = x] [part x = τ(part x')]`.
* `pass_apply_col`: `(P_{x'x}[𝕄] X)(u, x') = [u = x] X(x, x')`.
* `pass_mulVec_one`: `(P_{zx}[𝕄] X) 𝟙 = X(x, z) 𝟙` (the display in the proof of Lemma 14.29).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDisplacement

open Matrix
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]

/-- **The algebra of a side**, through its minimal projections `E_g`, its parts and the vectors `v_g`. -/
structure SideAlgebra (ι : Type) [Fintype ι] [DecidableEq ι] (r d : ℕ) [NeZero r] where
  /-- The minimal projections. -/
  E : Fin r → Matrix ι ι ℂ
  /-- The part of a colour. -/
  part : ι → Fin d
  /-- Every part has `r` colours. -/
  part_card : ∀ p, (Finset.univ.filter fun x => part x = p).card = r
  /-- The vectors of the minimal projections on the parts. -/
  v : Fin r → ι → ℂ
  /-- On each part `E_g` is the projection onto `v_g`, and `E_g` vanishes between different parts. -/
  E_eq : ∀ g a b, E g a b = if part a = part b then v g a * conj (v g b) else 0
  /-- The entries of `v_g` have the absolute value `r^{-1/2}`. -/
  v_abs : ∀ g a, conj (v g a) * v g a = (r : ℂ)⁻¹
  /-- The minimal projections are pairwise orthogonal. -/
  orth : ∀ g h, E g * E h = if g = h then E g else 0
  /-- Their sum is the identity. -/
  sum_one : ∑ g, E g = 1
  /-- `E_0` is the sum of the averaging projections of the parts. -/
  E_zero : ∀ a b, E 0 a b = if part a = part b then (r : ℂ)⁻¹ else 0

variable (A : SideAlgebra ι r d)

/-- **A displacement wire** `𝕄 = W 𝒜` of the side. -/
structure DisplacementWire where
  /-- The unitary of the channel. -/
  W : Matrix ι ι ℂ
  unitary : W * Wᴴ = 1
  fixOne : W *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1
  /-- The permutation of the parts. -/
  τ : Equiv.Perm (Fin d)
  /-- `W` maps the span of the colours of each part onto that of its image. -/
  parts : ∀ x a, A.part x ≠ τ (A.part a) → W x a = 0
  /-- The permutation of the minimal projections. -/
  π : Equiv.Perm (Fin r)
  /-- `W` normalises the algebra: `W E_g W^* = E_{π(g)}`. -/
  conjE : ∀ g, W * A.E g * Wᴴ = A.E (π g)

variable {A} (M : DisplacementWire A)

/-- `√d`, as a complex number. -/
def sqd (d : ℕ) : ℂ := ((Real.sqrt d : ℝ) : ℂ)

/-- **The orthonormal basis** `X_g = W E_g / √d` of the displacement wire. -/
def basis (g : Fin r) : Matrix ι ι ℂ := (sqd d)⁻¹ • (M.W * A.E g)

/-- **The element** `∑_g c_g X_g` of the displacement wire. -/
def elt (c : Fin r → ℂ) : Matrix ι ι ℂ := ∑ g, c g • basis M g

/-- **The passage of the own colour** through the displacement wire, its block `P_{zx}[𝕄]` in the basis
`(X_g)`: `(P_{zx}[𝕄])_{gg'} = n conj(X_g(x, z)) X_{g'}(x, z)`. -/
def pass (z x : ι) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun g g' => (Fintype.card ι : ℂ) * conj (basis M g x z) * basis M g' x z

theorem card_eq (A : SideAlgebra ι r d) : Fintype.card ι = r * d := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := A.part) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [A.part_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem sqd_sq : sqd d * sqd d = (d : ℂ) := by
  rw [sqd, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  simp

theorem conj_sqd : conj (sqd d) = sqd d := Complex.conj_ofReal _

/-- `W` maps the indicator of a part to that of its image. -/
theorem W_part_sum (x : ι) (p : Fin d) :
    ∑ a ∈ Finset.univ.filter (fun a => A.part a = p), M.W x a = if A.part x = M.τ p then 1 else 0 := by
  have one : ∑ a, M.W x a = 1 := by
    have := congrFun M.fixOne x
    simpa [mulVec, dotProduct] using this
  split_ifs with h
  · rw [← one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => A.part a = p)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => ¬ A.part a = p), add_zero]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact M.parts x a (fun e => ha (M.τ.injective (h.symm.trans e)).symm)
  · refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact M.parts x a (by rw [ha]; exact h)

/-- `(W E_g)(x, z) = ∑_a W(x, a) E_g(a, z)` vanishes unless `part x = τ(part z)`. -/
theorem WE_vanish (g : Fin r) (x z : ι) (h : A.part x ≠ M.τ (A.part z)) : (M.W * A.E g) x z = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : A.part a = A.part z
  · rw [M.parts x a (by rw [ha]; exact h), zero_mul]
  · rw [A.E_eq, if_neg ha, mul_zero]

/-- **Every element of the displacement wire vanishes outside the rectangles** from a part to its image. -/
theorem elt_vanish (c : Fin r → ℂ) (x z : ι) (h : A.part x ≠ M.τ (A.part z)) : elt M c x z = 0 := by
  simp only [elt, basis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, WE_vanish M _ x z h, mul_zero,
    Finset.sum_const_zero]

/-- `(W E_0)(x, z) = r⁻¹ [part x = τ(part z)]`. -/
theorem WE_zero (x z : ι) : (M.W * A.E 0) x z = if A.part x = M.τ (A.part z) then (r : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply]
  simp only [A.E_zero, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  rw [show (Finset.univ.filter fun a => A.part a = A.part z) = Finset.univ.filter fun a => A.part a = A.part z
    from rfl, W_part_sum M x (A.part z)]
  split_ifs <;> simp

/-- The rank-one identity on the parts, summed: `∑_g E_g(b, x') E_g(x', a) = r⁻¹ [b = a] [part b = part x']`. -/
theorem sum_E_E (b x' a : ι) :
    ∑ g, A.E g b x' * A.E g x' a = if b = a ∧ A.part b = A.part x' then (r : ℂ)⁻¹ else 0 := by
  have rk : ∀ g, A.E g b x' * A.E g x' a = if A.part b = A.part x' then (r : ℂ)⁻¹ * A.E g b a else 0 := by
    intro g
    simp only [A.E_eq]
    by_cases h1 : A.part b = A.part x'
    · by_cases h2 : A.part x' = A.part a
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos (h1.trans h2), ← A.v_abs g x']
        ring
      · rw [if_neg h2, mul_zero, if_pos h1, if_neg (fun e => h2 (h1.symm.trans e)), mul_zero]
    · rw [if_neg h1, zero_mul, if_neg h1]
  simp only [rk]
  by_cases h1 : A.part b = A.part x'
  · simp only [if_pos h1, ← Finset.mul_sum]
    have := congrFun (congrFun A.sum_one b) a
    rw [Matrix.sum_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : b = a
    · subst h; simp [h1]
    · simp [h]
  · simp [h1]

/-- The conjugate of an entry of a minimal projection. -/
theorem E_conj (g : Fin r) (a b : ι) : conj (A.E g a b) = A.E g b a := by
  simp only [A.E_eq, apply_ite conj, map_mul, Complex.conj_conj, map_zero]
  by_cases h : A.part a = A.part b
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- `W` restricted to a part: `∑_{a ∈ p} W(u, a) conj W(x, a) = [part x = τ(p)] [u = x]`. -/
theorem W_part_inner (u x : ι) (p : Fin d) :
    ∑ a ∈ Finset.univ.filter (fun a => A.part a = p), M.W u a * conj (M.W x a) =
      if A.part x = M.τ p ∧ u = x then 1 else 0 := by
  by_cases h : A.part x = M.τ p
  · have all : ∑ a ∈ Finset.univ.filter (fun a => A.part a = p), M.W u a * conj (M.W x a) =
        ∑ a, M.W u a * conj (M.W x a) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => A.part a = p)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => ¬ A.part a = p), add_zero]
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [M.parts x a (fun e => ha (M.τ.injective (h.symm.trans e)).symm), map_zero, mul_zero]
    rw [all]
    have := congrFun (congrFun M.unitary u) x
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    rw [show (∑ a, M.W u a * conj (M.W x a)) = ∑ a, M.W u a * star (M.W x a) from rfl, this]
    by_cases hu : u = x <;> simp [h, hu]
  · rw [if_neg (fun e => h e.1)]
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [M.parts x a (by rw [ha]; exact h), map_zero, mul_zero]

/-- **(D1)** `∑_g conj(X_g(x, x')) X_g(u, x') = n⁻¹ [u = x] [part x = τ(part x')]`. -/
theorem basis_inner_col (x x' u : ι) :
    ∑ g, conj (basis M g x x') * basis M g u x' =
      if A.part x = M.τ (A.part x') ∧ u = x then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  have step : ∀ g, conj (basis M g x x') * basis M g u x' =
      (d : ℂ)⁻¹ * ∑ a, ∑ b, conj (M.W x a) * M.W u b * (A.E g b x' * A.E g x' a) := fun g => by
    simp only [basis, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_mul, map_sum, map_inv₀, conj_sqd,
      E_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← sqd_sq (d := d), mul_inv]
    ring
  have inner : ∀ a b, ∑ g, conj (M.W x a) * M.W u b * (A.E g b x' * A.E g x' a) =
      conj (M.W x a) * M.W u b * (if b = a ∧ A.part b = A.part x' then (r : ℂ)⁻¹ else 0) := fun a b => by
    rw [← Finset.mul_sum, sum_E_E]
  have collapse : ∀ a, ∑ b, conj (M.W x a) * M.W u b * (if b = a ∧ A.part b = A.part x' then (r : ℂ)⁻¹ else 0) =
      if A.part a = A.part x' then M.W u a * conj (M.W x a) * (r : ℂ)⁻¹ else 0 := fun a => by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.2 h2
    · exact absurd ⟨rfl, h2⟩ h1
    · simp
  calc ∑ g, conj (basis M g x x') * basis M g u x'
      = ∑ g, (d : ℂ)⁻¹ * ∑ a, ∑ b, conj (M.W x a) * M.W u b * (A.E g b x' * A.E g x' a) :=
        Finset.sum_congr rfl fun g _ => step g
    _ = (d : ℂ)⁻¹ * ∑ a, ∑ b, ∑ g, conj (M.W x a) * M.W u b * (A.E g b x' * A.E g x' a) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = (d : ℂ)⁻¹ * ∑ a, (if A.part a = A.part x' then M.W u a * conj (M.W x a) * (r : ℂ)⁻¹ else 0) := by
        simp only [inner, collapse]
    _ = _ := by
        rw [← Finset.sum_filter, ← Finset.sum_mul, W_part_inner M u x (A.part x'), card_eq A]
        push_cast
        split_ifs <;> simp [mul_inv, mul_comm]

/-- **The passage of the own colour on an element**: `P_{zx}[𝕄] X = n X(x, z) ∑_g conj(X_g(x, z)) X_g`. -/
theorem elt_pass (z x : ι) (c : Fin r → ℂ) :
    elt M (pass M z x *ᵥ c) = ((Fintype.card ι : ℂ) * elt M c x z) • ∑ g, conj (basis M g x z) • basis M g := by
  simp only [elt, pass, mulVec, dotProduct, Matrix.of_apply, Finset.smul_sum, smul_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`(P_{x'x}[𝕄] X)(u, x') = [u = x] X(x, x')`** for every element `X` of the displacement wire. -/
theorem pass_apply_col (x' x u : ι) (c : Fin r → ℂ) :
    elt M (pass M x' x *ᵥ c) u x' = if u = x then elt M c x x' else 0 := by
  rw [elt_pass]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [basis_inner_col M x x' u]
  by_cases hp : A.part x = M.τ (A.part x')
  · by_cases hu : u = x
    · have hn : (Fintype.card ι : ℂ) ≠ 0 := by
        have : Nonempty ι := ⟨x⟩
        exact_mod_cast Fintype.card_ne_zero
      simp only [hp, hu, and_self, ite_true]
      field_simp
    · simp [hp, hu]
  · rw [elt_vanish M c x x' hp]
    simp

/-- `E_0 𝟙 = 𝟙`, and `E_g 𝟙 = 0` for `g ≠ 0`. -/
theorem E_mulVec_one (g : Fin r) :
    A.E g *ᵥ (fun _ : ι => (1 : ℂ)) = if g = 0 then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  have zero : A.E 0 *ᵥ (fun _ : ι => (1 : ℂ)) = fun _ : ι => (1 : ℂ) := by
    funext a
    simp only [mulVec, dotProduct, A.E_zero, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun b => A.part a = A.part b) = Finset.univ.filter fun b => A.part b = A.part a := by
      ext b; simp [eq_comm]
    rw [this, A.part_card]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
    field_simp
  split_ifs with h
  · rw [h, zero]
  · rw [← zero, mulVec_mulVec, A.orth, if_neg h, zero_mulVec]

/-- `X_g 𝟙 = [g = 0] d^{-1/2} 𝟙`. -/
theorem basis_mulVec_one (g : Fin r) :
    basis M g *ᵥ (fun _ : ι => (1 : ℂ)) = if g = 0 then (sqd d)⁻¹ • (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  rw [basis, smul_mulVec, ← mulVec_mulVec, E_mulVec_one]
  split_ifs
  · rw [M.fixOne]
  · rw [mulVec_zero, smul_zero]

/-- **`(P_{zx}[𝕄] X) 𝟙 = X(x, z) 𝟙`** for every element `X` of the displacement wire. -/
theorem pass_mulVec_one (z x : ι) (c : Fin r → ℂ) :
    elt M (pass M z x *ᵥ c) *ᵥ (fun _ : ι => (1 : ℂ)) = elt M c x z • (fun _ : ι => (1 : ℂ)) := by
  rw [elt_pass, smul_mulVec, Matrix.sum_mulVec]
  simp only [smul_mulVec, basis_mulVec_one, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases hp : A.part x = M.τ (A.part z)
  · have hx : basis M 0 x z = (sqd d)⁻¹ * (r : ℂ)⁻¹ := by
      rw [basis, Matrix.smul_apply, WE_zero, if_pos hp, smul_eq_mul]
    rw [hx, smul_smul, smul_smul]
    congr 1
    have hd : sqd d * sqd d = (d : ℂ) := sqd_sq
    simp only [map_mul, map_inv₀, conj_sqd, Complex.conj_natCast]
    rw [card_eq A]
    push_cast
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
    have hdd : (d : ℂ) ≠ 0 := by
      have : 0 < d := Fin.pos (A.part x)
      exact_mod_cast this.ne'
    have hs : sqd d ≠ 0 := fun h => by rw [h, zero_mul] at hd; exact hdd hd.symm
    field_simp
    rw [pow_two, hd]; ring
  · rw [elt_vanish M c x z hp]
    simp

end SymPlGH.Paper.StepsDisplacement
