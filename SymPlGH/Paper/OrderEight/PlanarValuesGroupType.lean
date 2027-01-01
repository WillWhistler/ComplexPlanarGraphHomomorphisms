module

public import SymPlGH.Paper.OrderEight.PlanarValuesHadamard

/-!
# No matrix of bicharacter form has the values of the matrix of order eight on plane multigraphs

A matrix `D` on colours `C` has the bicharacter form on a finite abelian group `A` if
`D(x, x') = c θ(x) θ(x') b(a(x), a(x'))` for a bijection `a : C → A`, a nondegenerate symmetric
bicharacter `b` of `A`, a nonzero scalar `c` and nonzero numbers `θ(x)`. This is the comparison of
Section 50.6 (matrices of group type), used in the proof of
Lemma 46.4: no such matrix has the values of the matrix `C` of order eight on every plane
multigraph.

The proof uses two plane multigraphs besides those of part (a) of Lemma 46.4: the cycle of length
four with doubled edges, alternately conjugate. Its value is `∑_{a,b} |P(a,b)|²` with
`P(a,b) = ∑_y D(a,y)² conj(D(y,b))²`. For `C` it is `1024`. For `D`, whose entries are fourth
roots of unity by part (a), `b` takes values in the fourth roots of unity, and the value is
`512 |A[2]|`, where `A[2]` is the subgroup of the elements of order dividing two. So `|A[2]| = 2`.
But `A` has order eight and exponent dividing four, so `x ↦ 2x` maps `A` into `A[2]` with kernel
`A[2]`, and `8 ≤ |A[2]|²`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example

/-- A **nondegenerate symmetric bicharacter** of an abelian group, with complex values:
multiplicative in the first argument, symmetric, nowhere zero, and trivial against every element
only at `0`. -/
structure IsNondegenerateSymmetricBicharacter {A : Type} [AddCommGroup A] (b : A → A → ℂ) :
    Prop where
  map_add_left : ∀ x x' y, b (x + x') y = b x y * b x' y
  symm : ∀ x y, b x y = b y x
  ne_zero : ∀ x y, b x y ≠ 0
  nondegenerate : ∀ x, (∀ y, b x y = 1) → x = 0

/-- A matrix has the **bicharacter form** on the abelian group `A` if
`D(x, x') = c θ(x) θ(x') b(a(x), a(x'))` for a bijection `a` of the colours with `A`, a
nondegenerate symmetric bicharacter `b`, a nonzero scalar `c` and nonzero numbers `θ(x)`. -/
def HasBicharacterForm {C : Type} (D : Matrix C C ℂ) (A : Type) [AddCommGroup A] : Prop :=
  ∃ (a : C ≃ A) (b : A → A → ℂ) (c : ℂ) (θ : C → ℂ), IsNondegenerateSymmetricBicharacter b ∧
    c ≠ 0 ∧ (∀ x, θ x ≠ 0) ∧ ∀ x x', D x x' = c * θ x * θ x' * b (a x) (a x')

namespace IsNondegenerateSymmetricBicharacter

variable {A : Type} [AddCommGroup A] {b : A → A → ℂ} (hb : IsNondegenerateSymmetricBicharacter b)
include hb

theorem map_add_right (x y y' : A) : b x (y + y') = b x y * b x y' := by
  rw [hb.symm, hb.map_add_left, hb.symm y, hb.symm y']

theorem zero_left (y : A) : b 0 y = 1 := by
  have h := hb.map_add_left 0 0 y
  rw [add_zero] at h
  have h' : b 0 y * 1 = b 0 y * b 0 y := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ (hb.ne_zero 0 y) h').symm

theorem zero_right (x : A) : b x 0 = 1 := by
  rw [hb.symm]; exact hb.zero_left x

theorem nsmul_left (n : ℕ) (x y : A) : b (n • x) y = b x y ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, hb.zero_left]
  | succ n ih => rw [succ_nsmul, hb.map_add_left, ih, pow_succ]

/-- **Orthogonality of the characters** `b(h, ·)`. -/
theorem sum_right [Fintype A] [DecidableEq A] (h : A) :
    ∑ g, b h g = if h = 0 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp [hb.zero_left]
  · obtain ⟨g₀, hg₀⟩ : ∃ g₀, b h g₀ ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact h0 (hb.nondegenerate h hcon)
    have hS : ∑ g, b h g = (∑ g, b h g) * b h g₀ := by
      rw [Finset.sum_mul]
      exact (Fintype.sum_equiv (Equiv.addRight g₀) (fun g => b h g * b h g₀) (fun g => b h g)
        fun g => by rw [Equiv.coe_addRight, hb.map_add_right]).symm
    have h1 : (∑ g, b h g) * (1 - b h g₀) = 0 := by
      rw [mul_sub, mul_one, ← hS, sub_self]
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr (Ne.symm hg₀))

end IsNondegenerateSymmetricBicharacter

/-! ### The matrix of order eight -/

theorem ipow_two_mul (k : ZMod 4) :
    ipow (2 * k) = ((if 2 * k = 0 then 1 else -1 : ℤ) : GaussianRat) := by
  have h2 : ∀ l : ZMod 4, ¬ 2 * l = 0 → 2 * l = 2 := by decide
  split_ifs with hk
  · rw [hk]; simp [ipow]
  · rw [h2 k hk, ipow_two]; simp

/-- The sign `C(x, y)²`. -/
def squareSign (a c : Fin 8) : ℤ := if 2 * exponent a c = 0 then 1 else -1

theorem orderEightComplex_sq (a c : Fin 8) :
    orderEightComplex a c ^ 2 = (squareSign a c : ℂ) := by
  rw [orderEightComplex, ← map_pow, show orderEight a c = ipow (exponent a c) from rfl, sq,
    ← ipow_add, ← two_mul, ipow_two_mul, squareSign, map_intCast]

theorem sum_squareSign_gram :
    ∑ a : Fin 8, ∑ b : Fin 8, (∑ c : Fin 8, squareSign a c * squareSign c b) ^ 2 = 1024 := by
  decide

/-- The cycle of length four with doubled edges, alternately conjugate, has the value `1024` for
the matrix of order eight. -/
theorem sum_conjProduct_orderEightComplex_sq :
    ∑ a, ∑ b, conjProduct (fun a b => orderEightComplex a b ^ 2) a b *
      starRingEnd ℂ (conjProduct (fun a b => orderEightComplex a b ^ 2) a b) = 1024 := by
  have hP : ∀ a b, conjProduct (fun a b => orderEightComplex a b ^ 2) a b =
      ((∑ c, squareSign a c * squareSign c b : ℤ) : ℂ) := by
    intro a b
    simp only [conjProduct, orderEightComplex_sq, map_intCast, Int.cast_sum, Int.cast_mul]
  simp only [hP, map_intCast, ← sq]
  have := congrArg (fun z : ℤ => (z : ℂ)) sum_squareSign_gram
  push_cast at this ⊢
  exact this

/-! ### Groups of order eight -/

/-- An abelian group of order eight and exponent dividing four has at least four elements of
order dividing two. -/
theorem card_twoTorsion_ne_two {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = 8) (h4 : ∀ g : A, 4 • g = 0) :
    (Finset.univ.filter fun g : A => 2 • g = 0).card ≠ 2 := by
  intro h2
  let f : A →+ A := nsmulAddMonoidHom 2
  have hker : Nat.card f.ker = 2 := by
    rw [← h2, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [f])
  have hle : f.range ≤ f.ker := by
    rintro _ ⟨g, rfl⟩
    simp only [AddMonoidHom.mem_ker, f, nsmulAddMonoidHom_apply, smul_smul]
    exact h4 g
  have hcard := AddSubgroup.card_ker_mul_card_range f
  have hr := AddSubgroup.card_le_of_le hle
  rw [hker] at hcard
  rw [Nat.card_eq_fintype_card (α := A), hA] at hcard
  rw [hker] at hr
  have : Nat.card f.range * 2 ≤ 2 * 2 := Nat.mul_le_mul_right 2 hr
  omega

/-! ### The comparison -/

section Comparison

variable {C A : Type} [Fintype C] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- **No matrix of bicharacter form has the values of the matrix of order eight on plane
multigraphs** (Section 50.6, matrices of group type, as used for Lemma 46.4): for every
finite abelian group `A`, no matrix of the bicharacter form on `A` has the value `Z_C(G)` on every
plane multigraph `G`. -/
theorem not_hasPlanarValuesOf_orderEight_of_bicharacterForm {D : Matrix C C ℂ}
    (hD : HasBicharacterForm D A) : ¬ HasPlanarValuesOf D orderEightComplex := by
  intro h
  obtain ⟨α, b, c, θ, hb, hc, hθ, hform⟩ := hD
  have hroot := pow_four_eq_one_of_hasPlanarValuesOf h
  have hcardC := card_eq_eight_of_hasPlanarValuesOf h
  have hcardA : Fintype.card A = 8 := by rw [← Fintype.card_congr α, hcardC]
  set x₀ := α.symm 0 with hx₀
  have hαx₀ : α x₀ = 0 := α.apply_symm_apply 0
  have hsymm : ∀ x y, D x y = D y x := by
    intro x y; rw [hform, hform, hb.symm (α x)]; ring
  -- `D(x, y) D(x₀, x₀) = D(x, x₀) D(x₀, y) b(a(x), a(y))`
  have hkey : ∀ x y, D x y * D x₀ x₀ = D x x₀ * D x₀ y * b (α x) (α y) := by
    intro x y
    rw [hform, hform, hform, hform, hαx₀]
    simp only [hb.zero_left, hb.zero_right]
    ring
  have hb4 : ∀ g g', b g g' ^ 4 = 1 := by
    intro g g'
    have := congrArg (· ^ 4) (hkey (α.symm g) (α.symm g'))
    simp only [mul_pow, hroot, one_mul, Equiv.apply_symm_apply] at this
    exact this.symm
  have hexp : ∀ g : A, 4 • g = 0 := fun g =>
    hb.nondegenerate _ fun g' => by rw [hb.nsmul_left, hb4]
  have hkey' : ∀ x y, D x y * D x₀ x₀ = D x x₀ * D y x₀ * b (α x) (α y) := by
    intro x y; rw [hkey, hsymm x₀ y]
  -- `D(a,y)² D(b,y)² = D(a,x₀)² D(b,x₀)² b(2(a(a) + a(b)), a(y))`
  have hterm : ∀ a b' y, D a y ^ 2 * D b' y ^ 2 =
      D a x₀ ^ 2 * D b' x₀ ^ 2 * b (2 • (α a + α b')) (α y) := by
    intro a b' y
    rw [smul_add, hb.map_add_left, hb.nsmul_left, hb.nsmul_left]
    have k1 := hkey' a y
    have k2 := hkey' b' y
    have hw := hroot x₀ x₀
    have huy := hroot y x₀
    linear_combination (-(D a y ^ 2 * D b' y ^ 2)) * hw +
      ((D a y * D x₀ x₀ + D a x₀ * D y x₀ * b (α a) (α y)) * (D b' y * D x₀ x₀) ^ 2) * k1 +
      ((D a x₀ * D y x₀ * b (α a) (α y)) ^ 2 *
        (D b' y * D x₀ x₀ + D b' x₀ * D y x₀ * b (α b') (α y))) * k2 +
      (D a x₀ ^ 2 * D b' x₀ ^ 2 * b (α a) (α y) ^ 2 * b (α b') (α y) ^ 2) * huy
  have hconjsq : ∀ z : ℂ, z ^ 4 = 1 → starRingEnd ℂ (z ^ 2) = z ^ 2 := by
    intro z hz
    rw [map_pow, conj_eq_pow_three hz]
    linear_combination z ^ 2 * hz
  -- the Gram matrix of the squared entries
  have hP : ∀ a b', conjProduct (fun x y => D x y ^ 2) a b' =
      D a x₀ ^ 2 * D b' x₀ ^ 2 *
        (if 2 • (α a + α b') = 0 then (8 : ℂ) else 0) := by
    intro a b'
    simp only [conjProduct]
    rw [Finset.sum_congr rfl fun y _ => by rw [hconjsq _ (hroot y b'), hsymm y b', hterm],
      ← Finset.mul_sum, Fintype.sum_equiv α (fun y => b (2 • (α a + α b')) (α y))
        (fun g => b (2 • (α a + α b')) g) (fun _ => rfl),
      hb.sum_right, hcardA]
    simp
  have hPP : ∀ a b', conjProduct (fun x y => D x y ^ 2) a b' *
      starRingEnd ℂ (conjProduct (fun x y => D x y ^ 2) a b') =
        if 2 • (α a + α b') = 0 then (64 : ℂ) else 0 := by
    intro a b'
    rw [hP, map_mul, map_mul, hconjsq _ (hroot a x₀), hconjsq _ (hroot b' x₀)]
    have ha := hroot a x₀
    have hb' := hroot b' x₀
    split_ifs
    · rw [map_ofNat]
      linear_combination (64 * D b' x₀ ^ 4) * ha + 64 * hb'
    · simp
  -- the value of the doubled square for `D`
  have hsumD : ∑ a, ∑ b', conjProduct (fun x y => D x y ^ 2) a b' *
      starRingEnd ℂ (conjProduct (fun x y => D x y ^ 2) a b') =
        512 * ((Finset.univ.filter fun g : A => 2 • g = 0).card : ℂ) := by
    simp only [hPP]
    have hinner : ∀ a, (∑ b', if 2 • (α a + α b') = 0 then (64 : ℂ) else 0) =
        64 * ((Finset.univ.filter fun g : A => 2 • g = 0).card : ℂ) := by
      intro a
      rw [Fintype.sum_equiv (α.trans (Equiv.addLeft (α a)))
        (fun b' => if 2 • (α a + α b') = 0 then (64 : ℂ) else 0)
        (fun g => if 2 • g = 0 then (64 : ℂ) else 0) (fun _ => rfl)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    simp only [hinner, Finset.sum_const, Finset.card_univ, hcardC, nsmul_eq_mul]
    push_cast
    ring
  have h1024 := (h.pow 2).sum_conjProduct_eq
  rw [hsumD, sum_conjProduct_orderEightComplex_sq] at h1024
  have h2 : (Finset.univ.filter fun g : A => 2 • g = 0).card = 2 := by
    have : ((Finset.univ.filter fun g : A => 2 • g = 0).card : ℂ) = 2 := by
      linear_combination h1024 / 512
    exact_mod_cast this
  exact card_twoTorsion_ne_two hcardA hexp h2

end Comparison

end SymPlGH.Paper.OrderEight
