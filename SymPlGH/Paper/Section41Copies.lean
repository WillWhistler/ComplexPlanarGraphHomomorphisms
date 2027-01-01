module

public import SymPlGH.Decision.Arithmetic.CycField
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Fewer twisted copies do not test torsion (Lemma 41.4)

Let `N` be a positive even integer and `K = ℚ(ζ_N)` (`cycField N`). A *linear form on `k` twisted
copies* is a function of two elements of `K`
`P(z, z') = ∑_S c_S ∏_{i ∈ S} g_i(z) ∏_{i ∉ S} g_i(z')`, the sum over the subsets `S` of
`{1, …, k}`, with field homomorphisms `g_1, …, g_k` of `K` (every automorphism is one) and complex
coefficients `c_S` (`twistedForm`, `IsTwistedForm`). It *vanishes on torsion* if `P(z, z') = 0`
whenever `z = 0`, or `z' = 0`, or `z / z'` is a root of unity (`VanishesOnTorsion`).

* `twistedForm_rat`: (a) if `k ≤ 3`, then `P(z, z') = 0` for all rational `z, z'`
  (`twistedForm_two_one`: in particular `P(2, 1) = 0`).
* `twistedForm_cubic`: (b) if `3 ∣ N` and `k ≤ 5`, then for every primitive cube root of unity
  `ω` of `K`, `P(z, z') = 0` for all nonzero `z, z'` of `ℚ(ω)` (`InCubic`) with `|z| = |z'|`;
  in particular `P(3 + ω, 3 + ω²) = 0` (`twistedForm_cube_root`), and `(3 + ω)/(3 + ω²)` is not a
  root of unity.
* `exists_primitive_cube_root`: if `3 ∣ N`, then `K` contains a primitive cube root of unity.
* `lemma_41_4`: the lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.TwistedCopies

open SymPlGH.Decision.Arithmetic Polynomial
open scoped Classical

variable {N k : ℕ}

/-- **A linear form on `k` twisted copies**:
`P(z, z') = ∑_S c_S ∏_{i ∈ S} g_i(z) ∏_{i ∉ S} g_i(z')`, read in `ℂ`. -/
def twistedForm (g : Fin k → (cycField N →+* cycField N)) (c : Finset (Fin k) → ℂ)
    (z z' : cycField N) : ℂ :=
  ∑ S : Finset (Fin k),
    c S * (∏ i ∈ S, ((g i z : cycField N) : ℂ)) * ∏ i ∈ Sᶜ, ((g i z' : cycField N) : ℂ)

/-- `P` is a linear form on `k` twisted copies, over `ℚ(ζ_N)`. -/
def IsTwistedForm (N k : ℕ) (P : cycField N → cycField N → ℂ) : Prop :=
  ∃ (g : Fin k → (cycField N →+* cycField N)) (c : Finset (Fin k) → ℂ), P = twistedForm g c

/-- An element of `ℚ(ζ_N)` lies in `ℚ(ω)`: it is `p + q ω` with rational `p`, `q`. -/
def InCubic (ω x : cycField N) : Prop := ∃ p q : ℚ, x = (p : cycField N) + (q : cycField N) * ω

/-- An element of `ℚ(ζ_N)` is a root of unity. -/
def IsRootOfUnity (x : cycField N) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = 1

/-- `P` **vanishes on torsion**: `P(z, z') = 0` whenever `z = 0`, or `z' = 0`, or `z / z'` is a
root of unity. -/
def VanishesOnTorsion (P : cycField N → cycField N → ℂ) : Prop :=
  ∀ z z' : cycField N, (z = 0 ∨ z' = 0 ∨ IsRootOfUnity (z / z')) → P z z' = 0

/-- At two numbers fixed by every twist, the form is a binary form in them. -/
theorem twistedForm_of_fixed (g : Fin k → (cycField N →+* cycField N)) (c : Finset (Fin k) → ℂ)
    {z z' : cycField N} (hz : ∀ i, g i z = z) (hz' : ∀ i, g i z' = z') :
    twistedForm g c z z' =
      ∑ S : Finset (Fin k), c S * (z : ℂ) ^ S.card * (z' : ℂ) ^ (k - S.card) := by
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [hz, hz', Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- **Lemma 41.4(a).** A linear form on at most three twisted copies that vanishes on torsion
vanishes at every pair of rational numbers. -/
theorem twistedForm_rat {P : cycField N → cycField N → ℂ} (hP : IsTwistedForm N k P)
    (hv : VanishesOnTorsion P) (hk : k ≤ 3) (z z' : ℚ) : P (z : cycField N) (z' : cycField N) = 0 := by
  obtain ⟨g, c, rfl⟩ := hP
  have fixq : ∀ (q : ℚ) i, g i (q : cycField N) = q := fun q i => map_ratCast _ q
  have fix : ∀ (x : cycField N), (x = 0 ∨ x = 1 ∨ x = -1) → ∀ i, g i x = x := by
    rintro x (rfl | rfl | rfl) i
    · exact map_zero _
    · exact map_one _
    · rw [map_neg, map_one]
  have h01 := hv 0 1 (Or.inl rfl)
  have h10 := hv 1 0 (Or.inr (Or.inl rfl))
  have h11 := hv 1 1 (Or.inr (Or.inr ⟨1, one_pos, by simp⟩))
  have h1m := hv 1 (-1) (Or.inr (Or.inr ⟨2, two_pos, by norm_num⟩))
  rw [twistedForm_of_fixed g c (fix 0 (by simp)) (fix 1 (by simp))] at h01
  rw [twistedForm_of_fixed g c (fix 1 (by simp)) (fix 0 (by simp))] at h10
  rw [twistedForm_of_fixed g c (fix 1 (by simp)) (fix 1 (by simp))] at h11
  rw [twistedForm_of_fixed g c (fix 1 (by simp)) (fix (-1) (by simp))] at h1m
  rw [twistedForm_of_fixed g c (fixq z) (fixq z')]
  have cz : ((z : cycField N) : ℂ) = (z : ℂ) := map_ratCast (cycField N).val z
  have cz' : ((z' : cycField N) : ℂ) = (z' : ℂ) := map_ratCast (cycField N).val z'
  rw [cz, cz']
  set x : ℂ := (z : ℂ)
  set y : ℂ := (z' : ℂ)
  obtain ⟨α, β, γ, δ, key⟩ : ∃ α β γ δ : ℂ, ∀ j ≤ k,
      x ^ j * y ^ (k - j) = α * 0 ^ j + β * 0 ^ (k - j) + γ + δ * (-1) ^ (k - j) := by
    interval_cases k
    · exact ⟨1, 0, 0, 0, fun j hj => by interval_cases j; norm_num⟩
    · exact ⟨y, x, 0, 0, fun j hj => by interval_cases j <;> simp⟩
    · exact ⟨y ^ 2 - x * y, x ^ 2 - x * y, x * y, 0, fun j hj => by
        interval_cases j <;> simp⟩
    · exact ⟨y ^ 3 - x ^ 2 * y, x ^ 3 - x * y ^ 2, (x * y ^ 2 + x ^ 2 * y) / 2,
        (x * y ^ 2 - x ^ 2 * y) / 2, fun j hj => by interval_cases j <;> simp <;> ring⟩
  have hS : ∀ S : Finset (Fin k), S.card ≤ k := fun S =>
    (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  have expand : ∑ S : Finset (Fin k), c S * x ^ S.card * y ^ (k - S.card) =
      α * ∑ S : Finset (Fin k), c S * ((0 : cycField N) : ℂ) ^ S.card *
          ((1 : cycField N) : ℂ) ^ (k - S.card) +
        β * ∑ S : Finset (Fin k), c S * ((1 : cycField N) : ℂ) ^ S.card *
          ((0 : cycField N) : ℂ) ^ (k - S.card) +
        γ * ∑ S : Finset (Fin k), c S * ((1 : cycField N) : ℂ) ^ S.card *
          ((1 : cycField N) : ℂ) ^ (k - S.card) +
        δ * ∑ S : Finset (Fin k), c S * ((1 : cycField N) : ℂ) ^ S.card *
          ((-1 : cycField N) : ℂ) ^ (k - S.card) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, key S.card (hS S)]
    push_cast
    ring
  rw [expand, h01, h10, h11, h1m]
  ring

/-- In particular `P(2, 1) = 0`. -/
theorem twistedForm_two_one {P : cycField N → cycField N → ℂ} (hP : IsTwistedForm N k P)
    (hv : VanishesOnTorsion P) (hk : k ≤ 3) : P 2 1 = 0 := by
  have := twistedForm_rat hP hv hk 2 1
  simpa using this

/-- A field homomorphism of `ℚ(ζ_N)` fixes a primitive cube root of unity or sends it to its
square. -/
theorem map_cube_root (f : cycField N →+* cycField N) {ω : cycField N}
    (hω : IsPrimitiveRoot ω 3) : f ω = ω ∨ f ω = ω ^ 2 := by
  have h := hω.map_of_injective f.injective
  obtain ⟨j, hj, hj'⟩ := hω.eq_pow_of_pow_eq_one h.pow_eq_one
  interval_cases j
  · exact absurd (by simpa using hj'.symm) (h.ne_one (by norm_num))
  · exact Or.inl (by simpa using hj'.symm)
  · exact Or.inr hj'.symm

/-- If `3 ∣ N`, then `ℚ(ζ_N)` contains a primitive cube root of unity. -/
theorem exists_primitive_cube_root (hN : 0 < N) (h3 : 3 ∣ N) :
    ∃ ω : cycField N, IsPrimitiveRoot ω 3 := by
  obtain ⟨m, rfl⟩ := h3
  refine ⟨⟨zetaC (3 * m) ^ m, pow_mem (zetaC_mem _) _⟩, ?_⟩
  have h : IsPrimitiveRoot (zetaC (3 * m) ^ m) 3 :=
    (zetaC_primitive hN).pow hN (by ring)
  exact (IsPrimitiveRoot.map_iff_of_injective (f := (cycField (3 * m)).val)
    Subtype.val_injective).1 h

/-- The value of a product over `S` of a factor that takes one of two values. -/
theorem prod_ite_two (S : Finset (Fin k)) (p : Fin k → Prop) [DecidablePred p] (x y : ℂ) :
    ∏ i ∈ S, (if p i then x else y) = x ^ (S.filter p).card * y ^ (S.filter fun i => ¬ p i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

/-- The general vanishing of Lemma 41.4(b), from the vanishing at the sixth roots of unity. -/
theorem twistedForm_eq_zero_of_cubic {P : cycField N → cycField N → ℂ} (hP : IsTwistedForm N k P)
    (hv : VanishesOnTorsion P) (hk : k ≤ 5) {ω : cycField N} (hω : IsPrimitiveRoot ω 3)
    (hw3 : (ω : ℂ) ^ 3 = 1) (hw1 : (ω : ℂ) ≠ 1) (hw2 : (ω : ℂ) ^ 2 + ω + 1 = 0)
    (hwconj : (starRingEnd ℂ) (ω : ℂ) = (ω : ℂ) ^ 2) (z z' : cycField N)
    (hz : InCubic ω z) (hz' : InCubic ω z') (hz0 : z ≠ 0) (hz0' : z' ≠ 0)
    (hnorm : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖) : P z z' = 0 := by
  set w : ℂ := (ω : ℂ) with hwdef
  obtain ⟨g, c, rfl⟩ := hP
  -- the twists that move `ω`
  let T : Fin k → Prop := fun i => g i ω ≠ ω
  have hT : ∀ i, T i → g i ω = ω ^ 2 := fun i hi => (map_cube_root (g i) hω).resolve_left hi
  have hnT : ∀ i, ¬ T i → g i ω = ω := fun i hi => not_not.1 hi
  set e : ℂ := -w with hedef
  have he6 : e ^ 6 = 1 := by rw [hedef]; linear_combination (w ^ 3 + 1) * hw3
  have he5 : e ^ 5 = -w ^ 2 := by rw [hedef]; linear_combination (-w ^ 2) * hw3
  have imgE : ∀ (j : ℕ) i, ((g i ((-ω) ^ j) : cycField N) : ℂ) = if T i then (e ^ 5) ^ j else e ^ j := by
    intro j i
    split_ifs with hi
    · rw [map_pow, map_neg, hT i hi, he5, IntermediateField.coe_pow, IntermediateField.coe_neg,
        IntermediateField.coe_pow]
    · rw [map_pow, map_neg, hnT i hi, hedef, IntermediateField.coe_pow, IntermediateField.coe_neg]
  -- the exponents
  let m : Finset (Fin k) → ℕ := fun S =>
    (S.filter fun i => ¬ T i).card + (Sᶜ.filter T).card
  let m' : Finset (Fin k) → ℕ := fun S =>
    (S.filter T).card + (Sᶜ.filter fun i => ¬ T i).card
  have hmm' : ∀ S, m S + m' S = k := by
    intro S
    have h1 := Finset.card_filter_add_card_filter_not (s := S) T
    have h2 := Finset.card_filter_add_card_filter_not (s := Sᶜ) T
    have h3 := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at h3
    simp only [m, m']
    omega
  have hmk : ∀ S, m S ≤ k := fun S => by have := hmm' S; omega
  -- the polynomial `R(x) = ∑_S c_S x^{m(S)}`
  let R : ℂ[X] := ∑ S : Finset (Fin k), C (c S) * X ^ m S
  have hRdeg : R.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (hmk S)
  have hReval : ∀ x : ℂ, R.eval x = ∑ S : Finset (Fin k), c S * x ^ m S := by
    intro x
    simp only [R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hT2 : ∀ S : Finset (Fin k), (Finset.univ.filter T).card = (S.filter T).card + (Sᶜ.filter T).card := by
    intro S
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_compl_right))]
    congr 1
    ext i; by_cases hi : i ∈ S <;> simp [hi]
  -- `R` vanishes at the sixth roots of unity
  have hRroot : ∀ j : ℕ, R.eval (e ^ j) = 0 := by
    intro j
    have h0 := hv ((-ω) ^ j) 1 (Or.inr (Or.inr ⟨6, by norm_num, by
      rw [div_one, ← pow_mul, mul_comm, pow_mul]
      have : (-ω) ^ 6 = 1 := by
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, neg_pow, hω.pow_eq_one]; norm_num
      rw [this, one_pow]⟩))
    unfold twistedForm at h0
    have hterm : ∀ S : Finset (Fin k), (e ^ j) ^ (Finset.univ.filter T).card *
        (c S * (∏ i ∈ S, ((g i ((-ω) ^ j) : cycField N) : ℂ)) *
          ∏ i ∈ Sᶜ, ((g i 1 : cycField N) : ℂ)) = c S * (e ^ j) ^ m S := by
      intro S
      simp only [imgE, map_one, IntermediateField.coe_one, Finset.prod_const_one, mul_one]
      rw [prod_ite_two, hT2 S]
      simp only [m]
      have h5 : ∀ n : ℕ, ((e ^ 5) ^ j) ^ n = (e ^ j) ^ (5 * n) := fun n => by
        rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      have h6 : ∀ n : ℕ, (e ^ j) ^ (6 * n) = 1 := fun n => by
        rw [← pow_mul, show j * (6 * n) = 6 * (j * n) by ring, pow_mul, he6, one_pow]
      rw [h5]
      calc (e ^ j) ^ ((S.filter T).card + (Sᶜ.filter T).card) *
            (c S * ((e ^ j) ^ (5 * (S.filter T).card) * (e ^ j) ^ (S.filter fun i => ¬ T i).card))
          = c S * ((e ^ j) ^ (6 * (S.filter T).card) *
              (e ^ j) ^ ((S.filter fun i => ¬ T i).card + (Sᶜ.filter T).card)) := by ring
        _ = c S * (e ^ j) ^ ((S.filter fun i => ¬ T i).card + (Sᶜ.filter T).card) := by
          rw [h6, one_mul]
    rw [hReval, ← Finset.sum_congr rfl fun S _ => hterm S, ← Finset.mul_sum, h0, mul_zero]
  have hR0 : R = 0 := by
    have hprim : IsPrimitiveRoot e 6 := by
      refine IsPrimitiveRoot.mk_of_lt e (by norm_num) he6 fun l hl hl6 h => ?_
      rw [hedef] at h
      interval_cases l
      · have : w = -1 := by linear_combination -h
        rw [this] at hw2; norm_num at hw2
      · have h' : w ^ 2 = 1 := by linear_combination h
        have : w = -2 := by linear_combination hw2 - h'
        rw [this] at h'; norm_num at h'
      · have : (-w) ^ 3 = -1 := by rw [neg_pow, hw3]; norm_num
        rw [this] at h; norm_num at h
      · apply hw1
        linear_combination h - w * hw3
      · have h' : w ^ 2 = -1 := by linear_combination -h - w ^ 2 * hw3
        have : w = 0 := by linear_combination hw2 - h'
        rw [this] at hw3; norm_num at hw3
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R
      (f := fun j : Fin 6 => e ^ (j : ℕ)) ?_ (fun j => hRroot j) ?_
    · intro i j hij
      exact Fin.ext (hprim.pow_inj i.2 j.2 hij)
    · simp only [Fintype.card_fin]; omega
  -- the value at `(z, z')`
  set Z : ℂ := (z : ℂ) with hZdef
  set Z' : ℂ := (z' : ℂ) with hZ'def
  have img : ∀ (x : cycField N), InCubic ω x → ∀ i,
      ((g i x : cycField N) : ℂ) = if T i then (starRingEnd ℂ) (x : ℂ) else (x : ℂ) := by
    rintro x ⟨p, q, rfl⟩ i
    have hp : ((p : cycField N) : ℂ) = (p : ℂ) := map_ratCast (cycField N).val p
    have hq : ((q : cycField N) : ℂ) = (q : ℂ) := map_ratCast (cycField N).val q
    have hpq : ((((p : cycField N) + (q : cycField N) * ω) : cycField N) : ℂ) =
        (p : ℂ) + (q : ℂ) * w := by
      rw [IntermediateField.coe_add, IntermediateField.coe_mul, hp, hq]
    split_ifs with hi
    · rw [map_add, map_mul, map_ratCast, map_ratCast, hT i hi, hpq, map_add, map_mul,
        map_ratCast, map_ratCast, hwconj, IntermediateField.coe_add, IntermediateField.coe_mul,
        IntermediateField.coe_pow, hp, hq]
    · rw [map_add, map_mul, map_ratCast, map_ratCast, hnT i hi]
  have hZ0 : Z ≠ 0 := fun h => hz0 (Subtype.val_injective h)
  have hZ0' : Z' ≠ 0 := fun h => hz0' (Subtype.val_injective h)
  set ρ : ℂ := (Complex.normSq Z : ℂ) with hρdef
  have hρ : (starRingEnd ℂ) Z * Z = ρ := by rw [mul_comm, Complex.mul_conj]
  have hρ' : (starRingEnd ℂ) Z' * Z' = ρ := by
    rw [mul_comm, Complex.mul_conj, hρdef, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hnorm]
  set W : ℂ := Z / Z' with hWdef
  have hZW : Z = W * Z' := by rw [hWdef, div_mul_cancel₀ _ hZ0']
  have hnT2 : ∀ S : Finset (Fin k), (Finset.univ.filter fun i => ¬ T i).card =
      (S.filter fun i => ¬ T i).card + (Sᶜ.filter fun i => ¬ T i).card := by
    intro S
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_compl_right))]
    congr 1
    ext i; by_cases hi : i ∈ S <;> simp [hi]
  unfold twistedForm
  have hterm : ∀ S : Finset (Fin k),
      c S * (∏ i ∈ S, ((g i z : cycField N) : ℂ)) * (∏ i ∈ Sᶜ, ((g i z' : cycField N) : ℂ)) *
        Z ^ (Finset.univ.filter T).card =
      ρ ^ (Finset.univ.filter T).card * Z' ^ (Finset.univ.filter fun i => ¬ T i).card *
        (c S * W ^ m S) := by
    intro S
    simp only [img z hz, img z' hz']
    rw [prod_ite_two, prod_ite_two, hT2 S, hnT2 S]
    simp only [m]
    set a1 := (S.filter fun i => ¬ T i).card
    set b1 := (S.filter T).card
    set c1 := (Sᶜ.filter fun i => ¬ T i).card
    set d1 := (Sᶜ.filter T).card
    calc c S * ((starRingEnd ℂ) Z ^ b1 * Z ^ a1) * ((starRingEnd ℂ) Z' ^ d1 * Z' ^ c1) *
          Z ^ (b1 + d1)
        = c S * ((starRingEnd ℂ) Z * Z) ^ b1 * Z ^ a1 * Z ^ d1 *
            (starRingEnd ℂ) Z' ^ d1 * Z' ^ c1 := by ring
      _ = c S * ρ ^ b1 * (W * Z') ^ a1 * (W * Z') ^ d1 *
            (starRingEnd ℂ) Z' ^ d1 * Z' ^ c1 := by rw [hρ, ← hZW]
      _ = c S * ρ ^ b1 * W ^ (a1 + d1) * ((starRingEnd ℂ) Z' * Z') ^ d1 * Z' ^ (a1 + c1) := by
          ring
      _ = ρ ^ (b1 + d1) * Z' ^ (a1 + c1) * (c S * W ^ (a1 + d1)) := by rw [hρ']; ring
  have hsum : (∑ S : Finset (Fin k), c S * (∏ i ∈ S, ((g i z : cycField N) : ℂ)) *
      (∏ i ∈ Sᶜ, ((g i z' : cycField N) : ℂ))) * Z ^ (Finset.univ.filter T).card = 0 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun S _ => hterm S, ← Finset.mul_sum, ← hReval, hR0,
      eval_zero, mul_zero]
  rcases mul_eq_zero.1 hsum with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff'.1 h).1 hZ0

/-- **Lemma 41.4(b).** A linear form on at most five twisted copies that vanishes on torsion
vanishes at every pair of nonzero numbers of `ℚ(ω)` of equal absolute value, `ω` a primitive cube
root of unity; in particular at `(3 + ω, 3 + ω²)`, and `(3 + ω)/(3 + ω²)` is not a root of
unity. -/
theorem twistedForm_cubic {P : cycField N → cycField N → ℂ} (hP : IsTwistedForm N k P)
    (hv : VanishesOnTorsion P) (hk : k ≤ 5) {ω : cycField N} (hω : IsPrimitiveRoot ω 3) :
    (∀ z z' : cycField N, InCubic ω z → InCubic ω z' → z ≠ 0 → z' ≠ 0 →
      ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ → P z z' = 0) ∧
    P (3 + ω) (3 + ω ^ 2) = 0 ∧ ¬ IsRootOfUnity ((3 + ω) / (3 + ω ^ 2)) := by
  -- the numbers in `ℂ`
  set w : ℂ := (ω : ℂ) with hwdef
  have hw3 : w ^ 3 = 1 := by rw [hwdef, ← IntermediateField.coe_pow, hω.pow_eq_one]; rfl
  have hw1 : w ≠ 1 := by
    intro h
    apply hω.ne_one (by norm_num)
    exact Subtype.val_injective (by simpa [hwdef] using h)
  have hw2 : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hw1
    · exact h
  set a : ℂ := 3 + w with hadef
  set a' : ℂ := 3 + w ^ 2 with ha'def
  have haa' : a * a' = 7 := by rw [hadef, ha'def]; linear_combination 3 * hw2 + hw3
  have ha' : a' ≠ 0 := by
    intro h; rw [h, mul_zero] at haa'; norm_num at haa'
  have ha : a ≠ 0 := by
    intro h; rw [h, zero_mul] at haa'; norm_num at haa'
  -- the second claim
  have notRoot : ¬ IsRootOfUnity ((3 + ω) / (3 + ω ^ 2)) := by
    rintro ⟨n, hn, hu⟩
    have hx : (a / a') ^ n = 1 := by
      have := congrArg (fun x : cycField N => (x : ℂ)) hu
      simp only [IntermediateField.coe_pow, IntermediateField.coe_div, IntermediateField.coe_add,
        IntermediateField.coe_one] at this
      exact this
    have hint : IsIntegral ℤ (a / a') :=
      IsIntegral.of_pow hn (by rw [hx]; exact isIntegral_one)
    have hinv : (a / a')⁻¹ = (a / a') ^ (n - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel hn, hx]
    have hsum : IsIntegral ℤ (a / a' + (a / a')⁻¹) :=
      hint.add (by rw [hinv]; exact hint.pow _)
    have hval : a / a' + (a / a')⁻¹ = algebraMap ℚ ℂ (11 / 7) := by
      rw [inv_div, div_add_div _ _ ha' ha, div_eq_iff (mul_ne_zero ha' ha)]
      have h117 : algebraMap ℚ ℂ (11 / 7) = 11 / 7 := by norm_num
      rw [h117, hadef, ha'def]
      linear_combination (16 / 7) * hw2 + (w - 11 / 7) * hw3
    rw [hval, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hsum
    obtain ⟨y, hy⟩ := hsum
    have h7 : (7 * y : ℚ) = 11 := by
      rw [show (y : ℚ) = algebraMap ℤ ℚ y from rfl, hy]; norm_num
    have : (7 * y : ℤ) = 11 := by exact_mod_cast h7
    omega
  -- `conj ω = ω²`
  have hwn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw3 (by norm_num)
  have hwconj : (starRingEnd ℂ) w = w ^ 2 := by
    have h1 : (starRingEnd ℂ) w * w = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn]; norm_num
    calc (starRingEnd ℂ) w = (starRingEnd ℂ) w * (w ^ 3) := by rw [hw3, mul_one]
      _ = ((starRingEnd ℂ) w * w) * w ^ 2 := by ring
      _ = w ^ 2 := by rw [h1, one_mul]
  have general : ∀ z z' : cycField N, InCubic ω z → InCubic ω z' → z ≠ 0 → z' ≠ 0 →
      ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ → P z z' = 0 := by
    intro z z' hz hz' hz0 hz0' hnorm
    exact twistedForm_eq_zero_of_cubic hP hv hk hω hw3 hw1 hw2 hwconj z z' hz hz' hz0 hz0' hnorm
  refine ⟨general, ?_, notRoot⟩
  have hω2 : ω ^ 2 = -1 - ω := by
    apply Subtype.val_injective
    change w ^ 2 = -1 - w
    linear_combination hw2
  refine general _ _ ⟨3, 1, by push_cast; ring⟩ ⟨2, -1, by rw [hω2]; push_cast; ring⟩ ?_ ?_ ?_
  · intro h; apply ha; change ((3 + ω : cycField N) : ℂ) = 0; rw [h]; rfl
  · intro h; apply ha'; change ((3 + ω ^ 2 : cycField N) : ℂ) = 0; rw [h]; rfl
  · change ‖a‖ = ‖a'‖
    rw [hadef, ha'def, ← hwconj, ← Complex.norm_conj (3 + w)]
    congr 1
    simp only [map_add, map_ofNat]

/-- **Lemma 41.4(b)**, the particular pair. -/
theorem twistedForm_cube_root {P : cycField N → cycField N → ℂ} (hP : IsTwistedForm N k P)
    (hv : VanishesOnTorsion P) (hk : k ≤ 5) {ω : cycField N} (hω : IsPrimitiveRoot ω 3) :
    P (3 + ω) (3 + ω ^ 2) = 0 ∧ ¬ IsRootOfUnity ((3 + ω) / (3 + ω ^ 2)) :=
  (twistedForm_cubic hP hv hk hω).2

/-- **Lemma 41.4** (fewer copies do not suffice). Let `N` be a positive even integer and `P` a
linear form on `k` twisted copies over `ℚ(ζ_N)` that vanishes on torsion.
(a) If `k ≤ 3`, then `P(z, z') = 0` for all rational numbers `z` and `z'`; in particular
`P(2, 1) = 0`.
(b) If `3 ∣ N` and `k ≤ 5`, then `ℚ(ζ_N)` has a primitive cube root of unity, and for each such
`ω`, `P(z, z') = 0` for all nonzero `z, z'` in `ℚ(ω)` with `|z| = |z'|`; in particular
`P(3 + ω, 3 + ω²) = 0`, and `(3 + ω)/(3 + ω²)` is not a root of unity. -/
theorem lemma_41_4 (hN : 0 < N) (_hEven : Even N) {P : cycField N → cycField N → ℂ}
    (hP : IsTwistedForm N k P) (hv : VanishesOnTorsion P) :
    (k ≤ 3 → (∀ z z' : ℚ, P (z : cycField N) (z' : cycField N) = 0) ∧ P 2 1 = 0) ∧
      (3 ∣ N → k ≤ 5 → (∃ ω : cycField N, IsPrimitiveRoot ω 3) ∧
        ∀ ω : cycField N, IsPrimitiveRoot ω 3 →
          (∀ z z' : cycField N, InCubic ω z → InCubic ω z' → z ≠ 0 → z' ≠ 0 →
            ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ → P z z' = 0) ∧
          P (3 + ω) (3 + ω ^ 2) = 0 ∧ ¬ IsRootOfUnity ((3 + ω) / (3 + ω ^ 2))) :=
  ⟨fun hk => ⟨twistedForm_rat hP hv hk, twistedForm_two_one hP hv hk⟩, fun h3 hk =>
    ⟨exists_primitive_cube_root hN h3, fun _ hω => twistedForm_cubic hP hv hk hω⟩⟩

end SymPlGH.Paper.TwistedCopies
