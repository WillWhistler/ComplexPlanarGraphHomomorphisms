module

public import SymPlGH.Structure.Primary.SheetRays
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import SymPlGH.Evaluation.SortedRoots

@[expose] public section

attribute [local simp] Function.swap

/-!
# The support of a moment from one Gram

Lemma 10.2: under physical finite
raw type the support of every normalized moment is a rectangle in the odd and
two-power labels, and its odd projection is a coset.

* `momentGramGadget`, `leftMomentGram_hasTorsionRatios`: the Gram of Lemma 10.2 as an actual binary (a row with
  the moment and a twin with the conjugate moment between two column marks); parallel powers give torsion ratios.
* `eq_product_of_flatGram`: a row set whose Grams are zero or of full modulus
  is the product of its projections. The argument counts squared Grams: by row
  orthogonality `∑_q |Γ_X(q,q')|² = N|X|` for every row set `X`; a nonzero
  Gram over `S` has all its terms equal (`eq_of_norm_sum_eq_card`), hence an
  odd and a two-power factor separately constant (`split_of_mul_eq`), hence a
  Gram of full modulus over the product `R` of the projections; comparing the
  two counts gives `|S| ≥ |R|`.
* `coset_of_characterSums`: a set on which every character has sum zero or of
  full modulus is a coset (`mul_mem_of_characterSums` counts the pairs
  `u = g u'` by orthogonality).
-/

noncomputable section

namespace SymPlGH.Structure.Primary

open scoped BigOperators ComplexConjugate

/-- Equality in the triangle inequality for unit complex numbers: if `n`
numbers of modulus one have a sum of modulus `n`, they are all equal. -/
theorem eq_of_norm_sum_eq_card {X : Type*} (s : Finset X) (z : X → ℂ)
    (unit : ∀ x ∈ s, ‖z x‖ = 1) (full : ‖∑ x ∈ s, z x‖ = s.card) :
    ∀ x ∈ s, ∀ y ∈ s, z x = z y := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  have cardPos : (0 : ℝ) < s.card := by exact_mod_cast ne.card_pos
  set sz := ∑ x ∈ s, z x with hsz
  let c : ℂ := sz / (s.card : ℂ)
  have cNorm : ‖c‖ = 1 := by
    simp only [c, norm_div, full, Complex.norm_natCast]
    exact div_self cardPos.ne'
  have key : ∑ x ∈ s, Complex.normSq (z x - c) = 0 := by
    have each (x : X) (hx : x ∈ s) : Complex.normSq (z x - c) =
        2 - 2 * (z x * conj c).re := by
      rw [Complex.normSq_sub]
      have h1 : Complex.normSq (z x) = 1 := by
        rw [Complex.normSq_eq_norm_sq, unit x hx]; norm_num
      have h2 : Complex.normSq c = 1 := by
        rw [Complex.normSq_eq_norm_sq, cNorm]; norm_num
      rw [h1, h2]; ring
    rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, ← hsz]
    have : sz * conj c = (s.card : ℂ) * (c * conj c) := by
      have : (s.card : ℂ) ≠ 0 := by exact_mod_cast cardPos.ne'
      simp only [c]; field_simp
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, cNorm]
    simp
    ring
  have zero : ∀ x ∈ s, Complex.normSq (z x - c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp key
  intro x hx y hy
  have ex := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (zero x hx))
  have ey := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (zero y hy))
  rw [ex, ey]

/-- A number that is a root of unity of odd order `o` and of order dividing
`2^t` is one. -/
theorem eq_one_of_odd_two_pow {M : Type*} [Monoid M] {z : M} {o t : ℕ} (hodd : Odd o)
    (h1 : z ^ o = 1) (h2 : z ^ (2 ^ t) = 1) : z = 1 := by
  have cop : Nat.Coprime o (2 ^ t) := hodd.coprime_two_right.pow_right t
  have : z ^ Nat.gcd o (2 ^ t) = 1 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rwa [cop.gcd_eq_one, pow_one] at this

/-- Splitting a product of an odd-order and a two-power-order root of unity. -/
theorem split_of_mul_eq {G : Type*} [CommGroup G] {a b a' b' : G} {o t : ℕ} (hodd : Odd o)
    (ha : a ^ o = 1) (ha' : a' ^ o = 1) (hb : b ^ (2 ^ t) = 1) (hb' : b' ^ (2 ^ t) = 1)
    (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have e : a * a'⁻¹ = b' * b⁻¹ :=
    calc a * a'⁻¹ = (a * b) * (a'⁻¹ * b⁻¹) := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]
      _ = (a' * b') * (a'⁻¹ * b⁻¹) := by rw [h]
      _ = b' * b⁻¹ := by rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]
  have one : a * a'⁻¹ = 1 := eq_one_of_odd_two_pow hodd
    (by rw [mul_pow, inv_pow, ha, ha', inv_one, mul_one])
    (by rw [e, mul_pow, inv_pow, hb, hb', inv_one, mul_one])
  refine ⟨mul_inv_eq_one.mp one, ?_⟩
  rw [one] at e
  exact (mul_inv_eq_one.mp e.symm).symm

/-- Roots of unity have modulus one. -/
theorem norm_eq_one_of_root {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one h hn.ne'

/-- The conjugate of a root of unity is its inverse. -/
theorem conj_eq_inv_of_root {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : conj z = z⁻¹ :=
  (Complex.inv_eq_conj (norm_eq_one_of_root hn h)).symm

section Gram

variable {J T Q : Type*} [Fintype Q] [DecidableEq J] [DecidableEq T]

/-- The restricted Gram of the columns `q, q'` of `K` over the rows `X`. -/
def gram (K : J × T → Q → ℂ) (X : Finset (J × T)) (q q' : Q) : ℂ :=
  ∑ s ∈ X, K s q * conj (K s q')

/-- Row orthogonality of `K` gives the column sum of squared Grams. -/
theorem sum_gram_normSq (K : J × T → Q → ℂ) {N : ℂ}
    (orth : ∀ i i', ∑ q, K i q * conj (K i' q) = if i = i' then N else 0)
    (unit : ∀ i q, ‖K i q‖ = 1) (X : Finset (J × T)) (q' : Q) :
    ∑ q, gram K X q q' * conj (gram K X q q') = N * X.card := by
  have one (s : J × T) : conj (K s q') * K s q' = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]; simp
  calc ∑ q, gram K X q q' * conj (gram K X q q')
      = ∑ q, ∑ s ∈ X, ∑ s' ∈ X, (conj (K s q') * K s' q') * (K s q * conj (K s' q)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [gram, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        ring
    _ = ∑ s ∈ X, ∑ s' ∈ X, (conj (K s q') * K s' q') * ∑ q, K s q * conj (K s' q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ s ∈ X, N := by
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [orth, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq X s]
        simp only [hs, ite_true, one, one_mul]
    _ = N * X.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Lemma 10.2, at the array
level: if `K((a,x),q) = ψ_q(a) c_q(x)` with `ψ_q` of odd order and `c_q` of
two-power order, rows orthogonal, and every Gram over `S` is zero or of
modulus `|S|`, then `S` is the product of its projections. -/
theorem eq_product_of_flatGram (ψ : Q → J → ℂ) (c : Q → T → ℂ) {o t : ℕ} (hodd : Odd o)
    (ψroot : ∀ q a, ψ q a ^ o = 1) (croot : ∀ q x, c q x ^ (2 ^ t) = 1) {N : ℝ} (hN : 0 < N)
    (orth : ∀ i i' : J × T, ∑ q, ψ q i.1 * c q i.2 * conj (ψ q i'.1 * c q i'.2) =
      if i = i' then (N : ℂ) else 0)
    (S : Finset (J × T))
    (flat : ∀ q q', gram (fun i q => ψ q i.1 * c q i.2) S q q' = 0 ∨
      ‖gram (fun i q => ψ q i.1 * c q i.2) S q q'‖ = S.card) :
    S = S.image Prod.fst ×ˢ S.image Prod.snd := by
  set K : J × T → Q → ℂ := fun i q => ψ q i.1 * c q i.2 with hK
  have oPos : 0 < o := hodd.pos
  have tPos : 0 < 2 ^ t := by positivity
  have unit (i : J × T) (q : Q) : ‖K i q‖ = 1 := by
    simp only [K, norm_mul, norm_eq_one_of_root oPos (ψroot q i.1),
      norm_eq_one_of_root tPos (croot q i.2), mul_one]
  set R := S.image Prod.fst ×ˢ S.image Prod.snd with hR
  have sub : S ⊆ R := fun s hs => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩
  rcases S.eq_empty_or_nonempty with empty | ⟨s₀, hs₀⟩
  · rw [hR, empty]; simp
  -- the squared Gram sums
  have sums (X : Finset (J × T)) (q' : Q) :
      ∑ q, Complex.normSq (gram K X q q') = N * X.card := by
    have := sum_gram_normSq K orth unit X q'
    simp only [Complex.mul_conj] at this
    exact_mod_cast this
  obtain ⟨q'⟩ : Nonempty Q := by
    by_contra none
    have : (N : ℂ) = 0 := by
      have := orth s₀ s₀
      simp only [ite_true] at this
      rw [← this]
      exact Finset.sum_eq_zero fun q _ => (none ⟨q⟩).elim
    exact hN.ne' (by exact_mod_cast this)
  let Nz := Finset.univ.filter fun q => gram K S q q' ≠ 0
  have cardS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨s₀, hs₀⟩
  have countNz : (Nz.card : ℝ) * S.card ^ 2 = N * S.card := by
    rw [← sums S q', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q => gram K S q q' ≠ 0)]
    have zero : ∑ q ∈ Finset.univ.filter (fun q => ¬ gram K S q q' ≠ 0),
        Complex.normSq (gram K S q q') = 0 :=
      Finset.sum_eq_zero fun q hq => by
        simp only [Finset.mem_filter, not_not] at hq
        rw [hq.2, map_zero]
    rw [zero, add_zero, Finset.sum_congr rfl (g := fun _ => (S.card : ℝ) ^ 2), Finset.sum_const,
      nsmul_eq_mul]
    intro q hq
    simp only [Finset.mem_filter] at hq
    rw [Complex.normSq_eq_norm_sq, (flat q q').resolve_left hq.2]
  -- on `Nz` the Gram over the product has full modulus
  have full (q : Q) (hq : q ∈ Nz) : Complex.normSq (gram K R q q') = (R.card : ℝ) ^ 2 := by
    simp only [Nz, Finset.mem_filter] at hq
    let z : J × T → ℂ := fun s => K s q * conj (K s q')
    have zunit (s : J × T) : ‖z s‖ = 1 := by simp [z, unit]
    have same := Primary.eq_of_norm_sum_eq_card S z (fun s _ => zunit s) ((flat q q').resolve_left hq.2)
    let α : J → ℂ := fun a => ψ q a * conj (ψ q' a)
    let β : T → ℂ := fun x => c q x * conj (c q' x)
    have zsplit (s : J × T) : z s = α s.1 * β s.2 := by simp only [z, K, α, β, map_mul]; ring
    have αroot (a : J) : α a ^ o = 1 := by
      simp only [α, conj_eq_inv_of_root oPos (ψroot q' a), mul_pow, inv_pow, ψroot, inv_one,
        mul_one]
    have βroot (x : T) : β x ^ (2 ^ t) = 1 := by
      simp only [β, conj_eq_inv_of_root tPos (croot q' x), mul_pow, inv_pow, croot, inv_one,
        mul_one]
    have αne (a : J) : α a ≠ 0 := fun h => by
      have := αroot a; rw [h, zero_pow oPos.ne'] at this; exact zero_ne_one this
    have βne (x : T) : β x ≠ 0 := fun h => by
      have := βroot x; rw [h, zero_pow tPos.ne'] at this; exact zero_ne_one this
    have parts (s s' : J × T) (hs : s ∈ S) (hs' : s' ∈ S) : α s.1 = α s'.1 ∧ β s.2 = β s'.2 := by
      have e := same s hs s' hs'
      rw [zsplit, zsplit] at e
      let a := Units.mk0 (α s.1) (αne _)
      let a' := Units.mk0 (α s'.1) (αne _)
      let b := Units.mk0 (β s.2) (βne _)
      let b' := Units.mk0 (β s'.2) (βne _)
      have := split_of_mul_eq (a := a) (a' := a') (b := b) (b' := b') (t := t) hodd
        (Units.ext (by simp [a, αroot])) (Units.ext (by simp [a', αroot]))
        (Units.ext (by simp [b, βroot])) (Units.ext (by simp [b', βroot]))
        (Units.ext (by simpa [a, a', b, b'] using e))
      exact ⟨congrArg Units.val this.1, congrArg Units.val this.2⟩
    have const (s : J × T) (hs : s ∈ R) : z s = z s₀ := by
      obtain ⟨ha, hx⟩ := Finset.mem_product.mp hs
      obtain ⟨s₁, hs₁, e₁⟩ := Finset.mem_image.mp ha
      obtain ⟨s₂, hs₂, e₂⟩ := Finset.mem_image.mp hx
      rw [zsplit, zsplit, ← e₁, ← e₂, (parts s₁ s₀ hs₁ hs₀).1, (parts s₂ s₀ hs₂ hs₀).2]
    have : gram K R q q' = R.card * z s₀ := by
      simp only [gram]
      rw [Finset.sum_congr rfl const, Finset.sum_const, nsmul_eq_mul]
    rw [this, Complex.normSq_mul, Complex.normSq_natCast, Complex.normSq_eq_norm_sq, zunit]
    ring
  have bound : (Nz.card : ℝ) * R.card ^ 2 ≤ N * R.card := by
    rw [← sums R q', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q => gram K S q q' ≠ 0)]
    have : ∑ q ∈ Nz, Complex.normSq (gram K R q q') = (Nz.card : ℝ) * R.card ^ 2 := by
      rw [Finset.sum_congr rfl full, Finset.sum_const, nsmul_eq_mul]
    change _ ≤ ∑ q ∈ Nz, _ + _
    rw [this]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _)
  have cardR : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr ⟨s₀, sub hs₀⟩
  have le : (R.card : ℝ) ≤ S.card := by
    have h1 : (Nz.card : ℝ) * S.card = N := by
      have := countNz
      field_simp at this
      nlinarith [this]
    have h2 : (Nz.card : ℝ) * R.card ≤ N := by
      have := bound
      have : (Nz.card : ℝ) * R.card * R.card ≤ N * R.card := by nlinarith [this]
      exact le_of_mul_le_mul_right this cardR
    have nzPos : (0 : ℝ) < Nz.card := by
      rcases (Nz.card.eq_zero_or_pos) with h | h
      · rw [h] at h1; simp at h1; exact absurd h1.symm hN.ne'
      · exact_mod_cast h
    nlinarith
  exact Finset.eq_of_subset_of_card_le sub (by exact_mod_cast le)

end Gram

/-- Lemma 10.2, last step (`U = a₀ + H`), at the level of
character sums: a finite set `U ∋ 1` on which every character of an
orthogonal family has sum zero or is trivial is closed under products. -/
theorem mul_mem_of_characterSums {J I : Type*} [CommGroup J] [DecidableEq J] [CommGroup I]
    [Fintype I] (φ : I →* (J →* ℂˣ))
    (orth : ∀ g : J, ∑ i, (φ i g : ℂ) = if g = 1 then (Fintype.card I : ℂ) else 0)
    (U : Finset J) (one : 1 ∈ U)
    (hyp : ∀ i, (∑ u ∈ U, (φ i u : ℂ)) = 0 ∨ ∀ u ∈ U, φ i u = 1) :
    ∀ g ∈ U, ∀ u ∈ U, g * u ∈ U := by
  classical
  let F : J → ℂ := fun g =>
    ∑ i, (∑ u ∈ U, (φ i u : ℂ)) * (∑ u' ∈ U, (φ i u'⁻¹ : ℂ)) * (φ i g⁻¹ : ℂ)
  have hom (i : I) (a b : J) : (φ i (a * b) : ℂ) = φ i a * φ i b := by
    rw [map_mul, Units.val_mul]
  have countForm (g : J) : F g = (Fintype.card I : ℂ) * ((U.filter fun u' => g * u' ∈ U).card : ℂ) := by
    have step : F g = ∑ u ∈ U, ∑ u' ∈ U, ∑ i, (φ i (u * u'⁻¹ * g⁻¹) : ℂ) :=
      calc F g = ∑ i, ∑ u ∈ U, ∑ u' ∈ U,
            (φ i u : ℂ) * (φ i u'⁻¹ : ℂ) * (φ i g⁻¹ : ℂ) := by
            simp only [F, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ u ∈ U, ∑ u' ∈ U, ∑ i, (φ i u : ℂ) * (φ i u'⁻¹ : ℂ) * (φ i g⁻¹ : ℂ) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
        _ = _ := by simp only [hom]
    rw [step]
    simp only [orth]
    have ident (u u' : J) : (u * u'⁻¹ * g⁻¹ = 1) ↔ u = g * u' := by
      constructor
      · intro h
        calc u = u * u'⁻¹ * g⁻¹ * (g * u') := by group
          _ = g * u' := by rw [h, one_mul]
      · intro h; rw [h]; group
    simp only [ident]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    split_ifs <;> simp
  have annForm (g : J) (hg : g ∈ U) :
      F g = ((U.card : ℂ) ^ 2) * ((Finset.univ.filter fun i => ∀ u ∈ U, φ i u = 1).card : ℂ) := by
    have term (i : I) : (∑ u ∈ U, (φ i u : ℂ)) * (∑ u' ∈ U, (φ i u'⁻¹ : ℂ)) * (φ i g⁻¹ : ℂ) =
        if (∀ u ∈ U, φ i u = 1) then (U.card : ℂ) ^ 2 else 0 := by
      rcases hyp i with zero | triv
      · have notTriv : ¬ ∀ u ∈ U, φ i u = 1 := by
          intro triv
          rw [Finset.sum_congr rfl (fun u hu => by rw [triv u hu, Units.val_one])] at zero
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero,
            Finset.card_eq_zero] at zero
          exact (Finset.notMem_empty 1) (zero ▸ one)
        rw [zero, ite_eq_right_iff.mpr (fun h => absurd h notTriv)]; simp
      · rw [ite_eq_left_iff.mpr (fun h => absurd triv h)]
        have val (u : J) (hu : u ∈ U) : (φ i u : ℂ) = 1 := by rw [triv u hu, Units.val_one]
        have inv (u : J) (hu : u ∈ U) : (φ i u⁻¹ : ℂ) = 1 := by
          rw [map_inv, triv u hu, inv_one, Units.val_one]
        rw [Finset.sum_congr rfl val, Finset.sum_congr rfl inv, inv g hg]
        simp [sq]
    simp only [F]
    rw [Finset.sum_congr rfl (fun i _ => term i), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  intro g hg u hu
  have cardIPos : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := I)).ne'
  have atOne := (countForm 1).symm.trans (annForm 1 one)
  have atG := (countForm g).symm.trans (annForm g hg)
  rw [← atOne] at atG
  have same : (U.filter fun u' => g * u' ∈ U).card = (U.filter fun u' => 1 * u' ∈ U).card := by
    exact_mod_cast mul_left_cancel₀ cardIPos atG
  have full : (U.filter fun u' => 1 * u' ∈ U) = U := by
    ext x; simp only [Finset.mem_filter, one_mul, and_self]
  rw [full] at same
  have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ U) same.ge
  have := eq ▸ hu
  exact (Finset.mem_filter.mp this).2

/-- Values of a homomorphism from a finite group to `ℂˣ` have modulus one. -/
theorem norm_hom_apply {J : Type*} [Group J] [Fintype J] (φ : J →* ℂˣ) (g : J) :
    ‖(φ g : ℂ)‖ = 1 := by
  apply norm_eq_one_of_root (Fintype.card_pos (α := J))
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

/-- Orthogonality over a finite group: the sum of a homomorphism to `ℂˣ`. -/
theorem sum_hom_apply {J : Type*} [CommGroup J] [Fintype J] (φ : J →* ℂˣ) :
    ∑ g, (φ g : ℂ) = if φ = 1 then (Fintype.card J : ℂ) else 0 := by
  classical
  by_cases h : φ = 1
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 1 := by
      by_contra all
      exact h (MonoidHom.ext fun g => not_not.mp fun ne => all ⟨g, ne⟩)
    have shift : ∑ g, (φ (g₀ * g) : ℂ) = ∑ g, (φ g : ℂ) :=
      Equiv.sum_comp (Equiv.mulLeft g₀) (fun g => (φ g : ℂ))
    simp only [map_mul, Units.val_mul, ← Finset.mul_sum] at shift
    have : (∑ g, (φ g : ℂ)) * ((φ g₀ : ℂ) - 1) = 0 := by rw [mul_sub, mul_one, mul_comm, shift, sub_self]
    exact (mul_eq_zero.mp this).resolve_right fun e => hg₀ (Units.ext (sub_eq_zero.mp e))

/-- Orthogonality of the dual: the sum over all homomorphisms to `ℂˣ` at a
point. -/
theorem sum_homs_apply {J : Type*} [CommGroup J] [Finite J] [DecidableEq J] [Fintype (J →* ℂˣ)]
    (g : J) :
    ∑ φ : J →* ℂˣ, (φ g : ℂ) = if g = 1 then (Fintype.card (J →* ℂˣ) : ℂ) else 0 := by
  classical
  by_cases h : g = 1
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨φ₀, hφ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity J ℂ h
    have shift : ∑ φ : J →* ℂˣ, ((φ₀ * φ) g : ℂ) = ∑ φ : J →* ℂˣ, (φ g : ℂ) :=
      Equiv.sum_comp (Equiv.mulLeft φ₀) (fun φ : J →* ℂˣ => (φ g : ℂ))
    simp only [MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum] at shift
    have : (∑ φ : J →* ℂˣ, (φ g : ℂ)) * ((φ₀ g : ℂ) - 1) = 0 := by
      rw [mul_sub, mul_one, mul_comm, shift, sub_self]
    exact (mul_eq_zero.mp this).resolve_right fun e => hφ₀ (Units.ext (sub_eq_zero.mp e))

/-- Lemma 10.2, the coset: a finite set on which every character of
an orthogonal family has sum zero or of full modulus is a coset. -/
theorem coset_of_characterSums {J I : Type*} [CommGroup J] [Fintype J] [DecidableEq J]
    [CommGroup I] [Fintype I] (φ : I →* (J →* ℂˣ))
    (orth : ∀ g : J, ∑ i, (φ i g : ℂ) = if g = 1 then (Fintype.card I : ℂ) else 0)
    (U : Finset J)
    (sums : ∀ i, (∑ u ∈ U, (φ i u : ℂ)) = 0 ∨ ‖∑ u ∈ U, (φ i u : ℂ)‖ = U.card) :
    U = ∅ ∨ ∃ a₀ : J, ∃ H : Subgroup J, ∀ g, g ∈ U ↔ a₀⁻¹ * g ∈ H := by
  rcases U.eq_empty_or_nonempty with empty | ⟨a₀, ha₀⟩
  · exact .inl empty
  right
  let U' := U.image (a₀⁻¹ * ·)
  have memU' (g : J) : g ∈ U' ↔ a₀ * g ∈ U := by
    simp only [U', Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro h; exact ⟨a₀ * g, h, by group⟩
  have one : (1 : J) ∈ U' := (memU' 1).mpr (by simpa using ha₀)
  have hyp (i : I) : (∑ u ∈ U', (φ i u : ℂ)) = 0 ∨ ∀ u ∈ U', φ i u = 1 := by
    have reindex : ∑ u ∈ U', (φ i u : ℂ) = (φ i a₀⁻¹ : ℂ) * ∑ u ∈ U, (φ i u : ℂ) := by
      rw [Finset.sum_image (fun x _ y _ h => mul_left_cancel h), Finset.mul_sum]
      simp only [map_mul, Units.val_mul]
    rcases sums i with zero | full
    · exact .inl (by rw [reindex, zero, mul_zero])
    · right
      have same := Primary.eq_of_norm_sum_eq_card U (fun u => (φ i u : ℂ))
        (fun u _ => norm_hom_apply (φ i) u) full
      intro u hu
      have hu' := (memU' u).mp hu
      have e := same _ hu' a₀ ha₀
      apply Units.ext
      have : (φ i (a₀ * u) : ℂ) = φ i a₀ := e
      rw [map_mul, Units.val_mul] at this
      have nz : (φ i a₀ : ℂ) ≠ 0 := Units.ne_zero _
      rw [Units.val_one]
      exact (mul_eq_left₀ nz).mp this
  have closed := mul_mem_of_characterSums φ orth U' one hyp
  have powMem (g : J) (hg : g ∈ U') (k : ℕ) : g ^ k ∈ U' := by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ']; exact closed g hg _ ih
  let H : Subgroup J :=
    { carrier := U'
      mul_mem' := fun ha hb => closed _ ha _ hb
      one_mem' := one
      inv_mem' := fun {g} hg => by
        have e : g ^ (orderOf g - 1) = g⁻¹ := eq_inv_of_mul_eq_one_left (by
          rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])
        rw [← e]
        exact powMem g hg _ }
  refine ⟨a₀, H, fun g => ?_⟩
  change g ∈ U ↔ a₀⁻¹ * g ∈ U'
  rw [memU', mul_inv_cancel_left]

end SymPlGH.Structure.Primary

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- The second oriented table from right to left is the phased core. -/
theorem nativeOrientedTable_one_right_left (y : Fin r) (x : Fin l) :
    D.nativeOrientedTable 1 (Fin.natAdd l y) (Fin.castAdd r x) =
      D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y := by
  have tags : nativeColourTag (Fin.natAdd l y) = 1 ∧
      nativeColourTag (Fin.castAdd r x) = (1 : Fin 2) - 1 := by
    simp [nativeColourTag]
  rw [nativeOrientedTable, ite_eq_left_iff.mpr (fun h => absurd tags h)]
  exact symmetricBlock_right_left _ x y

/-- The first oriented table from left to right is the phased core. -/
theorem nativeOrientedTable_zero_left_right (x : Fin l) (y : Fin r) :
    D.nativeOrientedTable 0 (Fin.castAdd r x) (Fin.natAdd l y) =
      D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y :=
  D.nativeOrientedTable_left_right x y

/-- The second oriented table vanishes between right colours. -/
theorem nativeOrientedTable_one_right_right (y z : Fin r) :
    D.nativeOrientedTable 1 (Fin.natAdd l y) (Fin.natAdd l z) = 0 := by
  have tags : ¬ (nativeColourTag (Fin.natAdd l y) = 1 ∧
      nativeColourTag (Fin.natAdd l z) = (1 : Fin 2) - 1) := by
    simp [nativeColourTag]
  rw [nativeOrientedTable, ite_eq_right_iff.mpr (fun h => absurd h tags)]

/-- The left twin indicator vanishes between shores. -/
theorem leftNativeTwinIndicator_left_right (x : Fin l) (z : Fin r) :
    D.leftNativeTwinIndicator (Fin.castAdd r x) (Fin.natAdd l z) = 0 := by
  simp [leftNativeTwinIndicator]

/-- The left twin indicator is the indicator of equal left classes. -/
theorem leftNativeTwinIndicator_left_left (x x' : Fin l) :
    D.leftNativeTwinIndicator (Fin.castAdd r x) (Fin.castAdd r x') =
      if D.leftClass x = D.leftClass x' then 1 else 0 := by
  simp [leftNativeTwinIndicator]

/-- The Gram gadget of Lemma 10.2 on the physical edge: a column
mark, a row joined to it by one edge and to the second column mark by `α`
edges, a twin of that row joined to the second mark by `β` edges. -/
def momentGramGadget (α β : ℕ) : Matrix (Fin (l + r)) (Fin (l + r)) F.K :=
  D.nativeOrientedTable 1 * Matrix.of fun v w => D.nativeOrientedTable 0 v w ^ α *
    (D.leftNativeTwinIndicator * Matrix.of fun v w => D.nativeOrientedTable 0 v w ^ β) v w

/-- The moment Gram gadget is a planar binary graph value. -/
theorem momentGramGadget_actual
    (twin : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.leftNativeTwinIndicator)
    {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) (D.momentGramGadget α β) := by
  have O0 : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) (D.nativeOrientedTable 0) :=
    .of_label _ _ ⟨0, rfl⟩
  have O1 : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) (D.nativeOrientedTable 1) :=
    .of_label _ _ ⟨1, rfl⟩
  exact O1.mul ((O0.pointwise_pow α hα).hadamard (twin.mul (O0.pointwise_pow β hβ)))

/-- The entry of the Gram gadget at two column colours. -/
theorem momentGramGadget_apply (α β : ℕ) (y y' : Fin r) :
    D.momentGramGadget α β (Fin.natAdd l y) (Fin.natAdd l y') =
      D.rightPhase y * D.rightPhase y' ^ (α + β) *
        ∑ i, classMoment D.leftClass D.leftPhase i (1 + α) *
          classMoment D.leftClass D.leftPhase i β *
          (D.core i (D.rightClass y) * D.core i (D.rightClass y') ^ (α + β)) := by
  simp only [momentGramGadget, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_add,
    nativeOrientedTable_one_right_left, nativeOrientedTable_one_right_right, zero_mul,
    Finset.sum_const_zero, add_zero, leftNativeTwinIndicator_left_left,
    leftNativeTwinIndicator_left_right, nativeOrientedTable_zero_left_right]
  simp only [classMoment, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext x1; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x1 i => _)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (D.leftClass x)]
  · by_cases same : D.leftClass x' = D.leftClass x
    · simp only [same, ite_true]
      ring
    · simp only [same, ite_false]
      ring
  · intro cls _ ne
    rw [ite_eq_right (Ne.symm ne)]
    ring
  · simp

/-- The class-level Gram of Lemma 10.2 at the left moment of
residue `n`: `Γ(j, j') = ∑_i W_i(n) W_i(-n) K(i,j) K(i,j')^{-1}`. -/
def leftMomentGram (n : ℕ) (j j' : Fin d) : F.K :=
  ∑ i, classMoment D.leftClass D.leftPhase i (n + D.period) *
    classMoment D.leftClass D.leftPhase i (2 * D.period - n) *
    (D.core i j * D.core i j' ^ (3 * D.period - 1))

/-- Parallel powers of the Gram gadget: the class-level Gram of every left
moment has torsion ratios. -/
theorem leftMomentGram_hasTorsionRatios
    (torsion : ∀ A : Matrix (Fin (l + r)) (Fin (l + r)) F.K,
      PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A →
        HasTorsionRatios (fun p : Fin (l + r) × Fin (l + r) => A p.1 p.2))
    (twin : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.leftNativeTwinIndicator)
    (rightOnto : Function.Surjective D.rightClass) (wide : 2 ≤ D.period) {n : ℕ}
    (hn : n < D.period) :
    HasTorsionRatios (fun p : Fin d × Fin d => D.leftMomentGram n p.1 p.2) := by
  have hα : 0 < n + D.period - 1 := by omega
  have hβ : 0 < 2 * D.period - n := by omega
  have actual := D.momentGramGadget_actual twin hα hβ
  have T := torsion _ actual
  have sum1 : 1 + (n + D.period - 1) = n + D.period := by omega
  have sum2 : n + D.period - 1 + (2 * D.period - n) = 3 * D.period - 1 := by omega
  have read (y y' : Fin r) : D.momentGramGadget (n + D.period - 1) (2 * D.period - n) (Fin.natAdd l y)
      (Fin.natAdd l y') = D.rightPhase y * D.rightPhase y' ^ (3 * D.period - 1) *
        D.leftMomentGram n (D.rightClass y) (D.rightClass y') := by
    rw [momentGramGadget_apply, sum1, sum2]
    rfl
  have phaseLive (y : Fin r) : D.rightPhase y ≠ 0 := by
    intro z; have := D.rightPhase_pow y; rw [z, zero_pow D.period_pos.ne'] at this
    exact zero_ne_one this
  intro p p' hp hp'
  obtain ⟨y, hy⟩ := rightOnto p.1
  obtain ⟨y', hy'⟩ := rightOnto p.2
  obtain ⟨z, hz⟩ := rightOnto p'.1
  obtain ⟨z', hz'⟩ := rightOnto p'.2
  let ph (a b : Fin r) := D.rightPhase a * D.rightPhase b ^ (3 * D.period - 1)
  have phLive (a b : Fin r) : ph a b ≠ 0 := mul_ne_zero (phaseLive a) (pow_ne_zero _ (phaseLive b))
  have phRoot (a b : Fin r) : ph a b ^ D.period = 1 := by
    simp only [ph]
    rw [mul_pow, ← pow_mul, mul_comm (3 * D.period - 1), pow_mul, D.rightPhase_pow, D.rightPhase_pow,
      one_pow, one_mul]
  have m1 : D.momentGramGadget (n + D.period - 1) (2 * D.period - n) (Fin.natAdd l y) (Fin.natAdd l y') ≠ 0 := by
    rw [read, hy, hy']; exact mul_ne_zero (phLive y y') hp
  have m2 : D.momentGramGadget (n + D.period - 1) (2 * D.period - n) (Fin.natAdd l z) (Fin.natAdd l z') ≠ 0 := by
    rw [read, hz, hz']; exact mul_ne_zero (phLive z z') hp'
  obtain ⟨k, kPos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (T (Fin.natAdd l y, Fin.natAdd l y') (Fin.natAdd l z, Fin.natAdd l z') m1 m2)
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨k * D.period, Nat.mul_pos kPos D.period_pos, ?_⟩
  simp only [read, hy, hy', hz, hz'] at hk
  have split : D.leftMomentGram n p.1 p.2 / D.leftMomentGram n p'.1 p'.2 =
      (ph y y' * D.leftMomentGram n p.1 p.2 / (ph z z' * D.leftMomentGram n p'.1 p'.2)) *
        (ph z z' / ph y y') := by
    field_simp [phLive y y', phLive z z']
  rw [split, mul_pow, pow_mul, hk, one_pow, one_mul, mul_comm k, pow_mul, div_pow,
    phRoot, phRoot, div_one, one_pow]

end SymPlGH.TwoSorted.TwinPhaseCompletionData

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH SymPlGH.Structure.Primary
open scoped Classical Matrix BigOperators ComplexConjugate

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "ι" => F.complexEmbedding

/-- For `n ≤ P`, the `(2 P - n)`-th power embeds as the conjugate of the `n`-th power. -/
theorem embed_pow_two_sub {z : F.K} {P n : ℕ} (hP : 0 < P) (hn : n ≤ P) (hz : z ^ P = 1) :
    ι (z ^ (2 * P - n)) = conj (ι (z ^ n)) := by
  have root : ι z ^ P = 1 := by rw [← map_pow, hz, map_one]
  rw [map_pow, map_pow, map_pow, conj_eq_inv_of_root hP root, inv_pow]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, show 2 * P - n + n = P * 2 by omega, pow_mul, root, one_pow]

/-- For a `P`-th root of unity, the `(3 P - 1)`-th power embeds as the conjugate. -/
theorem embed_pow_three_sub {z : F.K} {P : ℕ} (hP : 0 < P) (hz : z ^ P = 1) :
    ι (z ^ (3 * P - 1)) = conj (ι z) := by
  have root : ι z ^ P = 1 := by rw [← map_pow, hz, map_one]
  rw [map_pow, conj_eq_inv_of_root hP root]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show 3 * P - 1 + 1 = P * 3 by omega, pow_mul, root, one_pow]

/-- The class Gram of a left moment read through the embedding. -/
theorem embed_leftMomentGram {n : ℕ} (hn : n < D.period) (periodic : ∀ i j, D.core i j ^ D.period = 1)
    (j j' : Fin q) :
    ι (D.leftMomentGram n j j') = ∑ i, (‖ι (classMoment D.leftClass D.leftPhase i n)‖ ^ 2 : ℝ) *
      (ι (D.core i j) * conj (ι (D.core i j'))) := by
  unfold leftMomentGram
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have m1 : classMoment D.leftClass D.leftPhase i (n + D.period) =
      classMoment D.leftClass D.leftPhase i n :=
    classMoment_eq_of_modEq _ _ _ D.leftPhase_pow (by simp) i
  have m2 : ι (classMoment D.leftClass D.leftPhase i (2 * D.period - n)) =
      conj (ι (classMoment D.leftClass D.leftPhase i n)) := by
    unfold classMoment
    simp only [map_sum, apply_ite, map_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact embed_pow_two_sub D.period_pos hn.le (D.leftPhase_pow x)
    · rfl
  rw [map_mul, map_mul, map_mul, m1, m2, embed_pow_three_sub D.period_pos (periodic i j'),
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {J I : Type} [CommGroup J] [Fintype J] [DecidableEq J] [CommGroup I] [Fintype I]
  (rowsJ : Fin m ≃ J) (colsI : Fin m ≃ I) (φ : I →* (J →* ℂˣ))

/-- The left Gram over the support of a normalized moment is flat
(Lemma 10.2). -/
theorem leftSupportGram_flat
    (torsion : ∀ A : Matrix (Fin (l + r)) (Fin (l + r)) F.K,
      PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A →
        HasTorsionRatios (fun p : Fin (l + r) × Fin (l + r) => A p.1 p.2))
    (twin : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.leftNativeTwinIndicator)
    (rightOnto : Function.Surjective D.rightClass) (wide : 2 ≤ D.period)
    (periodic : ∀ i j, D.core i j ^ D.period = 1)
    (unitCore : ∀ i j, ‖ι (D.core i j)‖ = 1)
    (unitMoment : ∀ d i, D.normalizedMomentAt false d i = 0 ∨
      ‖ι (D.normalizedMomentAt false d i)‖ = 1) (d : ℕ) (j j' : Fin q) :
    let S := Finset.univ.filter fun i => D.normalizedMomentAt false d i ≠ 0
    (∑ i ∈ S, ι (D.core i j) * conj (ι (D.core i j'))) = 0 ∨
      ‖∑ i ∈ S, ι (D.core i j) * conj (ι (D.core i j'))‖ = S.card := by
  intro S
  let s := D.degreeResidue d
  let W (i : Fin q) := classMoment D.leftClass D.leftPhase i s.val
  let b := D.leftResidueDivisor s
  have bLive : b ≠ 0 := D.leftResidueDivisor_ne_zero s
  have wRead (i : Fin q) : D.normalizedMomentAt false d i = W i / b := rfl
  have normW (i : Fin q) : (‖ι (W i)‖ ^ 2 : ℝ) = ‖ι b‖ ^ 2 * (if i ∈ S then 1 else 0) := by
    have e : ι (W i) = ι b * ι (D.normalizedMomentAt false d i) := by
      rw [wRead, ← map_mul, mul_div_cancel₀ _ bLive]
    rw [e, norm_mul, mul_pow]
    by_cases hi : i ∈ S
    · have live := (Finset.mem_filter.mp hi).2
      rw [ite_eq_left hi, (unitMoment d i).resolve_left live]; ring
    · have zero : D.normalizedMomentAt false d i = 0 := by
        by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ite_eq_right hi, zero]; simp
  let gramS (j j' : Fin q) : ℂ := ∑ i ∈ S, ι (D.core i j) * conj (ι (D.core i j'))
  have read (j j' : Fin q) : ι (D.leftMomentGram s.val j j') = ((‖ι b‖ ^ 2 : ℝ) : ℂ) * gramS j j' := by
    rw [embed_leftMomentGram D s.isLt periodic]
    simp only [W] at normW
    simp only [normW, gramS, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
    have rest : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
        ((‖ι b‖ ^ 2 * (if i ∈ S then 1 else 0) : ℝ) : ℂ) *
          (ι (D.core i j) * conj (ι (D.core i j'))) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [ite_eq_right (Finset.mem_filter.mp hi).2]; simp
    rw [rest, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left hi, mul_one]
  have diag (j : Fin q) : gramS j j = S.card := by
    simp only [gramS]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitCore]), Finset.sum_const, nsmul_eq_mul]
    simp
  have bNorm : (‖ι b‖ ^ 2 : ℝ) ≠ 0 := by
    have : ι b ≠ 0 := (map_ne_zero _).mpr bLive
    positivity
  by_cases zero : gramS j j' = 0
  · exact .inl zero
  right
  have liveDiag : gramS j' j' ≠ 0 := by
    rw [diag]
    obtain ⟨i, hi⟩ : S.Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty] at empty
      exact zero (by simp [gramS, empty])
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  have T := D.leftMomentGram_hasTorsionRatios torsion twin rightOnto wide s.isLt
  have g1 : D.leftMomentGram s.val j j' ≠ 0 := by
    intro h; have := read j j'; rw [h, map_zero] at this
    exact zero (by
      have := this.symm
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by exact_mod_cast h0) bNorm
      · exact h0)
  have g2 : D.leftMomentGram s.val j' j' ≠ 0 := by
    intro h; have := read j' j'; rw [h, map_zero] at this
    exact liveDiag (by
      have := this.symm
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by exact_mod_cast h0) bNorm
      · exact h0)
  obtain ⟨k, kPos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp (T (j, j') (j', j') g1 g2)
  have ratio : ι (D.leftMomentGram s.val j j' / D.leftMomentGram s.val j' j') = gramS j j' / gramS j' j' := by
    rw [map_div₀, read, read, mul_div_mul_left _ _ (by exact_mod_cast bNorm)]
  have unitRatio : ‖gramS j j' / gramS j' j'‖ = 1 := by
    rw [← ratio]
    apply norm_eq_one_of_root kPos
    rw [← map_pow, hk, map_one]
  rw [norm_div, diag j'] at unitRatio
  have cardPos : (0 : ℝ) < S.card := by
    rw [← Complex.norm_natCast, ← diag j']; exact norm_pos_iff.mpr liveDiag
  rw [Complex.norm_natCast] at unitRatio
  field_simp at unitRatio
  exact unitRatio

/-- Lemma 10.2 at the left moments: the support of every
normalized left moment is a rectangle in the odd and two-power labels, and
its odd part is a coset. -/
theorem leftMomentSupport_of_flat
    {o t : ℕ} (hodd : Odd o) (oddRoot : ∀ i g, (φ i g : ℂ) ^ o = 1)
    (orth : ∀ g : J, ∑ i, (φ i g : ℂ) = if g = 1 then (Fintype.card I : ℂ) else 0)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (read : ∀ a b, ι (A a b) = (φ (colsI b) (rowsJ a) : ℂ))
    (orthCore : ∀ i i', ∑ j, ι (D.core i j) * conj (ι (D.core i' j)) =
      if i = i' then (q : ℂ) else 0) (qPos : 0 < q)
    (d : ℕ)
    (flat : ∀ j j' : Fin q,
      let S := Finset.univ.filter fun i => D.normalizedMomentAt false d i ≠ 0
      (∑ i ∈ S, ι (D.core i j) * conj (ι (D.core i j'))) = 0 ∨
        ‖∑ i ∈ S, ι (D.core i j) * conj (ι (D.core i j'))‖ = S.card) :
    (∀ a b, D.normalizedMomentAt false d (row.symm (a, b)) ≠ 0 ↔
      (∃ y, D.normalizedMomentAt false d (row.symm (a, y)) ≠ 0) ∧
      (∃ x, D.normalizedMomentAt false d (row.symm (x, b)) ≠ 0)) ∧
    ∀ b, CosetSupport rowsJ (fun a => D.normalizedMomentAt false d (row.symm (a, b))) := by
  -- rows in the product of the group and the two-power labels
  let toRow : J × Fin n → Fin q := fun p => row.symm (rowsJ.symm p.1, p.2)
  let fromRow : Fin q → J × Fin n := fun i => (rowsJ (row i).1, (row i).2)
  have toFrom (i : Fin q) : toRow (fromRow i) = i := by simp [toRow, fromRow]
  have fromTo (p : J × Fin n) : fromRow (toRow p) = p := by simp [toRow, fromRow]
  let ψ : Fin q → J → ℂ := fun j g => (φ (colsI (column j).1) g : ℂ)
  let cc : Fin q → Fin n → ℂ := fun j x => ι (C x (column j).2)
  have split (p : J × Fin n) (j : Fin q) : ι (D.core (toRow p) j) = ψ j p.1 * cc j p.2 := by
    simp only [toRow, tensor, Equiv.apply_symm_apply, map_mul, read, ψ, cc, Equiv.apply_symm_apply]
  let w (p : J × Fin n) := D.normalizedMomentAt false d (toRow p)
  let S' := Finset.univ.filter fun p => w p ≠ 0
  have gramEq (j j' : Fin q) :
      gram (fun p j => ψ j p.1 * cc j p.2) S' j j' =
        ∑ i ∈ Finset.univ.filter (fun i => D.normalizedMomentAt false d i ≠ 0),
          ι (D.core i j) * conj (ι (D.core i j')) := by
    simp only [gram, ← split]
    apply Finset.sum_nbij' toRow fromRow
    · intro p hp; simpa [S', w] using hp
    · intro i hi; simpa [S', w, toFrom] using hi
    · intro p _; exact fromTo p
    · intro i _; exact toFrom i
    · intro p _; rfl
  have cardEq : S'.card = (Finset.univ.filter fun i => D.normalizedMomentAt false d i ≠ 0).card := by
    apply Finset.card_nbij' toRow fromRow
    · intro p hp; simpa [S', w] using hp
    · intro i hi; simpa [S', w, toFrom] using hi
    · intro p _; exact fromTo p
    · intro i _; exact toFrom i
  have oPos : 0 < o := hodd.pos
  have ψroot (j : Fin q) (g : J) : ψ j g ^ o = 1 := oddRoot _ g
  have croot (j : Fin q) (x : Fin n) : cc j x ^ (2 ^ t) = 1 := by
    simp only [cc]; rw [← map_pow, innerRoots, map_one]
  have orth' (p p' : J × Fin n) : ∑ j, ψ j p.1 * cc j p.2 * conj (ψ j p'.1 * cc j p'.2) =
      if p = p' then ((q : ℝ) : ℂ) else 0 := by
    simp only [← split, orthCore]
    by_cases e : p = p'
    · subst e; simp
    · have : toRow p ≠ toRow p' := fun h => e (by rw [← fromTo p, h, fromTo])
      simp [e, this]
  have product := eq_product_of_flatGram ψ cc hodd ψroot croot (N := q) (by exact_mod_cast qPos)
    orth' S' (fun j j' => by rw [gramEq, cardEq]; exact flat j j')
  have memS' (p : J × Fin n) : p ∈ S' ↔ w p ≠ 0 := by simp [S']
  have rect (g : J) (x : Fin n) : w (g, x) ≠ 0 ↔ (∃ y, w (g, y) ≠ 0) ∧ (∃ g', w (g', x) ≠ 0) := by
    rw [← memS', product, Finset.mem_product, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨p', hp', rfl⟩⟩
      exact ⟨⟨p.2, by rw [← memS']; simpa using hp⟩, ⟨p'.1, by rw [← memS']; simpa using hp'⟩⟩
    · rintro ⟨⟨y, hy⟩, ⟨g', hg'⟩⟩
      exact ⟨⟨(g, y), (memS' _).mpr hy, rfl⟩, ⟨(g', x), (memS' _).mpr hg', rfl⟩⟩
  have wRead (a : Fin m) (b : Fin n) : D.normalizedMomentAt false d (row.symm (a, b)) =
      w (rowsJ a, b) := by simp [w, toRow]
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · simp only [wRead]
    rw [rect]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨g', hg'⟩⟩
      exact ⟨⟨y, hy⟩, ⟨rowsJ.symm g', by simpa using hg'⟩⟩
    · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
      exact ⟨⟨y, hy⟩, ⟨rowsJ x, hx⟩⟩
  · simp only [wRead]
    by_cases none : ∀ a, w (rowsJ a, b) = 0
    · exact .inl none
    right
    obtain ⟨a₀, ha₀⟩ := not_forall.mp none
    set U := S'.image Prod.fst with hU
    set V := S'.image Prod.snd with hV
    have bV : b ∈ V := Finset.mem_image.mpr ⟨(rowsJ a₀, b), (memS' _).mpr ha₀, rfl⟩
    have supp (g : J) : w (g, b) ≠ 0 ↔ g ∈ U := by
      rw [← memS', product, Finset.mem_product]
      exact ⟨fun h => h.1, fun h => ⟨h, bV⟩⟩
    have Vpos : (0 : ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr ⟨b, bV⟩
    have sums (i : I) : (∑ g ∈ U, (φ i g : ℂ)) = 0 ∨ ‖∑ g ∈ U, (φ i g : ℂ)‖ = U.card := by
      let j₁ := column.symm (colsI.symm i, b)
      let j₂ := column.symm (colsI.symm 1, b)
      have g := flat j₁ j₂
      dsimp only at g
      rw [← gramEq, ← cardEq] at g
      have unitC (x : Fin n) : cc j₁ x * conj (cc j₂ x) = 1 := by
        have e : cc j₂ x = cc j₁ x := by simp [cc, j₁, j₂]
        rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_eq_one_of_root (by positivity : 0 < 2 ^ t) (croot j₁ x)]
        simp
      have ψ₁ (g : J) : ψ j₁ g = (φ i g : ℂ) := by simp [ψ, j₁]
      have ψ₂ (g : J) : ψ j₂ g = 1 := by simp [ψ, j₂]
      have value : gram (fun p j => ψ j p.1 * cc j p.2) S' j₁ j₂ =
          (V.card : ℂ) * ∑ g ∈ U, (φ i g : ℂ) := by
        simp only [gram]
        rw [product, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        have term (x : Fin n) : ψ j₁ g * cc j₁ x * conj (ψ j₂ g * cc j₂ x) = (φ i g : ℂ) := by
          rw [ψ₁, ψ₂, map_mul, map_one, one_mul, mul_assoc, unitC, mul_one]
        rw [Finset.sum_congr rfl (fun x _ => term x), Finset.sum_const, nsmul_eq_mul]
      have cardS : (S'.card : ℝ) = U.card * V.card := by
        rw [product, Finset.card_product]; push_cast; ring
      rw [value, cardS] at g
      rcases g with zero | full
      · left
        rcases mul_eq_zero.mp zero with h | h
        · exact absurd (by exact_mod_cast h) Vpos.ne'
        · exact h
      · right
        rw [norm_mul, Complex.norm_natCast] at full
        have := mul_left_cancel₀ Vpos.ne' (full.trans (mul_comm _ _))
        exact this
    obtain empty | ⟨c₀, H, hH⟩ := coset_of_characterSums φ orth U sums
    · exact absurd ((supp _).mp ha₀) (by rw [empty]; simp)
    exact ⟨c₀, H, fun a => (supp _).trans (hH _)⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH SymPlGH.Structure.Primary
open scoped Classical Matrix BigOperators ComplexConjugate

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "ι" => F.complexEmbedding

/-- The evaluation of characters at a point of the group. -/
def evalChar (G : Type) [CommGroup G] : G →* ((G →* ℂˣ) →* ℂˣ) where
  toFun g := { toFun := fun χ => χ g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  map_one' := by ext χ; simp
  map_mul' g h := by ext χ; simp

/-- Lemma 10.2 on both shores: under flatness of all actual
binaries, the support of every normalized moment is a rectangle in the odd and
two-power labels and its odd part is a coset, of the row group on the rows and
of its dual on the columns. -/
theorem momentSupport_of_binaryTorsion {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K)
    (C : Matrix (Fin n) (Fin n) F.K) (row column : Fin q ≃ Fin m × Fin n)
    {G : Type} [CommGroup G] [Fintype G] (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    {t N : ℕ} (NPos : 0 < N) (odd : Odd (Nat.card G))
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (read : ∀ i j, ι (A i j) = (oddColumns j (oddRows i) : ℂ))
    (hadD : (Matrix.of fun i j => ι (D.core i j)).IsHadamard) (qPos : 0 < q)
    (periodic : ∀ i j, D.core i j ^ D.period = 1) (wide : 2 ≤ D.period)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨ D.normalizedMomentAt side d i ^ N = 1)
    (torsion : ∀ A : Matrix (Fin (l + r)) (Fin (l + r)) F.K,
      PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A →
        HasTorsionRatios (fun p : Fin (l + r) × Fin (l + r) => A p.1 p.2))
    (twinL : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.leftNativeTwinIndicator)
    (twinR : PlanarBinaryGraphValue (Set.range D.shoreExchanged.nativeOrientedTable)
      D.shoreExchanged.leftNativeTwinIndicator)
    (leftOnto : Function.Surjective D.leftClass) (rightOnto : Function.Surjective D.rightClass) :
    (∀ (side : Bool) (d : ℕ) (a : Fin m) (b : Fin n),
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 ↔
        (∃ y, D.normalizedMomentAt side d ((if side then column else row).symm (a, y)) ≠ 0) ∧
        (∃ x, D.normalizedMomentAt side d ((if side then column else row).symm (x, b)) ≠ 0)) ∧
    (∀ d b, CosetSupport oddRows (fun a => D.normalizedMomentAt false d (row.symm (a, b)))) ∧
    (∀ d b, CosetSupport oddColumns (fun a => D.normalizedMomentAt true d (column.symm (a, b)))) := by
  let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
  have oddG : Odd (Fintype.card G) := by rwa [← Nat.card_eq_fintype_card]
  have unitCore (i j : Fin q) : ‖ι (D.core i j)‖ = 1 := by
    have := hadD.apply_mem i j
    rw [Unitary.mem_iff] at this
    have h := this.2
    simp only [Matrix.of_apply] at h
    change ι (D.core i j) * (starRingEnd ℂ) (ι (D.core i j)) = 1 at h
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have : ‖ι (D.core i j)‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (ι (D.core i j)), sq_nonneg (‖ι (D.core i j)‖ - 1)]
  have unitMoment (side : Bool) (d : ℕ) (i : Fin q) : D.normalizedMomentAt side d i = 0 ∨
      ‖ι (D.normalizedMomentAt side d i)‖ = 1 :=
    (roots side d i).imp_right fun h => norm_eq_one_of_root NPos (by rw [← map_pow, h, map_one])
  have rowOrth (i i' : Fin q) : ∑ j, ι (D.core i j) * conj (ι (D.core i' j)) =
      if i = i' then (q : ℂ) else 0 := by
    have e := congrFun (congrFun hadD.mul_conjTranspose i) i'
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using e
  have colOrth (j j' : Fin q) : ∑ i, ι (D.core i j) * conj (ι (D.core i j')) =
      if j = j' then (q : ℂ) else 0 := by
    have e := congrFun (congrFun hadD.conjTranspose_mul j') j
    rw [show (∑ i, ι (D.core i j) * conj (ι (D.core i j'))) =
        ∑ i, star (ι (D.core i j')) * ι (D.core i j) from
      Finset.sum_congr rfl fun i _ => mul_comm _ _]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using e
  -- the left shore
  have leftSide (d : ℕ) := D.leftMomentSupport_of_flat A C row column oddRows oddColumns
    (MonoidHom.id _) oddG (fun χ g => by
      simp only [MonoidHom.id_apply]
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
    (fun g => by simpa using sum_homs_apply g) tensor innerRoots read rowOrth qPos d
    (fun j j' => D.leftSupportGram_flat torsion twinL rightOnto wide periodic unitCore
      (unitMoment false) d j j')
  -- the right shore through the exchanged data
  let D' := D.shoreExchanged
  have tensor' (j i : Fin q) : D'.core j i = A.transpose (column j).1 (row i).1 *
      C.transpose (column j).2 (row i).2 := tensor i j
  have read' (a b : Fin m) : ι (A.transpose a b) = (evalChar G (oddRows b) (oddColumns a) : ℂ) :=
    read b a
  have rightSide (d : ℕ) := D'.leftMomentSupport_of_flat A.transpose C.transpose column row
    oddColumns oddRows (evalChar G) oddG (fun g χ => by
      change (χ g : ℂ) ^ _ = 1
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
    (fun χ => by simpa [evalChar] using sum_hom_apply χ) tensor' (fun i j => innerRoots j i) read'
    colOrth qPos d
    (fun j j' => D'.leftSupportGram_flat (D.swapped_binary_torsion torsion) twinR leftOnto wide
      (fun i j => periodic j i) (fun i j => unitCore j i) (unitMoment true) d j j')
  refine ⟨fun side d a b => ?_, fun d b => (leftSide d).2 b, fun d b => (rightSide d).2 b⟩
  cases side
  · exact (leftSide d).1 a b
  · exact (rightSide d).1 a b

end SymPlGH.TwoSorted.TwinPhaseCompletionData

namespace SymPlGH.Evaluation.Sorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (CosetSupport)
open SymPlGH.Structure.Primary SymPlGH.FiniteType SymPlGH.Assembly
open scoped Classical Matrix BigOperators

/-- The two phase laws of Theorem 10.1 (`twoPart`, `oddPart` of
`MomentLaws`) under finite type of the moment diagrams, given the support laws
of Lemma 10.2 (rectangle and cosets, `momentSupport_of_binaryTorsion`). -/
def PhaseNecessity : Prop :=
  ∀ {F : ExactFieldPresentation} {l r q m n : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
    (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddPeriod t : ℕ),
    0 < q → Odd oddPeriod → D.couponExponent = D.period → D.HasReducedCore →
    Nonempty D.UniformZerothMoments →
    (∀ i j, D.core i j ^ D.period = 1) →
    (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard →
    (∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2) →
    (∀ i j, A i j ^ oddPeriod = 1) → (∀ i j, C i j ^ (2 ^ t : ℕ) = 1) →
    (C.map F.complexEmbedding).IsHadamard → Odd (Nat.card G) →
    (∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ)) →
    D.period ∣ oddPeriod * 2 ^ t →
    (∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1) →
    (∀ arity (word : Fin arity → Bool), (unmarkedRays D.normalizedCompletedPalette word).Finite) →
    (∀ (side : Bool) (d : ℕ) (a : Fin m) (b : Fin n),
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 ↔
        (∃ y, D.normalizedMomentAt side d ((if side then column else row).symm (a, y)) ≠ 0) ∧
        (∃ x, D.normalizedMomentAt side d ((if side then column else row).symm (x, b)) ≠ 0)) →
    (∀ d b, CosetSupport oddRows (fun a => D.normalizedMomentAt false d (row.symm (a, b)))) →
    (∀ d b, CosetSupport oddColumns (fun a => D.normalizedMomentAt true d (column.symm (a, b)))) →
    D.MomentLaws row column oddRows oddColumns oddPeriod t

private theorem pow_dvd_eq_one' {K : Type} [Monoid K] {z : K} {a b : ℕ} (h : a ∣ b) (hz : z ^ a = 1) :
    z ^ b = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, hz, one_pow]

private theorem rootOrZero_dvd' {K : Type} [MonoidWithZero K] {z : K} {a b : ℕ} (h : a ∣ b)
    (hz : z = 0 ∨ z ^ a = 1) : z = 0 ∨ z ^ b = 1 :=
  hz.imp_right (pow_dvd_eq_one' h)

/-- `PrimaryNecessity` from the phase laws of Theorem 10.1: as
`primaryNecessity_of_fields`, with the support laws of Lemma 10.2 proved
(`momentSupport_of_binaryTorsion`). -/
theorem primaryNecessity_of_phases (phases : PhaseNecessity) : PrimaryNecessity := by
  intro l r F B L frt
  let h := L.period
  have hpos : 0 < h := L.period_pos
  have wide : 2 ≤ h := L.two_le_period
  refine ⟨h, hpos, dvd_rfl, ?_⟩
  intro D κ period coupon left right rowOne colOne live scaled gauge
  obtain ⟨ρ, σ, hρ, hσ, read⟩ := gauge
  have Ltors (a b : Fin L.order) : L.core a b ^ h = 1 := L.core_pow_period a b
  obtain ⟨periodic, rows, columns⟩ :=
    coreLaws_of_gauge hpos D.core L.core L.hadamard Ltors ρ σ hρ hσ read
  have hadD := hadamard_of_gauge hpos L.order_pos D.core L.core L.hadamard Ltors ρ σ hρ hσ read
  have finite (arity : ℕ) (word : Fin arity → Bool) :
      (unmarkedRays D.normalizedCompletedPalette word).Finite :=
    D.finite_unmarkedNormalizedRays_of_lift L frt hpos dvd_rfl κ period coupon left right live
      scaled ⟨ρ, σ, hρ, hσ, read⟩ word
  let _ : CharZero F.K := F.charZero
  have onto {k o : ℕ} (cls : Fin k → Fin o) {size : ℕ} (pos : 0 < size)
      (card : ∀ i, Fintype.card {x // cls x = i} = size) : Function.Surjective cls := fun i => by
    have : 0 < Fintype.card {x // cls x = i} := (card i).symm ▸ pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have leftCard (i : Fin L.order) : Fintype.card {x // D.leftClass x = i} = L.rowSize := by
    rw [left]; exact L.row_card i
  have rightCard (j : Fin L.order) : Fintype.card {y // D.rightClass y = j} = L.colSize := by
    rw [right]; exact L.col_card j
  have leftOnto := onto D.leftClass L.rowSize_pos leftCard
  have rightOnto := onto D.rightClass L.colSize_pos rightCard
  have : Nonempty (Fin l) := ⟨(leftOnto ⟨0, L.order_pos⟩).choose⟩
  have : Nonempty (Fin r) := ⟨(rightOnto ⟨0, L.order_pos⟩).choose⟩
  have balance {k o : ℕ} (cls : Fin k → Fin o) {size : ℕ}
      (card : ∀ i, Fintype.card {x // cls x = i} = size) (i : Fin o) :
      (∑ x : Fin k with cls x = i, (1 : F.K)) = size := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card i, Fintype.card_subtype]
  have periodic' : ∀ i j, D.core i j ^ D.couponExponent = 1 := by rw [coupon]; exact periodic
  have couponPos : 0 < D.couponExponent := by rw [coupon]; exact hpos
  have unitL (a : Fin l) : D.leftPhase a ^ (h - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel (by omega), ← period]; exact D.leftPhase_pow a
  have unitR (b : Fin r) : D.rightPhase b ^ (h - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel (by omega), ← period]; exact D.rightPhase_pow b
  have qLive : ((L.order : ℕ) : F.K) ≠ 0 := Nat.cast_ne_zero.mpr L.order_pos.ne'
  obtain ⟨res⟩ := D.normalizedMomentResources_of_sortedFRT live scaled frt couponPos periodic'
    leftOnto rightOnto (exponent := h - 1) (by omega) unitL unitR
    (Nat.cast_ne_zero.mpr L.rowSize_pos.ne') (Nat.cast_ne_zero.mpr L.colSize_pos.ne')
    (balance D.leftClass leftCard) (balance D.rightClass rightCard) qLive rows columns
  let N := h * (res.leftOrder * res.rightOrder)
  have NPos : 0 < N := Nat.mul_pos hpos (Nat.mul_pos res.leftPositive res.rightPositive)
  obtain ⟨a, m, mOdd, Neq⟩ := Nat.exists_eq_two_pow_mul_odd NPos.ne'
  have hEven : Even h := L.period_even
  have aPos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with a0 | a0
    · exfalso
      rw [a0, pow_zero, one_mul] at Neq
      have : Even N := hEven.mul_right _
      rw [Neq] at this
      exact (Nat.not_even_iff_odd.mpr mOdd) this
    · exact a0
  have NEq : N = m * 2 ^ a := by rw [Neq, mul_comm]
  have hN : h ∣ m * 2 ^ a := NEq ▸ dvd_mul_right _ _
  have uN : res.leftOrder ∣ m * 2 ^ a :=
    NEq ▸ (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have vN : res.rightOrder ∣ m * 2 ^ a :=
    NEq ▸ (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have gradeN : D.gradeOrder ∣ m * 2 ^ a := D.gradeOrder_dvd_period.trans (period ▸ hN)
  have rayFinite (side : Bool) :
      (ResidueBoundaryGadget.rays D.normalizedCompletedPalette (fun _ : Fin 2 => side)).Finite :=
    finite_rays_of_unmarked_of_rootOrder (m * 2 ^ a) (NEq ▸ NPos)
      (fun mark x => rootOrZero_dvd' uN (res.leftRootOrZero mark x))
      (fun mark y => rootOrZero_dvd' vN (res.rightRootOrZero mark y)) (finite 2 _)
  obtain ⟨m', n', A, C, row, column, G, _, _, oddRows, oddColumns, tensor, outerRoots, innerRoots,
      hadC, oddG, readA⟩ :=
    exists_primarySplit_of_finiteRays D.normalizedCompletedPalette L.order_pos m a mOdd aPos
      (fun i j => pow_dvd_eq_one' hN (periodic i j)) gradeN gradeN hadD
      ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩ rowOne colOne rayFinite
  have roots (side : Bool) (d : ℕ) (i : Fin L.order) : D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (m * 2 ^ a) = 1 := by
    cases side
    · have := rootOrZero_dvd' uN (res.leftRootOrZero
        (Fin.cast D.normalizedCompleted_leftFields_length.symm (D.degreeResidue d)) i)
      simp only [TwinPhaseCompletionData.normalizedCompletedPresentation, List.get_ofFn] at this
      simp only [TwinPhaseCompletionData.normalizedMomentAt]
      exact this
    · have := rootOrZero_dvd' vN (res.rightRootOrZero
        (Fin.cast D.normalizedCompleted_rightFields_length.symm (D.degreeResidue d)) i)
      simp only [TwinPhaseCompletionData.normalizedCompletedPresentation, List.get_ofFn] at this
      simp only [TwinPhaseCompletionData.normalizedMomentAt]
      exact this
  have reduced : D.HasReducedCore := D.hasReducedCore_of_shores leftOnto rightOnto
    (fun i => ⟨⟨0, L.order_pos⟩, fun z => by
      have := periodic i ⟨0, L.order_pos⟩; rw [z, zero_pow (by omega)] at this; exact zero_ne_one this⟩)
    (fun j => ⟨⟨0, L.order_pos⟩, fun z => by
      have := periodic ⟨0, L.order_pos⟩ j; rw [z, zero_pow (by omega)] at this; exact zero_ne_one this⟩)
    (fun i i' s sLive prop => TwinPhaseCompletionData.eq_of_proportional_rows L.order_pos rows i i' s sLive prop)
    (fun j j' s sLive prop => TwinPhaseCompletionData.eq_of_proportional_rows (M := fun j i => D.core i j) L.order_pos
      columns j j' s sLive prop)
  have Z : Nonempty D.UniformZerothMoments :=
    ⟨{ left := Units.mk0 (L.rowSize : F.K) (Nat.cast_ne_zero.mpr L.rowSize_pos.ne')
       right := Units.mk0 (L.colSize : F.K) (Nat.cast_ne_zero.mpr L.colSize_pos.ne')
       leftMoment := fun i => TwinPhaseCompletionData.classMoment_zero_of_card _ _ i (leftCard i)
       rightMoment := fun j => TwinPhaseCompletionData.classMoment_zero_of_card _ _ j (rightCard j) }⟩
  have periodD : D.period ∣ m * 2 ^ a := period ▸ hN
  have periodicD : ∀ i j, D.core i j ^ D.period = 1 := period ▸ periodic
  have torsion := D.nativeBinary_hasTorsionRatios_of_sortedFRT live scaled frt
  have twinL := D.leftNativeTwinIndicator_actual (L.colSize : F.K) (L.order : F.K)
    (Nat.cast_ne_zero.mpr L.colSize_pos.ne') qLive (h - 1) (by omega) unitR
    (balance D.rightClass rightCard) rows
  have twinR := D.shoreExchanged.leftNativeTwinIndicator_actual (L.rowSize : F.K) (L.order : F.K)
    (Nat.cast_ne_zero.mpr L.rowSize_pos.ne') qLive (h - 1) (by omega) unitL
    (balance D.leftClass leftCard) columns
  obtain ⟨rect, leftCoset, rightCoset⟩ := D.momentSupport_of_binaryTorsion A C row column
    oddRows oddColumns (N := m * 2 ^ a) (NEq ▸ NPos) oddG tensor innerRoots readA hadD
    L.order_pos periodicD (period ▸ wide) roots torsion twinL twinR leftOnto rightOnto
  exact ⟨m', n', A, C, row, column, G, inferInstance, inferInstance, oddRows, oddColumns, m, a,
    L.order_pos, mOdd, tensor, outerRoots, innerRoots, hadC, oddG, readA, periodD, roots,
    phases D A C row column oddRows oddColumns m a L.order_pos mOdd (coupon.trans period.symm)
      reduced Z periodicD hadD tensor outerRoots innerRoots hadC oddG readA periodD roots finite
      rect leftCoset rightCoset,
    finite⟩


/-- `Frontier.sortedEvaluation` from the two cyclic evaluators at roots and the
phase laws of Theorem 10.1. -/
theorem sortedEvaluation_of_phases_atRoots (even : EvenCyclicEvaluatorsAtRoots)
    (odd : OddCyclicEvaluatorsAtRoots) (phases : PhaseNecessity) :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT →
      SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 :=
  fun F B sheet finite => hasPolynomialTimeAlgorithm_of_splitDataAtRoots even odd
    (splitData_of_necessity (primaryNecessity_of_phases phases) F B sheet finite)

end SymPlGH.Evaluation.Sorted
