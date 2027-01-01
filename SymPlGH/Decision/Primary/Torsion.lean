module

public import SymPlGH.Problem.Binary.BinaryFiniteType
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity

/-!
# Torsion ratios under the operations of the primary factorization

Lemmas 11.2 and 11.3: the finite-lines assertion for `Z_odd` and the passage of flatness
through the factorization.

* `hasTorsionRatios_of_easyMark`: a zero-or-quadratic-coset table on a finite abelian group
  killed by `n` has torsion ratios: its nonzero values are one scalar times values of a quadratic
  phase, which are `2n`-th roots of unity (`GroupCopyQuadraticPhase.pow_two_annihilator`).
* `HasTorsionRatios.comp`, `.mul`, `.mul_torsion`, `.of_map`, `.map`: pullback, products of
  tables with torsion ratios, multiplication by a nowhere-zero torsion diagonal, and transport
  along an injective ring map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH SymPlGH.Core

variable {K : Type*} [Field K]

/-- Torsion ratios are preserved by reindexing. -/
theorem HasTorsionRatios.comp {I J : Type*} {g : J → K} (hg : HasTorsionRatios g) (φ : I → J) :
    HasTorsionRatios (fun i => g (φ i)) :=
  fun i j hi hj => hg (φ i) (φ j) hi hj

/-- The pointwise product of two tables with torsion ratios has torsion ratios. -/
theorem HasTorsionRatios.mul {I : Type*} {f g : I → K} (hf : HasTorsionRatios f)
    (hg : HasTorsionRatios g) : HasTorsionRatios (fun i => f i * g i) := by
  intro i j hi hj
  have fi : f i ≠ 0 := left_ne_zero_of_mul hi
  have gi : g i ≠ 0 := right_ne_zero_of_mul hi
  have fj : f j ≠ 0 := left_ne_zero_of_mul hj
  have gj : g j ≠ 0 := right_ne_zero_of_mul hj
  have split : f i * g i / (f j * g j) = (f i / f j) * (g i / g j) := by
    field_simp
  rw [split]
  exact (Commute.all _ _).isOfFinOrder_mul (hf i j fi fj) (hg i j gi gj)

/-- A torsion multiplier at every point keeps torsion ratios. -/
theorem HasTorsionRatios.mul_torsion {I : Type*} {g u : I → K} (hg : HasTorsionRatios g)
    (hu : ∀ i, IsOfFinOrder (u i)) : HasTorsionRatios (fun i => u i * g i) := by
  apply HasTorsionRatios.mul _ hg
  intro i j _ _
  obtain ⟨a, ha, pa⟩ := isOfFinOrder_iff_pow_eq_one.mp (hu i)
  obtain ⟨b, hb, pb⟩ := isOfFinOrder_iff_pow_eq_one.mp (hu j)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨a * b, Nat.mul_pos ha hb, ?_⟩
  rw [div_pow, pow_mul, pa, one_pow, mul_comm a b, pow_mul, pb, one_pow, div_one]

/-- A constant multiplier keeps torsion ratios. -/
theorem HasTorsionRatios.const_mul {I : Type*} {g : I → K} (hg : HasTorsionRatios g) (c : K) :
    HasTorsionRatios (fun i => c * g i) := by
  intro i j hi hj
  have ci : c ≠ 0 := left_ne_zero_of_mul hi
  have gi : g i ≠ 0 := right_ne_zero_of_mul hi
  have gj : g j ≠ 0 := right_ne_zero_of_mul hj
  rw [mul_div_mul_left _ _ ci]
  exact hg i j gi gj

/-- Torsion ratios pull back along an injective ring map. -/
theorem HasTorsionRatios.of_map {I L : Type*} [Field L] (e : K →+* L) {f : I → K}
    (h : HasTorsionRatios fun i => e (f i)) : HasTorsionRatios f := by
  intro a b ha hb
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (h a b ((map_ne_zero e).mpr ha) ((map_ne_zero e).mpr hb))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, e.injective ?_⟩
  rw [map_pow, map_div₀, hpow, map_one]

/-- Torsion ratios push forward along a ring map. -/
theorem HasTorsionRatios.map {I L : Type*} [Field L] (e : K →+* L) {f : I → K}
    (h : HasTorsionRatios f) : HasTorsionRatios fun i => e (f i) := by
  intro a b ha hb
  have fa : f a ≠ 0 := fun z => ha (by simp [z])
  have fb : f b ≠ 0 := fun z => hb (by simp [z])
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h a b fa fb)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_div₀, ← map_pow, hpow, map_one]

/-- **Finite lines of a quadratic-coset table** (Lemma 10.8): a zero-or-quadratic-coset
table on an additive group killed by `n > 0` has torsion ratios. -/
theorem hasTorsionRatios_of_easyMark {A : Type*} [AddCommGroup A] {Φ : A → ℂ}
    (h : GroupCopyEasyMark Φ) (n : ℕ) (npos : 0 < n) (kill : ∀ x : A, n • x = 0) :
    HasTorsionRatios Φ := by
  rcases h with zero | ⟨⟨Q⟩⟩
  · intro i _ hi _
    exact absurd (congrFun zero i) hi
  have inside {i : A} (hi : Φ i ≠ 0) : i - Q.shift ∈ Q.subgroup := by
    by_contra out
    exact hi (Q.outside_coset i out)
  have read {i : A} (hi : Φ i ≠ 0) : Φ i = Q.scalar * Q.phase ⟨i - Q.shift, inside hi⟩ := by
    have := Q.on_coset ⟨i - Q.shift, inside hi⟩
    simpa using this
  have root (x : Q.subgroup) : Q.phase x ^ (2 * n) = 1 :=
    Q.phase_quadratic.pow_two_annihilator n (fun y => Subtype.ext (by simpa using kill y.val)) x
  intro i j hi hj
  rw [read hi, read hj, mul_div_mul_left _ _ Q.scalar_ne_zero]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, ?_⟩
  rw [div_pow, root, root, div_one]

end SymPlGH.Decision.Primary
