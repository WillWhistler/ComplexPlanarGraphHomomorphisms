module

public import SymPlGH.Paper.Section21BitsComplex
public import SymPlGH.Paper.Separation.QuotientDeterminant
public import SymPlGH.Paper.Separation.QuotientInTorus

/-!
# Parametrisations of the Ising torus, and Lemma 21.3 for each of them

The standing notation of Sections 21 and 22: `𝒯` is the Ising torus of the block (Lemma 21.2) and
`z ↦ 𝒯(z)` a parametrisation of it by monomials. In the Lean text a parametrisation is an exponent
table `exponent` with `N ∈ 𝒯 ↔ ∃ z, N = 𝒯(z)` for every table `N` of nonzero algebraic numbers.

When one side has more than one colour the algebraic points of `𝒯` are the tables satisfying the
saturated relations of the zero-free gadget values, so a parametrisation of `𝒯` is a
parametrisation of those tables. When both sides have one colour, `𝒯` is the set of all nonzero
numbers, every deformed block is a nonzero multiple of the block, and the top projections are `1`.

* `complete_of_torusParametrisation`: a parametrisation of `𝒯` parametrises the tables with the
  saturated relations, when one side has more than one colour.
* `mem_isingTorus_of_small`: with one colour on each side every table lies in `𝒯`.
* `FixedTopProjections.smulFun`: the data of Lemma 22.4 for a family multiplied by a scalar
  function.
* `isTopEigenprojection_one_of_subsingleton`: the top projection of a positive `1 × 1` matrix.
* `BitsComplex.bits_of_block_full`: **Lemma 21.3** for every parametrisation of `𝒯`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Matrix BigOperators

section Scaling

variable {T : Type} [Fintype T] {m n : ℕ}

/-- The data of Lemma 22.4 for a family `B(z)` give the same data for `k(z) B(z)`, for every
scalar function `k` without zero at the tuples with nonzero coordinates. -/
def FixedTopProjections.smulFun {B : (T → ℂ) → Matrix (Fin m) (Fin n) ℂ}
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections B avoid) (k : (T → ℂ) → ℂ)
    (hk : ∀ z : T → ℂ, (∀ t, z t ≠ 0) → k z ≠ 0) :
    FixedTopProjections (fun z => k z • B z) avoid :=
  have h0 : (0 : ℝ) < ‖k X.z₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk _ (X.live _ X.mem))) 2
  have s0 : ((‖k X.z₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  { U := X.U
    z₀ := X.z₀
    left := X.left
    right := X.right
    isOpen := X.isOpen
    connected := X.connected
    mem := X.mem
    sample := X.sample
    live := X.live
    generic := X.generic
    leftSupport := fun z hz i j => by
      have h1 : (0 : ℝ) < ‖k z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk z (X.live z hz))) 2
      have s1 : ((‖k z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
      simp only [GramClassIndex.gram_smul, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
      rw [and_iff_right s1, and_iff_right s0]
      exact X.leftSupport z hz i j
    rightSupport := fun z hz i j => by
      have h1 : (0 : ℝ) < ‖k z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk z (X.live z hz))) 2
      have s1 : ((‖k z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
      simp only [gram_smul', Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
      rw [and_iff_right s1, and_iff_right s0]
      exact X.rightSupport z hz i j
    leftPhase := fun z hz i j h => by
      have h1 : (0 : ℝ) < ‖k z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk z (X.live z hz))) 2
      simp only [GramClassIndex.gram_smul, Matrix.smul_apply, smul_eq_mul, phase_smul_pos h1,
        phase_smul_pos h0] at h ⊢
      exact X.leftPhase z hz i j (right_ne_zero_of_mul h)
    rightPhase := fun z hz i j h => by
      have h1 : (0 : ℝ) < ‖k z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk z (X.live z hz))) 2
      simp only [gram_smul', Matrix.smul_apply, smul_eq_mul, phase_smul_pos h1,
        phase_smul_pos h0] at h ⊢
      exact X.rightPhase z hz i j (right_ne_zero_of_mul h)
    leftTop := fun z hz s => by
      have h1 : (0 : ℝ) < ‖k z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk z (X.live z hz))) 2
      simp only [GramClassIndex.gram_smul]
      exact (X.leftTop z hz s).smul_pos h1
    rightTop := fun z hz s => by
      have h1 : (0 : ℝ) < ‖k z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hk z (X.live z hz))) 2
      simp only [gram_smul']
      exact (X.rightTop z hz s).smul_pos h1 }

omit [Fintype T] in
@[simp] theorem FixedTopProjections.smulFun_z₀ {B : (T → ℂ) → Matrix (Fin m) (Fin n) ℂ}
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections B avoid) (k : (T → ℂ) → ℂ)
    (hk : ∀ z : T → ℂ, (∀ t, z t ≠ 0) → k z ≠ 0) : (X.smulFun k hk).z₀ = X.z₀ := rfl

end Scaling

section OneColour

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
/-- The diagonal of `M M^*` is the squared norm of the row. -/
theorem gram_diagonal_eq_rowSquaredNorm (M : Matrix X Y ℂ) (x : X) :
    (M * Mᴴ) x x = (rowSquaredNorm M x : ℂ) := by
  rw [rowSquaredNorm, Complex.ofReal_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun a _ => by
    simpa only [Matrix.conjTranspose_apply, starRingEnd_apply, Complex.ofReal_pow]
      using Complex.mul_conj' (M x a))

/-- On one colour, the matrix `g` with `g > 0` has the top projection `1`. -/
theorem isTopEigenprojection_one_of_subsingleton [DecidableEq X] [Subsingleton X] [Nonempty X]
    {G : Matrix X X ℂ} {g : ℝ} (hg : 0 < g) (read : ∀ x, G x x = (g : ℂ)) :
    IsTopEigenprojection G 1 := by
  have Gv : ∀ v : X → ℂ, G *ᵥ v = (g : ℂ) • v := by
    intro v
    funext x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single x (fun y hy => absurd (Subsingleton.elim y x) hy), read]
  refine ⟨Matrix.one_mul 1, Matrix.conjTranspose_one, g, ⟨fun _ => 1, ?_, Gv _⟩, ?_, fun v => ?_⟩
  · intro h
    have := congrFun h (Classical.arbitrary X)
    simp at this
  · intro μ v hv eig
    rw [Gv] at eig
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have h1 := congrFun eig x
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (g : ℂ) = μ := mul_right_cancel₀ hx h1
    rw [← h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  · rw [Matrix.one_mulVec]
    exact ⟨fun _ => rfl, fun _ => Gv v⟩

/-- On one colour, the top projection of `M M^*` is `1` when the row of `M` is not zero. -/
theorem eq_one_of_isTopEigenprojection_gram [DecidableEq X] [Subsingleton X] [Nonempty X] {M : Matrix X Y ℂ}
    (live : ∀ x, ∃ y, M x y ≠ 0) {P : Matrix X X ℂ} (hP : IsTopEigenprojection (M * Mᴴ) P) :
    P = 1 := by
  let x₀ : X := Classical.arbitrary X
  have pos : 0 < rowSquaredNorm M x₀ := rowSquaredNorm_positive M x₀ (live x₀)
  refine hP.unique (isTopEigenprojection_one_of_subsingleton pos fun x => ?_)
  rw [Subsingleton.elim x x₀]
  exact gram_diagonal_eq_rowSquaredNorm M x₀

end OneColour

open scoped Classical

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

section Torus

/-- When one side has more than one colour, an algebraic table satisfies the saturated relations
of the zero-free gadget values exactly when it is a point of the Ising torus. -/
theorem respects_iff_mem_isingTorus {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (N : Dom 0 × Dom 1 → Qbarˣ) :
    D.RespectsActualCrossRelations N ↔ N ∈ isingTorus D 0 1 Qbar :=
  ⟨mem_isingTorus_of_respectsActualCrossRelations D,
    respectsActualCrossRelations_of_mem_isingTorus D large⟩

/-- When one side has more than one colour, a parametrisation of the Ising torus by monomials
parametrises the tables with the saturated relations. -/
theorem complete_of_torusParametrisation {T : Type} [Fintype T] {shore : Fin 2}
    (large : 1 < Fintype.card (Dom shore)) {exponent : Fin l → Fin r → T → ℤ}
    (param : ∀ N : Dom 0 × Dom 1 → Qbarˣ,
      N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : T → Qbarˣ, N = laurentDresser exponent z) :
    ∀ N : Dom 0 × Dom 1 → Qbarˣ,
      D.RespectsActualCrossRelations N ↔ ∃ z : T → Qbarˣ, N = laurentDresser exponent z :=
  fun N => (respects_iff_mem_isingTorus D large N).trans (param N)

omit D in
/-- With at most one colour on every side, both sides have at most one colour. -/
theorem subsingleton_dom_of_small (small : ¬ ∃ shore : Fin 2, 1 < Fintype.card (Dom shore))
    (shore : Fin 2) : Subsingleton (Dom shore) :=
  Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp fun h => small ⟨shore, h⟩)

omit D in
theorem subsingleton_left_of_small (small : ¬ ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)) :
    Subsingleton (Fin l) := by
  refine Fintype.card_le_one_iff_subsingleton.mp ?_
  rw [Fintype.card_fin, ← SymPlGH.Structure.Cross.card_leftDomain (l := l) (r := r)]
  exact not_lt.mp fun h => small ⟨0, h⟩

omit D in
theorem subsingleton_right_of_small (small : ¬ ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)) :
    Subsingleton (Fin r) := by
  refine Fintype.card_le_one_iff_subsingleton.mp ?_
  rw [Fintype.card_fin, ← SymPlGH.Structure.Cross.card_rightDomain (l := l) (r := r)]
  exact not_lt.mp fun h => small ⟨1, h⟩

/-- With one colour on each side, every table of nonzero numbers is a point of the Ising torus. -/
theorem mem_isingTorus_of_small (small : ¬ ∃ shore : Fin 2, 1 < Fintype.card (Dom shore))
    {K : Type*} [Field K] (P : Dom 0 × Dom 1 → Kˣ) : P ∈ isingTorus D 0 1 K := by
  have : Subsingleton (Dom 0) := subsingleton_dom_of_small small 0
  have : Subsingleton (Dom 1) := subsingleton_dom_of_small small 1
  intro γ hγ
  have γ0 : γ = 0 := by
    funext i
    have hsum : (∑ i, γ i) = 0 := hγ.1
    rw [Fintype.sum_subsingleton _ i] at hsum
    exact hsum
  rw [γ0]
  change (∏ i, P i ^ ((0 : Dom 0 × Dom 1 → ℤ) i)) = 1
  simp

/-- With one colour on each side there is one twin class on each side. -/
theorem card_classes_of_small (small : ¬ ∃ shore : Fin 2, 1 < Fintype.card (Dom shore))
    (positiveLeft : 0 < l) (reduced : D.HasReducedCore) : q = 1 := by
  have : Subsingleton (Dom 0) := subsingleton_dom_of_small small 0
  have le : Fintype.card (Fin q) ≤ Fintype.card (Dom 0) :=
    Fintype.card_le_of_surjective _ (D.quotientClass_surjective reduced 0)
  have pos : 0 < Fintype.card (Fin q) := Fintype.card_pos_iff.mpr
    ⟨D.quotientClass (leftDomainEquiv l r ⟨0, positiveLeft⟩).val⟩
  have one : Fintype.card (Dom 0) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  rw [Fintype.card_fin] at le pos
  omega

/-- A bijection of one twin class with `[m] × 𝔽₂^e` has `m = 1` and `e = 0`. -/
theorem bits_trivial_of_one {e m : ℕ} (hq : q = 1) (bits : Fin q ≃ Fin m × Cube e) :
    m = 1 ∧ e = 0 := by
  have size := Fintype.card_congr bits
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at size
  rw [hq] at size
  have hm : m = 1 := Nat.eq_one_of_mul_eq_one_right size.symm
  subst hm
  have h2 : 2 ^ e = 1 := by omega
  exact ⟨rfl, (Nat.pow_eq_one.mp h2).resolve_left (by norm_num)⟩

end Torus

section Deformed

variable {T : Type} [Fintype T]

/-- With one colour on each side, the block deformed at `z` is the monomial of `z` times the
block. -/
theorem dressedLaurentFamily_of_subsingleton [Subsingleton (Fin l)] [Subsingleton (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ) (i₀ : Fin l) (j₀ : Fin r) (z : T → ℂ) :
    D.dressedLaurentFamily exponent z =
      (∏ t, z t ^ exponent i₀ j₀ t) • D.numberedDressedMatrix 1 := by
  ext i j
  rw [Subsingleton.elim i i₀, Subsingleton.elim j j₀]
  change D.numberedDressedMatrix 1 i₀ j₀ * ∏ t, z t ^ exponent i₀ j₀ t = _
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The values of the trivial exponents satisfy the saturated relations. -/
theorem respects_laurentDresser_zero (z : T → Qbarˣ) :
    D.RespectsActualCrossRelations (laurentDresser (fun _ _ _ => (0 : ℤ)) z) := by
  have one : laurentDresser (l := l) (r := r) (fun _ _ _ => (0 : ℤ)) z = 1 := by
    funext x
    simp [laurentDresser]
  rw [one]
  intro e _
  change (∏ i, (1 : Qbarˣ) ^ e i) = 1
  simp

/-- **Lemma 22.4 with one colour on each side**, for every exponent table: the data
`FixedTopProjections` with the cleared quotient determinant as the avoided polynomial. -/
theorem exists_fixedTopProjections_quotient_isUnit_of_subsingleton
    [Nonempty (Fin l)] [Nonempty (Fin r)] [Subsingleton (Fin l)] [Subsingleton (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ) (reduced : D.HasReducedCore)
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ X : FixedTopProjections (D.dressedLaurentFamily exponent)
        (quotientDeterminant D reduced exponent),
      ∀ z ∈ X.U, IsUnit (deformedQuotient D reduced exponent z) := by
  let i₀ : Fin l := Classical.arbitrary _
  let j₀ : Fin r := Classical.arbitrary _
  obtain ⟨X₀⟩ := nonempty_fixedTopProjections D (fun _ _ _ => (0 : ℤ))
    (respects_laurentDresser_zero D) reduced zeroFree invertible notHard
    (quotientDeterminant D reduced exponent) (quotientDeterminant_ne_zero D reduced invertible exponent)
  let k : (T → ℂ) → ℂ := fun z => ∏ t, z t ^ exponent i₀ j₀ t
  have hk : ∀ z : T → ℂ, (∀ t, z t ≠ 0) → k z ≠ 0 := fun z live =>
    Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (live t)
  have family : (fun z => k z • D.dressedLaurentFamily (fun _ _ _ => (0 : ℤ)) z) =
      D.dressedLaurentFamily exponent := by
    funext z
    rw [dressedLaurentFamily_of_subsingleton D exponent i₀ j₀,
      dressedLaurentFamily_of_subsingleton D _ i₀ j₀]
    simp [k]
  let X : FixedTopProjections (D.dressedLaurentFamily exponent)
      (quotientDeterminant D reduced exponent) := family ▸ X₀.smulFun k hk
  exact ⟨X, fun z hz => isUnit_quotient_of_eval_ne_zero D reduced exponent (X.live z hz)
    (X.generic z hz)⟩

/-- With one colour on each side and no zero in the core, the deformed block has no zero entry
at the tuples with nonzero coordinates. -/
theorem dressedLaurentFamily_ne_zero_of_subsingleton [Nonempty (Fin l)] [Nonempty (Fin r)]
    [Subsingleton (Fin l)] [Subsingleton (Fin r)] (zeroFree : ∀ i j, D.core i j ≠ 0)
    (exponent : Fin l → Fin r → T → ℤ) {z : T → ℂ} (live : ∀ t, z t ≠ 0) (i : Fin l) (j : Fin r) :
    D.dressedLaurentFamily exponent z i j ≠ 0 := by
  have : Nonempty (Dom 0) := ⟨leftDomainEquiv l r (Classical.arbitrary _)⟩
  have : Nonempty (Dom 1) := ⟨rightDomainEquiv l r (Classical.arbitrary _)⟩
  rw [dressedLaurentFamily_of_subsingleton D exponent i j, Matrix.smul_apply, smul_eq_mul]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (live t))
    (D.dressedRows_live 1 zeroFree false _ _)

/-- With one colour on each side, the fixed top projections of Lemma 22.4 are `1`. -/
theorem fixedTopProjections_eq_one_of_subsingleton [Nonempty (Fin l)] [Nonempty (Fin r)]
    [Subsingleton (Fin l)] [Subsingleton (Fin r)] (zeroFree : ∀ i j, D.core i j ≠ 0)
    (exponent : Fin l → Fin r → T → ℤ) {avoid : MvPolynomial T ℂ}
    (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    X.left = 1 ∧ X.right = 1 := by
  have live := X.live _ X.mem
  have entry := dressedLaurentFamily_ne_zero_of_subsingleton D zeroFree exponent live
  constructor
  · exact eq_one_of_isTopEigenprojection_gram
      (fun i => ⟨Classical.arbitrary _, entry i _⟩) (X.leftTop _ X.mem X.sample)
  · have h := X.rightTop _ X.mem X.sample
    have h' : IsTopEigenprojection ((D.dressedLaurentFamily exponent X.z₀)ᴴ *
        (D.dressedLaurentFamily exponent X.z₀)ᴴᴴ) X.right := by
      rwa [Matrix.conjTranspose_conjTranspose]
    exact eq_one_of_isTopEigenprojection_gram (fun j => ⟨Classical.arbitrary _, by
      rw [Matrix.conjTranspose_apply]
      exact star_ne_zero.mpr (entry _ j)⟩) h'

end Deformed

namespace BitsComplex

open SeparationBits

/-- **Lemma 21.3** (the bit vectors of a block), for every parametrisation of the Ising torus by
monomials. Suppose that the bipartite problem of the block is not `#P`-hard, and let `exponent`
be a parametrisation of the Ising torus `𝒯` by monomials: `N ∈ 𝒯` exactly when `N = 𝒯(z)` for a
tuple `z` of nonzero algebraic numbers. There are `e`, `m ≥ 1` and bijections of the twin classes
of the left and of the right side with `[m] × 𝔽₂^e` such that every point of `𝒯` (every complex
point) is `c ∏_j η_j^{[s_j(x) ≠ s'_j(y)]}` with `c` and all `η_j` nonzero, `s(x)`, `s'(y)` the
bit-vector coordinates of the classes of `x` and `y` (`IsingProductBits`: also every algebraic
table with the saturated relations); and at every prime sample `𝒯(p)` the number `c` and all `η_j`
are positive rational numbers, the `η_j` different from `1` (`PrimeSampleBits`). -/
theorem bits_of_block_full {g : ℕ} {exponent : Fin l → Fin r → Fin g → ℤ}
    (positiveLeft : 0 < l) (positiveRight : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (param : ∀ N : Dom 0 × Dom 1 → Qbarˣ,
      N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) :
    ∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e), 1 ≤ m ∧
      (∀ P ∈ isingTorus D 0 1 ℂ, ∃ (c : ℂˣ) (η : Fin e → ℂˣ), ∀ x y, (P (x, y) : ℂ) =
        (c : ℂ) * cubeCoordinateProduct (fun j => (η j : ℂ))
          (leftBits (D.quotientClass x.val)).2 (rightBits (D.quotientClass y.val)).2) ∧
      IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)
  · obtain ⟨shore, large⟩ := large
    exact bits_of_block_core positiveLeft positiveRight reduced zeroFree invertible notHard
      (complete_of_torusParametrisation D large param)
  · have : Subsingleton (Dom 0) := subsingleton_dom_of_small large 0
    have : Subsingleton (Dom 1) := subsingleton_dom_of_small large 1
    have hq := card_classes_of_small D large positiveLeft reduced
    let x₀ : Dom 0 := leftDomainEquiv l r ⟨0, positiveLeft⟩
    let y₀ : Dom 1 := rightDomainEquiv l r ⟨0, positiveRight⟩
    have cardEq : Fintype.card (Fin q) = Fintype.card (Fin 1 × Cube 0) := by
      simp [hq]
    let bits : Fin q ≃ Fin 1 × Cube 0 := Fintype.equivOfCardEq cardEq
    have torus : IsingProductBits D bits bits := by
      intro N _
      refine ⟨N (x₀, y₀), fun j => j.elim0, fun x y => ?_⟩
      rw [Subsingleton.elim x x₀, Subsingleton.elim y y₀]
      simp [cubeCoordinateProduct]
    refine ⟨0, 1, bits, bits, le_rfl, isingProduct_complex torus reduced positiveLeft positiveRight,
      torus, fun p prime _ => ?_⟩
    let i₀ : Fin l := ⟨0, positiveLeft⟩
    let j₀ : Fin r := ⟨0, positiveRight⟩
    refine ⟨∏ t, ((p t : ℚ)) ^ exponent i₀ j₀ t, fun j => j.elim0,
      Finset.prod_pos fun t _ => zpow_pos (Nat.cast_pos.mpr (prime t).pos) _,
      fun j => j.elim0, fun x y => ?_⟩
    rw [Subsingleton.elim x x₀, Subsingleton.elim y y₀]
    have hx : (leftDomainEquiv l r).symm x₀ = i₀ := (leftDomainEquiv l r).symm_apply_apply _
    have hy : (rightDomainEquiv l r).symm y₀ = j₀ := (rightDomainEquiv l r).symm_apply_apply _
    simp only [laurentDresser, hx, hy, Units.coe_prod, Units.val_zpow_eq_zpow_val,
      IsingFamilies.primeTuple, Units.val_mk0, map_prod, map_zpow₀, map_natCast,
      cubeCoordinateProduct, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- **Lemma 21.3 (the bit vectors of a block).** The printed statement: `bits_of_block_full`. -/
alias bits_of_block := bits_of_block_full

end BitsComplex

end SymPlGH.Paper
