module

public import SymPlGH.Paper.Section22FixedLineFull

/-!
# Theorem 22.8 for every parametrisation of the Ising torus

Theorem 22.8 of the paper as printed, in the standing notation of Section 22: `z ↦ 𝒯(z)` is any
parametrisation of the Ising torus `𝒯` by monomials (`N ∈ 𝒯` exactly when `N = 𝒯(z)`), `B(z)` the
block deformed along it, the bit vectors `s(x)`, `s'(y)` and the number `m` are those of Lemma 21.3
(any data with the conclusions of that lemma), `z₀` is any sample of Lemma 22.4, and the indices
`a(x)`, `a'(y)` are any numbering of the Gram classes at `z₀` by `[m]`.

* `nonempty_fixedTopProjections_torus`: the data of Lemma 22.4 along any monomial family of points
  of `𝒯`, for any avoided polynomial.
* `SeparationBits.separation_bits_probes_full`: Theorem 22.8 with the probe conclusions on both
  sides.
* `SeparationBits.separation_bits_full`: **Theorem 22.8** as printed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open SymPlGH.Structure.Cross (complexTable unitPhase cubeWord card_shoreFibre isTorsion_of_unit
  gridFactor_cubeWord dressedCrossTable_read card_leftDomain card_rightDomain)
open scoped Matrix BigOperators ComplexConjugate

section Torus

open scoped Classical

variable {T : Type} [Fintype T]
variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- **Lemma 22.4 for any avoided polynomial**, along any monomial family `z ↦ 𝒯(z)` of points of
the Ising torus: the data `FixedTopProjections` exist. -/
theorem nonempty_fixedTopProjections_torus [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, laurentDresser exponent z ∈ isingTorus D 0 1 Qbar)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (avoid : MvPolynomial T ℂ) (avoidLive : avoid ≠ 0) :
    Nonempty (FixedTopProjections (D.dressedLaurentFamily exponent) avoid) := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains l r shore)
  · obtain ⟨shore, large⟩ := large
    exact nonempty_fixedTopProjections D exponent
      (fun z => (respects_iff_mem_isingTorus D large _).mpr (legal z)) reduced zeroFree invertible
      notHard avoid avoidLive
  · have := subsingleton_left_of_small large
    have := subsingleton_right_of_small large
    let i₀ : Fin l := Classical.arbitrary _
    let j₀ : Fin r := Classical.arbitrary _
    obtain ⟨X₀⟩ := nonempty_fixedTopProjections D (fun _ _ _ => (0 : ℤ))
      (respects_laurentDresser_zero D) reduced zeroFree invertible notHard avoid avoidLive
    let k : (T → ℂ) → ℂ := fun z => ∏ t, z t ^ exponent i₀ j₀ t
    have hk : ∀ z : T → ℂ, (∀ t, z t ≠ 0) → k z ≠ 0 := fun z live =>
      Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (live t)
    have family : (fun z => k z • D.dressedLaurentFamily (fun _ _ _ => (0 : ℤ)) z) =
        D.dressedLaurentFamily exponent := by
      funext z
      rw [dressedLaurentFamily_of_subsingleton D exponent i₀ j₀,
        dressedLaurentFamily_of_subsingleton D _ i₀ j₀]
      simp [k]
    exact ⟨family ▸ X₀.smulFun k hk⟩

end Torus

namespace SeparationBits

section Scaling

private theorem unitPhase_mul_pos {s : ℝ} (hs : 0 < s) (a : ℂ) :
    unitPhase ((s : ℂ) * a) = unitPhase a := by
  unfold unitPhase
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  by_cases ha : a = 0
  · simp [ha]
  · have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
    push_cast
    field_simp

private theorem unitPhase_real_pos {t : ℝ} (ht : 0 < t) : unitPhase (t : ℂ) = 1 := by
  unfold unitPhase
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact div_self (by exact_mod_cast ht.ne')

private theorem transpose_conj_mul_apply {X Y : Type*} [Fintype X] (M : Matrix X Y ℂ) (y y' : Y) :
    (Mᵀ * M.map (starRingEnd ℂ)) y y' = (Mᴴ * M) y' y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem gram_self_real {X Y : Type*} [Fintype Y] (M : Matrix X Y ℂ) (x : X) :
    (M * Mᴴ) x x = ((∑ y, Complex.normSq (M x y) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj]
  push_cast; rfl

private theorem gram_self_real' {X Y : Type*} [Fintype X] (M : Matrix X Y ℂ) (y : Y) :
    (Mᴴ * M) y y = ((∑ x, Complex.normSq (M x y) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm _ (M _ y),
    Complex.mul_conj]
  push_cast; rfl

private theorem gram_self_pos {X Y : Type*} [Fintype Y] (M : Matrix X Y ℂ) (x : X) {y : Y}
    (h : M x y ≠ 0) : 0 < ∑ y, Complex.normSq (M x y) :=
  lt_of_lt_of_le (Complex.normSq_pos.mpr h)
    (Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (M x y)) (Finset.mem_univ y))

private theorem gram_self_pos' {X Y : Type*} [Fintype X] (M : Matrix X Y ℂ) (y : Y) {x : X}
    (h : M x y ≠ 0) : 0 < ∑ x, Complex.normSq (M x y) :=
  lt_of_lt_of_le (Complex.normSq_pos.mpr h)
    (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (M x y)) (Finset.mem_univ x))

private theorem gram_smul_ {m n : Type*} [Fintype n] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M) * (k • M)ᴴ = ((‖k‖ ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj']
  push_cast
  rfl

private theorem gram_smul_' {m n : Type*} [Fintype m] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M)ᴴ * (k • M) = ((‖k‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    mul_comm, Complex.mul_conj']
  push_cast
  rfl

end Scaling

section Main

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open Classical in
/-- **Separation (Theorem 22.8)** with the probe conclusions on both sides, for every
parametrisation of the Ising torus by monomials. The phased presentation `D` of `c⁻¹ B` has an
Ising torus `𝒯`, with a parametrisation by monomials. Let `exponent` be any parametrisation of `𝒯`
by monomials and `B(z)` the block deformed along it. The data of Lemma 21.3 and of Lemma 22.4 exist
for it. Let `leftBits`, `rightBits` be any bijections of the twin classes with `[m] × 𝔽₂^e` with the
conclusions of Lemma 21.3 (`IsingProductBits`, `PrimeSampleBits`), with the bit vectors `s(x)`,
`s'(y)`; let `X` be any data of Lemma 22.4 for `B(z)`, with the sample `z₀`; and let `a`, `a'` be any
numberings by `[m]` of the Gram classes of `B(z₀)` and of `B(z₀)*`. Then
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}` with `λ ≠ 0`, roots of unity
`θ`, `θ'`, a Hadamard matrix `H` of order `m` with root-of-unity entries, couplings different
from `0, ±1`, and each pair (index, bit vector) carried by `t > 0` colours on the left and
`t' > 0` on the right; the phases are the Gram phases at `z₀`; and the moments of the phases
satisfy the probe conclusions at every degree on both sides. -/
theorem separation_bits_probes_full (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ), ∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) →
      (∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits) ∧
      (∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        Nonempty (FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)) ∧
      ∀ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits → PrimeSampleBits D exponent leftBits rightBits →
        ∀ (avoid : MvPolynomial (Fin g) ℂ)
          (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid),
        (∃ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y')) ∧
        ∀ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') →
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') →
          ∃ (scale : ℂ) (θ : Fin l → ℂ) (θ' : Fin r → ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
            (κ : Fin e → ℂ) (t t' : ℕ),
            scale ≠ 0 ∧ (∀ x, IsTorsion (θ x)) ∧ (∀ y, IsTorsion (θ' y)) ∧
            (∀ i j, IsTorsion (H i j)) ∧ H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
            (∀ j, κ j ≠ 0 ∧ κ j ≠ 1 ∧ κ j ≠ -1) ∧
            (∀ x y, complexTable F B x y = scale * θ x * θ' y * H (a x) (a' y) *
              cubeCoordinateProduct κ
                (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2
                (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) ∧
            0 < t ∧ 0 < t' ∧
            (∀ i (σ : Cube e), Fintype.card {x // a x = i ∧
              (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = σ} = t) ∧
            (∀ i (σ : Cube e), Fintype.card {y // a' y = i ∧
              (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = σ} = t') ∧
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) ∧
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) ∧
            (∀ n, FrameInputs (shoreProfile a
              (fun x => cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2) θ n)) ∧
            (∀ n, FrameInputs (shoreProfile a'
              (fun y => cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2)
                θ' n)) := by
  have lpos := lifted.1
  have rpos := lifted.2.1
  obtain ⟨q, D, c, hc, hOrig, hBlock, reduced, coreNe, inv, phaseOrder⟩ :=
    SymPlGH.Structure.Cross.exists_twinPhaseData lifted
  have notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
    rw [hOrig]
    exact SymPlGH.Structure.Cross.not_hard_scaled c⁻¹ (inv_ne_zero hc) notHard
  let _ : Nonempty (Fin l) := ⟨⟨0, lpos⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, rpos⟩⟩
  let Lx : Fin l ≃ crossDomains l r 0 := leftDomainEquiv l r
  let Ry : Fin r ≃ crossDomains l r 1 := rightDomainEquiv l r
  have : Nonempty (crossDomains l r 0) := ⟨Lx ⟨0, lpos⟩⟩
  have : Nonempty (crossDomains l r 1) := ⟨Ry ⟨0, rpos⟩⟩
  let k := F.complexEmbedding c
  have hk : k ≠ 0 := (map_ne_zero _).mpr hc
  refine ⟨q, D, c, hc, hBlock, exists_isingTorus_parametrisation D, ?_⟩
  intro g exponent param
  refine ⟨?_, fun avoid avoidLive => ?_, ?_⟩
  · obtain ⟨e, m, lb, rb, -, -, torus, primes⟩ :=
      BitsComplex.bits_of_block_full D lpos rpos reduced coreNe inv notHardD param
    exact ⟨e, m, lb, rb, torus, primes⟩
  · obtain ⟨X⟩ := nonempty_fixedTopProjections_torus D exponent (fun z => (param _).mpr ⟨z, rfl⟩)
      reduced coreNe inv notHardD avoid avoidLive
    have family : (fun z => k • D.dressedLaurentFamily exponent z) =
        deformedBlock (complexTable F B) exponent := by
      funext z
      rw [dressedLaurentFamily_eq_smul D hBlock, smul_smul, mul_inv_cancel₀ hk, one_smul]
    exact ⟨family ▸ X.smul hk⟩
  intro e m leftBits rightBits torus primes avoid X'
  have family : (fun z => k⁻¹ • deformedBlock (complexTable F B) exponent z) =
      D.dressedLaurentFamily exponent := by
    funext z
    rw [dressedLaurentFamily_eq_smul D hBlock]
  let X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid :=
    family ▸ X'.smul (inv_ne_zero hk)
  have sample : X.z₀ = X'.z₀ := (FixedTopProjections.transport_z₀ family _).trans rfl
  let M := deformedBlock (complexTable F B) exponent X'.z₀
  let A := D.dressedLaurentFamily exponent X.z₀
  have scaled : A = k⁻¹ • M := by
    change D.dressedLaurentFamily exponent X.z₀ = _
    rw [sample]
    exact dressedLaurentFamily_eq_smul D hBlock exponent X'.z₀
  have kpos : (0 : ℝ) < ‖k⁻¹‖ ^ 2 := pow_pos (norm_pos_iff.mpr (inv_ne_zero hk)) 2
  have sLive : ((‖k⁻¹‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr kpos.ne'
  -- the Gram supports of `M` from those of `A`
  have supportL : ∀ x x', (A * Aᴴ) x x' ≠ 0 ↔ (M * Mᴴ) x x' ≠ 0 := by
    intro x x'
    rw [scaled, gram_smul_, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
    exact and_iff_right sLive
  have supportR : ∀ y y', (Aᴴ * A) y y' ≠ 0 ↔ (Mᴴ * Mᴴᴴ) y y' ≠ 0 := by
    intro y y'
    rw [scaled, gram_smul_', Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff,
      Matrix.conjTranspose_conjTranspose]
    exact and_iff_right sLive
  by_cases small : l ≤ 1 ∧ r ≤ 1
  · obtain rfl : l = 1 := by omega
    obtain rfl : r = 1 := by omega
    have qle : Fintype.card (Fin q) ≤ 1 := by
      have := Fintype.card_le_of_surjective _ (D.quotientClass_surjective reduced 0)
      rwa [card_leftDomain] at this
    have qpos : 0 < Fintype.card (Fin q) :=
      Fintype.card_pos_iff.mpr ⟨D.quotientClass (Lx 0).val⟩
    have size := Fintype.card_congr leftBits
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at size
    rw [Fintype.card_fin] at qle qpos
    have hm : m = 1 := by
      have : m * 2 ^ e = 1 := by omega
      exact Nat.eq_one_of_mul_eq_one_right this
    have he : e = 0 := by
      have h2 : 2 ^ e = 1 := by subst hm; omega
      exact (Nat.pow_eq_one.mp h2).resolve_left (by norm_num)
    subst hm he
    refine ⟨⟨fun _ => 0, fun _ => 0, fun x x' => ?_, fun y y' => ?_⟩, fun a a' ha ha' => ?_⟩
    · rw [Subsingleton.elim x' x]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · rw [Subsingleton.elim y' y]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    have entryNe (x : Fin 1) (y : Fin 1) : M x y ≠ 0 := by
      simp only [M, deformedBlock, Matrix.of_apply]
      refine mul_ne_zero (lifted.2.2.1 x y) (Finset.prod_ne_zero_iff.mpr fun t _ => ?_)
      exact zpow_ne_zero _ (X'.live X'.z₀ X'.mem t)
    have one_torsion : IsTorsion (1 : ℂ) := ⟨1, one_pos, one_pow 1⟩
    have card1 : ∀ (P : Fin 1 → Prop) [DecidablePred P], P 0 → Fintype.card {x // P x} = 1 := by
      intro P _ h
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, h⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨complexTable F B 0 0, fun _ => 1, fun _ => 1, Matrix.of fun _ _ => 1, fun j => Fin.elim0 j, 1, 1,
      lifted.2.2.1 0 0, fun _ => one_torsion, fun _ => one_torsion, fun _ _ => one_torsion, ?_,
      fun j => Fin.elim0 j, fun x y => ?_, one_pos, one_pos,
      fun i σ => card1 _ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun i σ => card1 _ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun x x' => ?_, fun y y' => ?_, fun n => ?_, fun n => ?_⟩
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply, Matrix.of_apply]
    · rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      simp [cubeCoordinateProduct]
    · rw [Subsingleton.elim x' x, if_pos rfl, one_mul, map_one, gram_self_real M x]
      exact unitPhase_real_pos (gram_self_pos M x (entryNe x 0))
    · rw [Subsingleton.elim y' y, if_pos rfl, one_mul, map_one, transpose_conj_mul_apply,
        gram_self_real' M y]
      exact unitPhase_real_pos (gram_self_pos' M y (entryNe 0 y))
    · exact frameInputs_of_law _ (fun _ => false) fun _ s => by
        rw [Subsingleton.elim s 0, chi_zero, mul_one]
    · exact frameInputs_of_law _ (fun _ => false) fun _ s => by
        rw [Subsingleton.elim s 0, chi_zero, mul_one]
  obtain ⟨shore, large⟩ : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains l r shore) := by
    rcases not_and_or.mp small with hl | hr
    · exact ⟨0, by rw [card_leftDomain]; omega⟩
    · exact ⟨1, by rw [card_rightDomain]; omega⟩
  have complete := complete_of_torusParametrisation D large param
  have rational := rationalBits_of_primeSamples complete primes
  obtain ⟨g', m₀, n₀, d, left, right, base, parameter, gridComplete⟩ :=
    D.exists_actualCrossLaurentExponents lpos rpos reduced coreNe notHardD
  obtain ⟨G₀, w, hseed, hw⟩ := exists_sampleGridFrame_of_parametrisation D left right base parameter
    gridComplete exponent (fun z => (complete _).mpr ⟨z, rfl⟩)
    (fun N h => by obtain ⟨z, hz⟩ := (complete N).mp h; exact ⟨z, hz.symm⟩)
    reduced coreNe inv notHardD X
  let G := bitsFrame torus G₀ reduced coreNe rational
  have countG : G.count = m := rfl
  have dimG : G.dimension = e := rfl
  have atSeed : A = D.numberedDressedMatrix G.seed := by
    change D.dressedLaurentFamily exponent X.z₀ = D.numberedDressedMatrix G₀.seed
    rw [hseed, ← D.dressedLaurentFamily_exact, hw]
  obtain ⟨scale, θ, θ', H, κ, t, t', hs, hθ, hθ', hH, hHad, hκ, hentry, ht, ht', cardL, cardR,
    gramL, gramR, phL, phR, frL, frR⟩ :=
    factorisation_of_frame D hc hBlock reduced coreNe phaseOrder notHardD G A atSeed
  change Matrix (Fin m) (Fin m) ℂ at H
  change Fin e → ℂ at κ
  let L : Fin l → Fin m := fun x => (G.leftCoordinate (Lx x)).1
  let L' : Fin r → Fin m := fun y => (G.rightCoordinate (Ry y)).1
  have supL : ∀ x x', SameGramClass M x x' ↔ L x = L x' :=
    sameGramClass_iff_of_support M L (fun u v => ((gramL u v).trans (supportL u v)).symm)
  have supR : ∀ y y', SameGramClass Mᴴ y y' ↔ L' y = L' y' :=
    sameGramClass_iff_of_support Mᴴ L' (fun u v => ((gramR u v).trans (supportR u v)).symm)
  refine ⟨⟨L, L', fun x x' => (supL x x').symm, fun y y' => (supR y y').symm⟩,
    fun a a' ha ha' => ?_⟩
  have sameL : ∀ x x', a x = a x' ↔ L x = L x' := fun x x' => (ha x x').trans (supL x x')
  have sameR : ∀ y y', a' y = a' y' ↔ L' y = L' y' := fun y y' => (ha' y y').trans (supR y y')
  have ontoL : Function.Surjective L := by
    intro i
    have := cardL i 0
    have pos : 0 < Nat.card {x // L x = i ∧
        cubeWord (G.leftCoordinate (leftDomainEquiv l r x)).2 = 0} := this ▸ ht
    obtain ⟨⟨x, hx, -⟩⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨x, hx⟩
  have ontoR : Function.Surjective L' := by
    intro i
    have := cardR i 0
    have pos : 0 < Nat.card {y // L' y = i ∧
        cubeWord (G.rightCoordinate (rightDomainEquiv l r y)).2 = 0} := this ▸ ht'
    obtain ⟨⟨y, hy, -⟩⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨y, hy⟩
  obtain ⟨π, hπ⟩ := exists_index_renumbering L a ontoL sameL
  obtain ⟨π', hπ'⟩ := exists_index_renumbering L' a' ontoR sameR
  have backL : ∀ x, π.symm (a x) = L x := fun x => by rw [hπ x, Equiv.symm_apply_apply]
  have backR : ∀ y, π'.symm (a' y) = L' y := fun y => by rw [hπ' y, Equiv.symm_apply_apply]
  refine ⟨scale, θ, θ', H.submatrix π.symm π'.symm, κ, t, t', hs, hθ, hθ',
    fun i j => hH _ _, ?_, hκ, fun x y => ?_, ht, ht', fun i σ => ?_, fun i σ => ?_,
    fun x x' => ?_, fun y y' => ?_, fun n => ?_, fun n => ?_⟩
  · have h1 : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := hHad
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h1]
    ext i j
    simp [Matrix.one_apply]
  · have h1 : complexTable F B x y = scale * θ x * θ' y * H (L x) (L' y) *
        gridFactor κ (cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2)
          (cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) := hentry x y
    rw [h1, Matrix.submatrix_apply, backL, backR, gridFactor_cubeWord_eq]
  · have h1 : Nat.card {x // L x = π.symm i ∧
        cubeWord (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = cubeWord σ} = t :=
      cardL (π.symm i) (cubeWord σ)
    rw [Fintype.card_eq_nat_card, ← h1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr
      (by rw [hπ x, Equiv.eq_symm_apply]) (cubeWord_inj _ _).symm)
  · have h1 : Nat.card {y // L' y = π'.symm i ∧
        cubeWord (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = cubeWord σ} = t' :=
      cardR (π'.symm i) (cubeWord σ)
    rw [Fintype.card_eq_nat_card, ← h1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => and_congr
      (by rw [hπ' y, Equiv.eq_symm_apply]) (cubeWord_inj _ _).symm)
  · have h := phL x x'
    rw [scaled, gram_smul_, Matrix.smul_apply, smul_eq_mul, unitPhase_mul_pos kpos] at h
    rw [h]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((sameL x x').mpr h1) h2
    · exact absurd ((sameL x x').mp h2) h1
    · rfl
  · have h := phR y y'
    rw [scaled, gram_smul_', Matrix.smul_apply, smul_eq_mul, unitPhase_mul_pos kpos] at h
    rw [transpose_conj_mul_apply, h]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((sameR y y').mpr h1) h2
    · exact absurd ((sameR y y').mp h2) h1
    · rfl
  · rw [shoreProfile_relabel L a _ θ π hπ n]
    exact frameInputs_comp (frL n) π.symm
  · rw [shoreProfile_relabel L' a' _ θ' π' hπ' n]
    exact frameInputs_comp (frR n) π'.symm

open Classical in
/-- **Separation (Theorem 22.8)**, as printed. Let `B` be a lifted block (no zero entry, twins
differing by roots of unity, twin classes of one size on each side, invertible quotient by
twins, entry phases roots of unity up to one scalar) whose bipartite problem is not `#P`-hard.
Its phased presentation `D` of `c⁻¹ B` has an Ising torus `𝒯`, with a parametrisation by
monomials. Let `z ↦ 𝒯(z)` be any parametrisation of `𝒯` by monomials (`exponent`) and `B(z)` the
block deformed along it; data of Lemma 21.3 and of Lemma 22.4 exist for it. Take the bit vectors
`s(x)`, `s'(y)` and the number `m` of Lemma 21.3: any bijections `leftBits`, `rightBits` of the twin
classes with `[m] × 𝔽₂^e` with the conclusions of that lemma (`IsingProductBits`,
`PrimeSampleBits`); and any sample `z₀` of Lemma 22.4 (`X`). Then the Gram classes at `z₀` can be
numbered by `[m]` on each side, and for any such numbers `a(x)`, `a'(y)`,
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}`, where `λ` is a nonzero
number, `θ`, `θ'` are roots of unity, `H` is a Hadamard matrix of order `m` with root-of-unity
entries, each `κ_j` is different from `0, ±1`, and each pair (index, bit vector) is carried by
`t > 0` colours on the left and `t' > 0` on the right. The phases are the Gram phases at `z₀`:
on their supports `B(z₀) B(z₀)*` has the phase `[a(x) = a(x')] θ_x conj θ_x'` and
`B(z₀)ᵀ conj B(z₀)` has the phase `[a'(y) = a'(y')] θ'_y conj θ'_y'`. -/
theorem separation_bits_full (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∃ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ), ∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ (g : ℕ) (exponent : Fin l → Fin r → Fin g → ℤ),
      (∀ N : Dom 0 × Dom 1 → Qbarˣ,
        N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) →
      (∃ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits ∧ PrimeSampleBits D exponent leftBits rightBits) ∧
      (∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        Nonempty (FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)) ∧
      ∀ (e m : ℕ) (leftBits rightBits : Fin q ≃ Fin m × Cube e),
        IsingProductBits D leftBits rightBits → PrimeSampleBits D exponent leftBits rightBits →
        ∀ (avoid : MvPolynomial (Fin g) ℂ)
          (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid),
        (∃ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y')) ∧
        ∀ (a : Fin l → Fin m) (a' : Fin r → Fin m),
          (∀ x x', a x = a x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') →
          (∀ y y', a' y = a' y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') →
          ∃ (scale : ℂ) (θ : Fin l → ℂ) (θ' : Fin r → ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
            (κ : Fin e → ℂ) (t t' : ℕ),
            scale ≠ 0 ∧ (∀ x, IsTorsion (θ x)) ∧ (∀ y, IsTorsion (θ' y)) ∧
            (∀ i j, IsTorsion (H i j)) ∧ H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
            (∀ j, κ j ≠ 0 ∧ κ j ≠ 1 ∧ κ j ≠ -1) ∧
            (∀ x y, complexTable F B x y = scale * θ x * θ' y * H (a x) (a' y) *
              cubeCoordinateProduct κ
                (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2
                (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2) ∧
            0 < t ∧ 0 < t' ∧
            (∀ i (σ : Cube e), Fintype.card {x // a x = i ∧
              (leftBits (D.quotientClass (leftDomainEquiv l r x).val)).2 = σ} = t) ∧
            (∀ i (σ : Cube e), Fintype.card {y // a' y = i ∧
              (rightBits (D.quotientClass (rightDomainEquiv l r y).val)).2 = σ} = t') ∧
            (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
                (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
              if a x = a x' then θ x * starRingEnd ℂ (θ x') else 0) ∧
            (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
                (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
              if a' y = a' y' then θ' y * starRingEnd ℂ (θ' y') else 0) := by
  obtain ⟨q, D, c, hc, hBlock, param₀, rest⟩ := separation_bits_probes_full lifted notHard
  refine ⟨q, D, c, hc, hBlock, param₀, fun g exponent param => ?_⟩
  obtain ⟨bits, samples, rest⟩ := rest g exponent param
  refine ⟨bits, samples, ?_⟩
  intro e m leftBits rightBits torus primes avoid X
  refine ⟨(rest e m leftBits rightBits torus primes avoid X).1, fun a a' ha ha' => ?_⟩
  obtain ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, frL,
    frR⟩ := (rest e m leftBits rightBits torus primes avoid X).2 a a' ha ha'
  exact ⟨scale, θ, θ', H, κ, t, t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **Theorem 22.8 (separation).** The printed statement: `separation_bits_full`. -/
alias separation_bits := separation_bits_full

end Main

end SeparationBits

end SymPlGH.Paper
