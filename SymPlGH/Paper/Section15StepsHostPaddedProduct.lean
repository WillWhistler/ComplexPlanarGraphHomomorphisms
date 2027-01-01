module

public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete

/-!
# Section 15.11, Lemma 15.43 (8b)(ii): the product of two padded strings over the host

At a place `c`, with the legs `M`, `H`, the host `E = (V Vᵛ)^c` and the padded strings `T⁺ = (V T Vᵛ)^c`, the
junction `ev_{T,T'} = ε_{V T, T' Vᵛ} : T⁺ ⊗ T'⁺ → (T T')⁺` (`junctionConcat`) applies the cap of the leg to the two
letters in the middle. The host acts on `T⁺` from the right (`hostRight`) and on `T'⁺` from the left (`hostLeft`);
the differences `ρ(t ⊗ X) ⊗ t' - t ⊗ λ(X ⊗ t')` are the image of `hostDiff T T'`. The part of `T⁺ ⊗ T'⁺` that is
balanced over the host, `T⁺ ⊗_E T'⁺`, is the part of the cut space `T⁺ ⊗ T'⁺` orthogonal to these differences.

* `hostDiff`: the differences, as a map from `(T⁺ ⊗ E) ⊗ T'⁺`;
* `Corner.padProduct`: **Lemma 15.43(ii)**: `ev ev^* = λ₀` with `λ₀ > 0`, and `λ₀^{-1/2} ev_{T,T'}` is a unitary
  from `T⁺ ⊗_E T'⁺` onto `(T T')⁺`: `ev_{T,T'} ev_{T,T'}^* = λ₀` on `(T T')⁺`, `ev_{T,T'}` kills the differences, and
  `λ₀^{-1} ev_{T,T'}^* ev_{T,T'}` is the projection onto the balanced part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

section General

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

/-- **The differences of the two actions of the host** on `T⁺ ⊗ T'⁺`: `(t ⊗ X) ⊗ t' ↦ ρ(t ⊗ X) ⊗ t' - t ⊗ λ(X ⊗ t')`,
all factors cut to the place. -/
def hostDiff (T T' : List Bool) :
    Matrix ((Gs × strType q (padded T)) × (Gs × strType q (padded T')))
      (((Gs × strType q (padded T)) × (Gs × strType q (padded []))) × (Gs × strType q (padded T'))) ℂ :=
  hostRight M sort pc T ⊗ₖ returning Ks sort pc (padded T') -
    (returning Ks sort pc (padded T) ⊗ₖ hostLeft M sort pc T').submatrix id (Equiv.prodAssoc _ _ _)


/-! ### The linear algebra of a partial isometry with a balanced initial space -/

section Abstract

variable {Z X Y : Type} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The initial space of a multiple of a partial isometry.** Let `j j^* = λ p_Z` with `λ > 0`, `p_Z j = j`, let
`j` be supported on the projection `R`, kill the image of `Δ`, and let `λ R - Θ j = Δ Γ`. Then `j^* j v = λ v`
exactly when `R v = v` and `Δ^* v = 0`. -/
theorem initialSpace_iff {j : Matrix Z X ℂ} {pZ : Matrix Z Z ℂ} {R : Matrix X X ℂ} {Δ : Matrix X Y ℂ}
    {Θ : Matrix X Z ℂ} {Γ : Matrix Y X ℂ} {lam : ℝ} (hlam : 0 < lam)
    (h1 : j * jᴴ = (lam : ℂ) • pZ) (hpj : pZ * j = j) (hjR : j * R = j) (hRh : Rᴴ = R)
    (hjΔ : j * Δ = 0) (hker : (lam : ℂ) • R - Θ * j = Δ * Γ) (v : X → ℂ) :
    (jᴴ * j) *ᵥ v = (lam : ℂ) • v ↔ (R *ᵥ v = v ∧ Δᴴ *ᵥ v = 0) := by
  have hl0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
  have hRj : R * jᴴ = jᴴ := by
    have e := congrArg Matrix.conjTranspose hjR
    rwa [Matrix.conjTranspose_mul, hRh] at e
  have hΔj : Δᴴ * jᴴ = 0 := by
    have e := congrArg Matrix.conjTranspose hjΔ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at e
  constructor
  · intro h
    have hv : v = (lam : ℂ)⁻¹ • ((jᴴ * j) *ᵥ v) := by
      rw [h, smul_smul, inv_mul_cancel₀ hl0, one_smul]
    refine ⟨?_, ?_⟩
    · rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRj]
    · rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΔj, Matrix.zero_mul,
        Matrix.zero_mulVec, smul_zero]
  · rintro ⟨hRv, hΔv⟩
    set w := (lam : ℂ) • v - (jᴴ * j) *ᵥ v with hw
    have hRw : R *ᵥ w = w := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hRv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRj]
    have hjw : j *ᵥ w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1,
        Matrix.smul_mul, Matrix.smul_mulVec, hpj, sub_self]
    have hΔw : Δᴴ *ᵥ w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hΔv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΔj,
        Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, sub_self]
    have hlw : (lam : ℂ) • w = Δ *ᵥ (Γ *ᵥ w) := by
      have e := congrArg (fun A => A *ᵥ w) hker
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hRw, ← Matrix.mulVec_mulVec, hjw,
        Matrix.mulVec_zero, sub_zero] at e
      exact e
    have hvm : star w ᵥ* Δ = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose Δ, ← Matrix.star_mulVec, hΔw, star_zero]
    have hww : star w ⬝ᵥ w = 0 := by
      have e : star w ⬝ᵥ ((lam : ℂ) • w) = star w ⬝ᵥ (Δ *ᵥ (Γ *ᵥ w)) := by rw [hlw]
      rw [Matrix.dotProduct_mulVec, hvm, zero_dotProduct, dotProduct_smul, smul_eq_mul] at e
      exact (mul_eq_zero.1 e).resolve_left hl0
    have hw0 : w = 0 := dotProduct_star_self_eq_zero.1 hww
    rw [hw, sub_eq_zero] at hw0
    exact hw0.symm

end Abstract

/-! ### The junction on the paddings -/

section JunctionGram

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ev" => legCap (shoreKindCharts M) sort pc

theorem padConc_kron_coiso (T T' : List Bool) :
    (padConc Ks sort T ⊗ₖ padConc Ks sort T') * (padConc Ks sort T ⊗ₖ padConc Ks sort T')ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, padConc_coisometry_gen Ks sort T,
    padConc_coisometry_gen Ks sort T', Matrix.one_kronecker_one]

theorem junctionConcat_padConc (hP : Pm * Pm = Pm) (hQ : Qh * Qh = Qh) (T T' : List Bool) :
    junctionConcat M sort pc T T' * (padConc Ks sort T ⊗ₖ padConc Ks sort T') =
      padConc Ks sort (T ++ T') * junctionKev M sort pc T T' :=
  junction_padConc M sort pc hP hQ T T' (padded_junction_eq T T') (padded_append_junction T T')

/-- `ev_{T,T'} = C_{T T'} K C_T^* ⊗ C_{T'}^*`. -/
theorem junctionConcat_eq_kev (hP : Pm * Pm = Pm) (hQ : Qh * Qh = Qh) (T T' : List Bool) :
    junctionConcat M sort pc T T' =
      padConc Ks sort (T ++ T') * junctionKev M sort pc T T' * (padConc Ks sort T ⊗ₖ padConc Ks sort T')ᴴ := by
  calc junctionConcat M sort pc T T'
      = junctionConcat M sort pc T T' * ((padConc Ks sort T ⊗ₖ padConc Ks sort T') *
          (padConc Ks sort T ⊗ₖ padConc Ks sort T')ᴴ) := by rw [padConc_kron_coiso, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, junctionConcat_padConc M sort pc hP hQ]

theorem leftActMap_coiso (Y : Type) [Fintype Y] [DecidableEq Y] :
    leftActMap (F := shoreFamily M) sort Y * (leftActMap (F := shoreFamily M) sort Y)ᴴ = 1 := by
  have hm := listMul_coisometry (shoreFamily M) sort
  ext ⟨z, y⟩ ⟨z', y'⟩
  have e := congrFun (congrFun hm z) z'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] at e ⊢
  simp only [leftActMap, Matrix.of_apply, adjLeft, Matrix.kroneckerMap_apply, listLeft_single_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Prod.mk.injEq]
  by_cases hy : y = y'
  · subst hy
    simp only [and_true]
    rw [← e]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp only [hy, and_false, ite_false]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : y = t
    · subst h1; simp [Ne.symm hy]
    · simp [h1]

theorem evLeft_eq_leftActMap (T' : List Bool) :
    evLeft M sort pc T' = leftActMap (F := shoreFamily M) sort (strType q T') *
      (ev ⊗ₖ (1 : Matrix (Gs × strType q T') (Gs × strType q T') ℂ)) := by
  ext v ⟨r, w⟩
  simp only [evLeft, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, leftActMap, adjLeft, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> ring

theorem evLeft_gram {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (T' : List Bool) :
    evLeft M sort pc T' * (evLeft M sort pc T')ᴴ = lam • 1 := by
  rw [evLeft_eq_leftActMap, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ev ⊗ₖ (1 : Matrix (Gs × strType q T') (Gs × strType q T') ℂ)),
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hgram, Matrix.mul_one,
    Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    leftActMap_coiso]

theorem junctionKev_gram {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (hPh : Pmᴴ = Pm) (hP : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hQ : Qh * Qh = Qh) (T T' : List Bool) :
    junctionKev M sort pc T T' * (junctionKev M sort pc T T')ᴴ =
      lam • ((Pm ⊗ₖ (1 : Matrix (Gs × strType q (T ++ T')) (Gs × strType q (T ++ T')) ℂ)) ⊗ₖ Qh) := by
  unfold junctionKev
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hPh, hP, hQh, hQ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ evLeft M sort pc T'),
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    evLeft_gram M sort pc hgram, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, strConcatTo_coisometry, Matrix.kronecker_smul, Matrix.smul_kronecker]

/-- **`ev_{T,T'} ev_{T,T'}^* = λ₀` on `(T T')⁺`.** -/
theorem junctionConcat_gram {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (hPh : Pmᴴ = Pm) (hP : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hQ : Qh * Qh = Qh) (T T' : List Bool) :
    junctionConcat M sort pc T T' * (junctionConcat M sort pc T T')ᴴ =
      lam • returning Ks sort pc (padded (T ++ T')) := by
  have hj := junctionConcat_eq_kev M sort pc hP hQ T T'
  have hjC := junctionConcat_padConc M sort pc hP hQ T T'
  have hjh : (junctionConcat M sort pc T T')ᴴ = (padConc Ks sort T ⊗ₖ padConc Ks sort T') *
      ((junctionKev M sort pc T T')ᴴ * (padConc Ks sort (T ++ T'))ᴴ) := by
    conv_lhs => rw [hj]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc junctionConcat M sort pc T T' * (junctionConcat M sort pc T T')ᴴ
      = junctionConcat M sort pc T T' * (padConc Ks sort T ⊗ₖ padConc Ks sort T') *
          ((junctionKev M sort pc T T')ᴴ * (padConc Ks sort (T ++ T'))ᴴ) := by
        rw [hjh, Matrix.mul_assoc]
    _ = padConc Ks sort (T ++ T') * (junctionKev M sort pc T T' * (junctionKev M sort pc T T')ᴴ) *
          (padConc Ks sort (T ++ T'))ᴴ := by rw [hjC]; simp only [Matrix.mul_assoc]
    _ = lam • (returning Ks sort pc (padded (T ++ T')) * (padConc Ks sort (T ++ T') *
          (padConc Ks sort (T ++ T'))ᴴ)) := by
        rw [junctionKev_gram M sort pc hgram hPh hP hQh hQ, Matrix.mul_smul, Matrix.smul_mul,
          ← returning_padConc]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [padConc_coisometry_gen, Matrix.mul_one]

end JunctionGram

/-! ### The junction kills the differences of the two actions of the host -/

section Ext

variable {R A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype A₃] [DecidableEq A₃] [Fintype A₄] [DecidableEq A₄] [Fintype A₅] [DecidableEq A₅]
  [Fintype A₆] [DecidableEq A₆] [Fintype A₇] [DecidableEq A₇] [Fintype A₈] [DecidableEq A₈]

/-- Two maps on `(((A₁ A₂) A₃) (A₄ A₅)) ((A₆ A₇) A₈)` that agree on the product vectors agree. -/
theorem matrix_ext_prod8 {X Y : Matrix R ((((A₁ × A₂) × A₃) × (A₄ × A₅)) × ((A₆ × A₇) × A₈)) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ) (x₄ : A₄ → ℂ) (x₅ : A₅ → ℂ) (x₆ : A₆ → ℂ) (x₇ : A₇ → ℂ)
      (x₈ : A₈ → ℂ),
      X *ᵥ (fun p => (((x₁ p.1.1.1.1 * x₂ p.1.1.1.2) * x₃ p.1.1.2) * (x₄ p.1.2.1 * x₅ p.1.2.2)) *
          ((x₆ p.2.1.1 * x₇ p.2.1.2) * x₈ p.2.2)) =
        Y *ᵥ (fun p => (((x₁ p.1.1.1.1 * x₂ p.1.1.1.2) * x₃ p.1.1.2) * (x₄ p.1.2.1 * x₅ p.1.2.2)) *
          ((x₆ p.2.1.1 * x₇ p.2.1.2) * x₈ p.2.2))) :
    X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1.1.1 1) (Pi.single j.1.1.1.2 1) (Pi.single j.1.1.2 1) (Pi.single j.1.2.1 1)
    (Pi.single j.1.2.2 1) (Pi.single j.2.1.1 1) (Pi.single j.2.1.2 1) (Pi.single j.2.2 1)) r
  have hs : (fun p : (((A₁ × A₂) × A₃) × (A₄ × A₅)) × ((A₆ × A₇) × A₈) =>
      ((((Pi.single j.1.1.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1.1.1 * (Pi.single j.1.1.1.2 (1 : ℂ) : A₂ → ℂ) p.1.1.1.2) *
        (Pi.single j.1.1.2 (1 : ℂ) : A₃ → ℂ) p.1.1.2) *
        ((Pi.single j.1.2.1 (1 : ℂ) : A₄ → ℂ) p.1.2.1 * (Pi.single j.1.2.2 (1 : ℂ) : A₅ → ℂ) p.1.2.2)) *
      (((Pi.single j.2.1.1 (1 : ℂ) : A₆ → ℂ) p.2.1.1 * (Pi.single j.2.1.2 (1 : ℂ) : A₇ → ℂ) p.2.1.2) *
        (Pi.single j.2.2 (1 : ℂ) : A₈ → ℂ) p.2.2)) = Pi.single j 1 := by
    funext p
    simp only [single_mul_single_prod, Prod.mk.eta]
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

end Ext

section KronVec

variable {A B C₁ C₂ D₁ : Type} [Fintype C₁] [Fintype C₂] [Fintype D₁] [Fintype A] [Fintype B]
  {D₂ : Type} [Fintype D₂]

theorem kron_mulVec_prodVec_l (P : Matrix A (C₁ × C₂) ℂ) (Q : Matrix B D₁ ℂ) (x : C₁ → ℂ) (y : C₂ → ℂ) (z : D₁ → ℂ) :
    (P ⊗ₖ Q) *ᵥ (fun p => (x p.1.1 * y p.1.2) * z p.2) =
      fun p => (P *ᵥ fun r => x r.1 * y r.2) p.1 * (Q *ᵥ z) p.2 :=
  kron_mulVec_prodVec P Q (fun r => x r.1 * y r.2) z

theorem kron_mulVec_prodVec_r (P : Matrix A C₁ ℂ) (Q : Matrix B (D₁ × D₂) ℂ) (x : C₁ → ℂ) (y : D₁ → ℂ) (z : D₂ → ℂ) :
    (P ⊗ₖ Q) *ᵥ (fun p => x p.1 * (y p.2.1 * z p.2.2)) =
      fun p => (P *ᵥ x) p.1 * (Q *ᵥ fun r => y r.1 * z r.2) p.2 :=
  kron_mulVec_prodVec P Q x (fun r => y r.1 * z r.2)

end KronVec

section Differences

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ev" => legCap (shoreKindCharts M) sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

/-- **The junction on padded product vectors**:
`ev_{T,T'} (C_T(a ⊗ u ⊗ b) ⊗ C_{T'}(c ⊗ u' ⊗ d)) = C_{T T'}(P a ⊗ ε(u ⊗ l(ev(b ⊗ c)) u') ⊗ Q d)`. -/
theorem junctionConcat_mulVec (hP : Pm * Pm = Pm) (hQ : Qh * Qh = Qh) (T T' : List Bool)
    (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) (c : Gm → ℂ) (u' : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    junctionConcat M sort pc T T' *ᵥ (fun p => (padConc Ks sort T *ᵥ fun r => (a r.1.1 * u r.1.2) * b r.2) p.1 *
        (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) =
      padConc Ks sort (T ++ T') *ᵥ fun p => ((Pm *ᵥ a) p.1.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 *
          (adjLeft (Y := strType q T') (shoreFamily M) sort (ev *ᵥ fun r => b r.1 * c r.2) *ᵥ u') r.2) p.1.2) *
          (Qh *ᵥ d) p.2 := by
  rw [← kron_mulVec_prodVec, Matrix.mulVec_mulVec, junctionConcat_padConc M sort pc hP hQ, ← Matrix.mulVec_mulVec]
  exact congrArg _ (junctionKev_mulVec M sort pc T T' a u b c u' d)

theorem legCap_cutH_mulVec (hpc : IsPlace M sort pc) (y : Gh → ℂ) (x : Gm → ℂ) :
    ev *ᵥ (fun r => (Qh *ᵥ y) r.1 * x r.2) = ev *ᵥ fun r => y r.1 * x r.2 := by
  obtain ⟨-, -, -, hQ, -, hP⟩ := isPlace_letterFacts M sort pc hpc
  have hc := legCap_cut M sort pc hQ hP
  have e : ev * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = ev := by
    conv_lhs => rw [← hc]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ, Matrix.mul_one, hc]
  have hv : (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => y r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, e]

theorem legCap_cutM_mulVec (hpc : IsPlace M sort pc) (y : Gh → ℂ) (x : Gm → ℂ) :
    ev *ᵥ (fun r => y r.1 * (Pm *ᵥ x) r.2) = ev *ᵥ fun r => y r.1 * x r.2 := by
  obtain ⟨-, -, -, hQ, -, hP⟩ := isPlace_letterFacts M sort pc hpc
  have hc := legCap_cut M sort pc hQ hP
  have e : ev * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = ev := by
    conv_lhs => rw [← hc]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, Matrix.mul_one, hc]
  have hv : (fun r : Gh × Gm => y r.1 * (Pm *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun r => y r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, e]

theorem legCap_left_mulVec (η : Gs → ℂ) (y : Gh → ℂ) (x : Gm → ℂ) :
    ev *ᵥ (fun r => (lH η *ᵥ y) r.1 * x r.2) = (shoreFamily M).frameProd sort η (ev *ᵥ fun r => y r.1 * x r.2) := by
  have hv : (fun r : Gh × Gm => (lH η *ᵥ y) r.1 * x r.2) = (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => y r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, legCap_left M sort pc η, ← Matrix.mulVec_mulVec, listLeft_mulVec]

theorem listRight_mulVec' (η μ : Gs → ℂ) :
    listRight (shoreFamily M) sort η *ᵥ μ = (shoreFamily M).frameProd sort μ η := by
  funext z
  simp only [Matrix.mulVec, dotProduct, listRight, SymPlGH.Evaluation.Odd.Structure.rightMulM, Matrix.of_apply,
    CodeFamily.frameProd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem legCap_right_mulVec (η : Gs → ℂ) (y : Gh → ℂ) (x : Gm → ℂ) :
    ev *ᵥ (fun r => y r.1 * (rM η *ᵥ x) r.2) = (shoreFamily M).frameProd sort (ev *ᵥ fun r => y r.1 * x r.2) η := by
  have hv : (fun r : Gh × Gm => y r.1 * (rM η *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) *ᵥ fun r => y r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, legCap_right M sort pc η, ← Matrix.mulVec_mulVec, listRight_mulVec']

theorem idem_mulVec {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (h : A * A = A) (x : X → ℂ) :
    A *ᵥ (A *ᵥ x) = A *ᵥ x := by rw [Matrix.mulVec_mulVec, h]

/-- **The junction kills the differences of the two actions of the host.** -/
theorem junctionConcat_hostDiff (hpc : IsPlace M sort pc) (T T' : List Bool) :
    junctionConcat M sort pc T T' * hostDiff M sort pc T T' = 0 := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  set Z := (padConc Ks sort T ⊗ₖ εE) ⊗ₖ padConc Ks sort T' with hZ
  have hZZ : Z * Zᴴ = 1 := by
    rw [hZ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, padConc_coisometry_gen Ks sort T, padConc_coisometry_gen Ks sort T',
      strConcatTo_coisometry, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  suffices hz : junctionConcat M sort pc T T' * hostDiff M sort pc T T' * Z = 0 by
    calc junctionConcat M sort pc T T' * hostDiff M sort pc T T'
        = junctionConcat M sort pc T T' * hostDiff M sort pc T T' * (Z * Zᴴ) := by rw [hZZ, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hz, Matrix.zero_mul]
  refine matrix_ext_prod8 fun x₁ u y₁ x₂ y₂ c u' d => ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hZv : Z *ᵥ (fun p => (((x₁ p.1.1.1.1 * u p.1.1.1.2) * y₁ p.1.1.2) * (x₂ p.1.2.1 * y₂ p.1.2.2)) *
      ((c p.2.1.1 * u' p.2.1.2) * d p.2.2)) =
      fun p => ((padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.1.2) * (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2 := by
    rw [hZ]
    refine (kron_mulVec_prodVec _ _ (fun q : ((Gm × (Gs × strType q T)) × Gh) × (Gm × Gh) =>
      ((x₁ q.1.1.1 * u q.1.1.2) * y₁ q.1.2) * (x₂ q.2.1 * y₂ q.2.2))
      (fun r : (Gm × (Gs × strType q T')) × Gh => (c r.1.1 * u' r.1.2) * d r.2)).trans ?_
    have k := kron_mulVec_prodVec (padConc Ks sort T) εE (fun r : (Gm × (Gs × strType q T)) × Gh =>
      (x₁ r.1.1 * u r.1.2) * y₁ r.2) (fun r : Gm × Gh => x₂ r.1 * y₂ r.2)
    rw [k]
  rw [hZv]
  unfold hostDiff
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, kron_mulVec_prodVec_l, hostRight_padConc_mulVec,
    Matrix.submatrix_mulVec_equiv, Function.comp_id]
  have hre : ((fun p => ((padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.1.2) * (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) ∘
      (Equiv.prodAssoc _ _ _).symm) =
      fun p => (padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1 *
        (fun s => (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) s.1 *
          (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) s.2) p.2 := by
    funext p
    simp only [Function.comp, Equiv.prodAssoc_symm_apply]
    ring
  rw [hre, kron_mulVec_prodVec_r, hostLeft_padConc_mulVec, returning_padConc_mulVec, returning_padConc_mulVec,
    returning_padConc_mulVec, returning_padConc_mulVec, junctionConcat_mulVec M sort pc hP hQ,
    junctionConcat_mulVec M sort pc hP hQ, sub_eq_zero]
  simp only [idem_mulVec hP, idem_mulVec hQ]
  have k1 : ev *ᵥ (fun r => (Qh *ᵥ (lH (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) *ᵥ (Qh *ᵥ y₂))) r.1 * (Pm *ᵥ c) r.2) =
      (shoreFamily M).frameProd sort (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) (ev *ᵥ fun r => y₂ r.1 * c r.2) := by
    rw [legCap_cutM_mulVec M sort pc hpc, legCap_cutH_mulVec M sort pc hpc, legCap_left_mulVec,
      legCap_cutH_mulVec M sort pc hpc]
  have k2 : ev *ᵥ (fun r => (Qh *ᵥ y₁) r.1 * (Pm *ᵥ (rM (ev *ᵥ fun r => y₂ r.1 * c r.2) *ᵥ (Pm *ᵥ x₂))) r.2) =
      (shoreFamily M).frameProd sort (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) (ev *ᵥ fun r => y₂ r.1 * c r.2) := by
    rw [legCap_cutM_mulVec M sort pc hpc, legCap_cutH_mulVec M sort pc hpc, legCap_right_mulVec,
      legCap_cutM_mulVec M sort pc hpc]
  rw [k1, k2]

end Differences

end General

/-! ### Vectors with a cup inserted between two padded strings -/

section CupVectors

variable {A1 A2 A3 A4 A5 A6 : Type} [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5]
  [Fintype A6] [DecidableEq A1] [DecidableEq A2] [DecidableEq A3] [DecidableEq A4] [DecidableEq A5] [DecidableEq A6]

/-- The vector `a ⊗ u ⊗ Ω ⊗ v ⊗ d` of `((A₁ A₂) A₃) ((A₄ A₅) A₆)`, with `Ω` on `A₃ A₄`. -/
def padCupVec (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    ((A1 × A2) × A3) × ((A4 × A5) × A6) → ℂ :=
  fun j => ((a j.1.1.1 * u j.1.1.2) * Ω (j.1.2, j.2.1.1)) * (v j.2.1.2 * d j.2.2)

macro "padcupvec_tac" : tactic => `(tactic| (
  funext j
  simp only [padCupVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.ext_iff, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul,
    Finset.mul_sum]
  first
  | (refine Finset.sum_congr rfl fun _ _ => ?_; ring)
  | ring))

theorem padCupVec_actA (A : Matrix A1 A1 ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    (((A ⊗ₖ (1 : Matrix A2 A2 ℂ)) ⊗ₖ (1 : Matrix A3 A3 ℂ)) ⊗ₖ (1 : Matrix ((A4 × A5) × A6) ((A4 × A5) × A6) ℂ)) *ᵥ
      padCupVec a u Ω v d = padCupVec (A *ᵥ a) u Ω v d := by padcupvec_tac

theorem padCupVec_actU (B : Matrix A2 A2 ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    ((((1 : Matrix A1 A1 ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix A3 A3 ℂ)) ⊗ₖ (1 : Matrix ((A4 × A5) × A6) ((A4 × A5) × A6) ℂ)) *ᵥ
      padCupVec a u Ω v d = padCupVec a (B *ᵥ u) Ω v d := by padcupvec_tac

theorem padCupVec_actH (H : Matrix A3 A3 ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    (((1 : Matrix (A1 × A2) (A1 × A2) ℂ) ⊗ₖ H) ⊗ₖ (1 : Matrix ((A4 × A5) × A6) ((A4 × A5) × A6) ℂ)) *ᵥ
      padCupVec a u Ω v d = padCupVec a u ((H ⊗ₖ (1 : Matrix A4 A4 ℂ)) *ᵥ Ω) v d := by padcupvec_tac

theorem padCupVec_actM (Mm : Matrix A4 A4 ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    ((1 : Matrix ((A1 × A2) × A3) ((A1 × A2) × A3) ℂ) ⊗ₖ ((Mm ⊗ₖ (1 : Matrix A5 A5 ℂ)) ⊗ₖ (1 : Matrix A6 A6 ℂ))) *ᵥ
      padCupVec a u Ω v d = padCupVec a u (((1 : Matrix A3 A3 ℂ) ⊗ₖ Mm) *ᵥ Ω) v d := by padcupvec_tac

theorem padCupVec_actV (V : Matrix A5 A5 ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    ((1 : Matrix ((A1 × A2) × A3) ((A1 × A2) × A3) ℂ) ⊗ₖ (((1 : Matrix A4 A4 ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix A6 A6 ℂ))) *ᵥ
      padCupVec a u Ω v d = padCupVec a u Ω (V *ᵥ v) d := by padcupvec_tac

theorem padCupVec_actD (Dm : Matrix A6 A6 ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ) (v : A5 → ℂ) (d : A6 → ℂ) :
    ((1 : Matrix ((A1 × A2) × A3) ((A1 × A2) × A3) ℂ) ⊗ₖ ((1 : Matrix (A4 × A5) (A4 × A5) ℂ) ⊗ₖ Dm)) *ᵥ
      padCupVec a u Ω v d = padCupVec a u Ω v (Dm *ᵥ d) := by padcupvec_tac

theorem padCupVec_sum_u {ι : Type} [Fintype ι] (c : ι → ℂ) (a : A1 → ℂ) (u : ι → A2 → ℂ) (Ω : A3 × A4 → ℂ)
    (v : A5 → ℂ) (d : A6 → ℂ) :
    ∑ i, c i • padCupVec a (u i) Ω v d = padCupVec a (∑ i, c i • u i) Ω v d := by
  funext j
  simp only [padCupVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem padCupVec_sum_v {ι : Type} [Fintype ι] (c : ι → ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ)
    (v : ι → A5 → ℂ) (d : A6 → ℂ) :
    ∑ i, c i • padCupVec a u Ω (v i) d = padCupVec a u Ω (∑ i, c i • v i) d := by
  funext j
  simp only [padCupVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem padCupVec_sum_d {ι : Type} [Fintype ι] (c : ι → ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (Ω : A3 × A4 → ℂ)
    (v : A5 → ℂ) (d : ι → A6 → ℂ) :
    ∑ i, c i • padCupVec a u Ω v (d i) = padCupVec a u Ω v (∑ i, c i • d i) := by
  funext j
  simp only [padCupVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem insertMid_mulVec_cupVec (Ω : A3 × A1 → ℂ) (a : A1 → ℂ) (u : A2 → ℂ) (v : A5 → ℂ) (d : A3 → ℂ) :
    insertMid (Mt := A1) (Ht := A3) (Ut := A2) (Vt := A5) Ω *ᵥ
        (fun p => (a p.1.1 * (u p.1.2.1 * v p.1.2.2)) * d p.2) = padCupVec a u Ω v d := by
  funext i
  simp only [insertMid, padCupVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single ((i.1.1.1, (i.1.1.2, i.2.1.2)), i.2.2)]
  · simp only [and_self, ite_true]
    ring
  · intro j _ hj
    have : ¬ (i.1.1.1 = j.1.1 ∧ i.1.1.2 = j.1.2.1 ∧ i.2.1.2 = j.1.2.2 ∧ i.2.2 = j.2) := by
      rintro ⟨h1, h2, h3, h4⟩
      exact hj (Prod.ext (Prod.ext h1.symm (Prod.ext h2.symm h3.symm)) h4.symm)
    simp [this]
  · simp

/-- Two maps on `(A₁ (A₂ A₃)) A₄` that agree on the product vectors agree. -/
theorem matrix_ext_prod4m {R : Type} {X Y : Matrix R ((A1 × (A2 × A3)) × A4) ℂ}
    (h : ∀ (x₁ : A1 → ℂ) (x₂ : A2 → ℂ) (x₃ : A3 → ℂ) (x₄ : A4 → ℂ),
      X *ᵥ (fun p => (x₁ p.1.1 * (x₂ p.1.2.1 * x₃ p.1.2.2)) * x₄ p.2) =
        Y *ᵥ (fun p => (x₁ p.1.1 * (x₂ p.1.2.1 * x₃ p.1.2.2)) * x₄ p.2)) : X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1 1) (Pi.single j.1.2.1 1) (Pi.single j.1.2.2 1) (Pi.single j.2 1)) r
  have hs : (fun p : (A1 × (A2 × A3)) × A4 => ((Pi.single j.1.1 (1 : ℂ) : A1 → ℂ) p.1.1 *
      ((Pi.single j.1.2.1 (1 : ℂ) : A2 → ℂ) p.1.2.1 * (Pi.single j.1.2.2 (1 : ℂ) : A3 → ℂ) p.1.2.2)) *
      (Pi.single j.2 (1 : ℂ) : A4 → ℂ) p.2) = Pi.single j 1 := by
    funext p
    simp only [single_mul_single_prod, Prod.mk.eta]
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

end CupVectors

/-! ### The product over the list algebra on product vectors -/

section ListGeneric

variable {F : CodeFamily Bool} {N' : ℕ} (sort' : Fin N' → Bool)

theorem bal_mulVec {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (rX : (F.Tup sort' → ℂ) → Matrix X X ℂ) (lX : (F.Tup sort' → ℂ) → Matrix X' X' ℂ) (x : X → ℂ) (y : X' → ℂ) :
    balanceWith sort' rX lX *ᵥ (fun q => x q.1 * y q.2) =
      ∑ g : F.Tup sort' × F.Tup sort', coUnit (F.frameMul sort') (F.frameUnit sort') g •
        fun q => (rX (Pi.single g.1 1) *ᵥ x) q.1 * (lX (Pi.single g.2 1) *ᵥ y) q.2 := by
  unfold balanceWith
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_mulVec, kron_mulVec_prodVec]

theorem coUnit_close {X : Type} [Fintype X] [DecidableEq X] (lX : (F.Tup sort' → ℂ) → Matrix X X ℂ)
    (hl : IsLeftActionOf sort' lX) (x : X → ℂ) :
    ∑ g : F.Tup sort' × F.Tup sort', coUnit (F.frameMul sort') (F.frameUnit sort') g •
      (lX (Pi.single g.1 1) *ᵥ (lX (Pi.single g.2 1) *ᵥ x)) = x := by
  have h := coUnit_leftAction_sum sort' lX hl
  rw [← Fintype.sum_prod_type'
    (fun g y => coUnit (F.frameMul sort') (F.frameUnit sort') (g, y) • (lX (Pi.single g 1) * lX (Pi.single y 1)))] at h
  calc ∑ g : F.Tup sort' × F.Tup sort', coUnit (F.frameMul sort') (F.frameUnit sort') g •
        (lX (Pi.single g.1 1) *ᵥ (lX (Pi.single g.2 1) *ᵥ x))
      = (∑ g : F.Tup sort' × F.Tup sort', coUnit (F.frameMul sort') (F.frameUnit sort') g •
          (lX (Pi.single g.1 1) * lX (Pi.single g.2 1))) *ᵥ x := by
        rw [Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun g _ => by rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    _ = x := by rw [h, Matrix.one_mulVec]

end ListGeneric

/-! ### The kernel of the junction on the cut space is spanned by the differences -/

section Kernel

variable (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ev" => legCap (shoreKindCharts M) sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "κ" => legKappa M sort pc

/-- The differences on padded product vectors, with the host element `ε(x₂ ⊗ y₂)` in the middle. -/
theorem hostDiff_mulVec (hpc : IsPlace M sort pc) (T T' : List Bool) (x₁ : Gm → ℂ) (u : Gs × strType q T → ℂ)
    (y₁ : Gh → ℂ) (x₂ : Gm → ℂ) (y₂ : Gh → ℂ) (c : Gm → ℂ) (u' : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    hostDiff M sort pc T T' *ᵥ (fun p => ((padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.1.2) * (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) =
      (fun q => (padConc Ks sort T *ᵥ fun r => ((Pm *ᵥ x₁) r.1.1 * u r.1.2) *
          (Qh *ᵥ (lH (ev *ᵥ fun r => y₁ r.1 * x₂ r.2) *ᵥ (Qh *ᵥ y₂))) r.2) q.1 *
        (padConc Ks sort T' *ᵥ fun r => ((Pm *ᵥ c) r.1.1 * u' r.1.2) * (Qh *ᵥ d) r.2) q.2) -
      (fun q => (padConc Ks sort T *ᵥ fun r => ((Pm *ᵥ x₁) r.1.1 * u r.1.2) * (Qh *ᵥ y₁) r.2) q.1 *
        (padConc Ks sort T' *ᵥ fun r => ((Pm *ᵥ (rM (ev *ᵥ fun r => y₂ r.1 * c r.2) *ᵥ (Pm *ᵥ x₂))) r.1.1 * u' r.1.2) *
          (Qh *ᵥ d) r.2) q.2) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  unfold hostDiff
  rw [Matrix.sub_mulVec, kron_mulVec_prodVec_l, hostRight_padConc_mulVec,
    Matrix.submatrix_mulVec_equiv, Function.comp_id]
  have hre : ((fun p => ((padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.1.2) * (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2) ∘
      (Equiv.prodAssoc _ _ _).symm) =
      fun p => (padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1 *
        (fun s => (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) s.1 *
          (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) s.2) p.2 := by
    funext p
    simp only [Function.comp, Equiv.prodAssoc_symm_apply]
    ring
  rw [hre, kron_mulVec_prodVec_r, hostLeft_padConc_mulVec, returning_padConc_mulVec, returning_padConc_mulVec,
    returning_padConc_mulVec, returning_padConc_mulVec]
  simp only [idem_mulVec hP, idem_mulVec hQ]

/-- The insertion of the cup `κ` between the host element and the first padded string. -/
def padCupIns (T T' : List Bool) :
    Matrix ((((Gm × (Gs × strType q T)) × Gh) × (Gm × Gh)) × ((Gm × (Gs × strType q T')) × Gh))
      (((Gm × (Gs × strType q T)) × Gh) × ((Gm × (Gs × strType q T')) × Gh)) ℂ :=
  Matrix.of fun i j => (if i.1.1.1 = j.1.1 ∧ i.1.2.2 = j.1.2 ∧ i.2 = j.2 then 1 else 0) * κ (i.1.1.2, i.1.2.1)

theorem padCupIns_mulVec (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) (c : Gm → ℂ)
    (u' : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    padCupIns M sort pc T T' *ᵥ (fun p => ((a p.1.1.1 * u p.1.1.2) * b p.1.2) * ((c p.2.1.1 * u' p.2.1.2) * d p.2.2)) =
      ∑ r : Gh × Gm, κ r • fun p => (((a p.1.1.1.1 * u p.1.1.1.2) * (Pi.single r.1 1 : Gh → ℂ) p.1.1.2) *
        ((Pi.single r.2 1 : Gm → ℂ) p.1.2.1 * b p.1.2.2)) * ((c p.2.1.1 * u' p.2.1.2) * d p.2.2) := by
  funext i
  simp only [padCupIns, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((i.1.1.1, i.1.2.2), i.2)]
  · rw [Finset.sum_eq_single (i.1.1.2, i.1.2.1)]
    · simp only [and_self, ite_true, Pi.single_eq_same]
      ring
    · intro r _ hr
      have : ¬ (i.1.1.2 = r.1 ∧ i.1.2.1 = r.2) := fun h => hr (Prod.ext h.1.symm h.2.symm)
      by_cases h1 : i.1.1.2 = r.1
      · have h2 : i.1.2.1 ≠ r.2 := fun h2 => this ⟨h1, h2⟩
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · simp
  · intro j _ hj
    have : ¬ (i.1.1.1 = j.1.1 ∧ i.1.2.2 = j.1.2 ∧ i.2 = j.2) := by
      rintro ⟨h1, h2, h3⟩
      exact hj (Prod.ext (Prod.ext h1.symm h2.symm) h3.symm)
    simp [this]
  · simp

/-- **The lift of a pair of padded strings through the cup**: `Γ' = ((C_T ⊗ ε_E) ⊗ C_{T'}) κ`. -/
def padCupLift (T T' : List Bool) :
    Matrix (((Gs × strType q (padded T)) × (Gs × strType q (padded []))) × (Gs × strType q (padded T')))
      (((Gm × (Gs × strType q T)) × Gh) × ((Gm × (Gs × strType q T')) × Gh)) ℂ :=
  ((padConc Ks sort T ⊗ₖ εE) ⊗ₖ padConc Ks sort T') * padCupIns M sort pc T T'

/-- **The splitting at the junction through the cup**: `Φ = (T⁺ ⊗ T'⁺)(C_T ⊗ C_{T'})` after the cup `κ` is inserted
between the two strings. -/
def padCupSplit (T T' : List Bool) :
    Matrix ((Gs × strType q (padded T)) × (Gs × strType q (padded T')))
      ((Gm × ((Gs × strType q T) × (Gs × strType q T'))) × Gh) ℂ :=
  (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')) *
    (padConc Ks sort T ⊗ₖ padConc Ks sort T') * insertMid (Ut := Gs × strType q T) (Vt := Gs × strType q T') κ

/-- **The padding of the concatenation**: `J₀ = C_{T T'} (1 ⊗ ε_{T,T'} ⊗ 1)`. -/
def padConcJoin (T T' : List Bool) :
    Matrix (Gs × strType q (padded (T ++ T'))) ((Gm × ((Gs × strType q T) × (Gs × strType q T'))) × Gh) ℂ :=
  padConc Ks sort (T ++ T') * (((1 : Matrix Gm Gm ℂ) ⊗ₖ strConcat Ks sort T T') ⊗ₖ (1 : Matrix Gh Gh ℂ))

/-- A family of vectors that is linear in an element of the list algebra commutes with linear combinations. -/
theorem linearForm_sum {X ι : Type} [Fintype ι] (V : (Gs → ℂ) → X → ℂ)
    (hV : ∀ η, V η = ∑ g, η g • V (Pi.single g 1)) (c : ι → ℂ) (η : ι → Gs → ℂ) :
    ∑ i, c i • V (η i) = V (∑ i, c i • η i) := by
  rw [hV (∑ i, c i • η i)]
  simp only [hV (η _), Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem cv_lH_form (T : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (w : Gh → ℂ) (η : Gs → ℂ) :
    (padConc Ks sort T *ᵥ fun r => (a r.1.1 * u r.1.2) * (Qh *ᵥ (lH η *ᵥ w)) r.2) =
      ∑ g, η g • (padConc Ks sort T *ᵥ fun r => (a r.1.1 * u r.1.2) * (Qh *ᵥ (lH (Pi.single g 1) *ᵥ w)) r.2) := by
  conv_lhs => rw [(isLeftActionOf_adjLeft (Y := strType q [false]) (F := shoreFamily M) (sort := sort)).expand η]
  rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
  have e : (fun r : (Gm × (Gs × strType q T)) × Gh => (a r.1.1 * u r.1.2) *
      (∑ g, Qh *ᵥ ((η g • lH (Pi.single g 1)) *ᵥ w)) r.2) =
      ∑ g, η g • fun r : (Gm × (Gs × strType q T)) × Gh => (a r.1.1 * u r.1.2) *
        (Qh *ᵥ (lH (Pi.single g 1) *ᵥ w)) r.2 := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mulVec_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [e, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

theorem kappa_basis_sum :
    ∑ r : Gh × Gm, κ r • (fun r' : Gh × Gm => (Pi.single r.1 1 : Gh → ℂ) r'.1 * (Pi.single r.2 1 : Gm → ℂ) r'.2) =
      κ := by
  funext r'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r']
  · simp
  · intro b _ hb
    by_cases h1 : r'.2 = b.2
    · by_cases h2 : r'.1 = b.1
      · exact absurd (Prod.ext h2.symm h1.symm) hb
      · simp [h1, h2]
    · simp [h1]
  · simp

theorem padConcJoin_mulVec (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (v : Gs × strType q T' → ℂ)
    (d : Gh → ℂ) :
    padConcJoin M sort T T' *ᵥ (fun p => (a p.1.1 * (u p.1.2.1 * v p.1.2.2)) * d p.2) =
      padConc Ks sort (T ++ T') *ᵥ fun p => (a p.1.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 * v r.2) p.1.2) *
        d p.2 := by
  unfold padConcJoin
  rw [← Matrix.mulVec_mulVec]
  congr 1
  have k := kron_mulVec_prodVec ((1 : Matrix Gm Gm ℂ) ⊗ₖ strConcat Ks sort T T') (1 : Matrix Gh Gh ℂ)
    (fun r : Gm × ((Gs × strType q T) × (Gs × strType q T')) => a r.1 * (u r.2.1 * v r.2.2)) d
  rw [k, Matrix.one_mulVec, kron_mulVec_prodVec_r, Matrix.one_mulVec]

theorem padCupSplit_mulVec (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    padCupSplit M sort pc T T' *ᵥ (fun p => (a p.1.1 * (u p.1.2.1 * v p.1.2.2)) * d p.2) =
      ∑ r : Gh × Gm, κ r • fun q =>
        (padConc Ks sort T *ᵥ fun s => ((Pm *ᵥ a) s.1.1 * u s.1.2) * (Qh *ᵥ (Pi.single r.1 1 : Gh → ℂ)) s.2) q.1 *
        (padConc Ks sort T' *ᵥ fun s => ((Pm *ᵥ (Pi.single r.2 1 : Gm → ℂ)) s.1.1 * v s.1.2) * (Qh *ᵥ d) s.2) q.2 := by
  have hI : insertMid (Ut := Gs × strType q T) (Vt := Gs × strType q T') κ *ᵥ
      (fun p => (a p.1.1 * (u p.1.2.1 * v p.1.2.2)) * d p.2) =
      ∑ r : Gh × Gm, κ r • fun p => ((a p.1.1.1 * u p.1.1.2) * (Pi.single r.1 1 : Gh → ℂ) p.1.2) *
        (((Pi.single r.2 1 : Gm → ℂ) p.2.1.1 * v p.2.1.2) * d p.2.2) := by
    funext i
    simp only [insertMid, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ((i.1.1.1, (i.1.1.2, i.2.1.2)), i.2.2)]
    · rw [Finset.sum_eq_single (i.1.2, i.2.1.1)]
      · simp only [and_self, ite_true, Pi.single_eq_same]
        ring
      · intro r _ hr
        by_cases h1 : i.1.2 = r.1
        · have h2 : i.2.1.1 ≠ r.2 := fun h2 => hr (Prod.ext h1.symm h2.symm)
          simp [Pi.single_apply, h2]
        · simp [Pi.single_apply, h1]
      · simp
    · intro j _ hj
      have : ¬ (i.1.1.1 = j.1.1 ∧ i.1.1.2 = j.1.2.1 ∧ i.2.1.2 = j.1.2.2 ∧ i.2.2 = j.2) := by
        rintro ⟨h1, h2, h3, h4⟩
        exact hj (Prod.ext (Prod.ext h1.symm (Prod.ext h2.symm h3.symm)) h4.symm)
      simp [this]
    · simp
  unfold padCupSplit
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hI, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  have k := kron_mulVec_prodVec (padConc Ks sort T) (padConc Ks sort T')
    (fun s : (Gm × (Gs × strType q T)) × Gh => (a s.1.1 * u s.1.2) * (Pi.single r.1 1 : Gh → ℂ) s.2)
    (fun s : (Gm × (Gs × strType q T')) × Gh => ((Pi.single r.2 1 : Gm → ℂ) s.1.1 * v s.1.2) * d s.2)
  rw [k, kron_mulVec_prodVec, returning_padConc_mulVec, returning_padConc_mulVec]

theorem padCups_mulVec (T T' : List Bool) (x₁ : Gm → ℂ) (u : Gs × strType q T → ℂ) (y₁ : Gh → ℂ) (x₂ : Gm → ℂ)
    (y₂ : Gh → ℂ) (c : Gm → ℂ) (u' : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    ((padConc Ks sort T ⊗ₖ εE) ⊗ₖ padConc Ks sort T') *ᵥ
        (fun p => (((x₁ p.1.1.1.1 * u p.1.1.1.2) * y₁ p.1.1.2) * (x₂ p.1.2.1 * y₂ p.1.2.2)) *
          ((c p.2.1.1 * u' p.2.1.2) * d p.2.2)) =
      fun p => ((padConc Ks sort T *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.1.2) * (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) p.2 := by
  refine (kron_mulVec_prodVec _ _ (fun q : ((Gm × (Gs × strType q T)) × Gh) × (Gm × Gh) =>
    ((x₁ q.1.1.1 * u q.1.1.2) * y₁ q.1.2) * (x₂ q.2.1 * y₂ q.2.2))
    (fun r : (Gm × (Gs × strType q T')) × Gh => (c r.1.1 * u' r.1.2) * d r.2)).trans ?_
  have k := kron_mulVec_prodVec (padConc Ks sort T) εE (fun r : (Gm × (Gs × strType q T)) × Gh =>
    (x₁ r.1.1 * u r.1.2) * y₁ r.2) (fun r : Gm × Gh => x₂ r.1 * y₂ r.2)
  rw [k]

theorem sum_prodVec_left {ι X Y : Type} [Fintype ι] (c : ι → ℂ) (A : ι → X → ℂ) (B : Y → ℂ) :
    ∑ i, c i • (fun q : X × Y => A i q.1 * B q.2) = fun q => (∑ i, c i • A i) q.1 * B q.2 := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

local notation "cu" => coUnit (CodeFamily.frameMul (shoreFamily M) sort) (CodeFamily.frameUnit (shoreFamily M) sort)
local notation "eS" => (fun g : Gs => (Pi.single g 1 : Gs → ℂ))

theorem fun_sum_smul_mid {ι X Y Z : Type} [Fintype ι] (c : ι → ℂ) (x : X → ℂ) (w : ι → Y → ℂ) (z : Z → ℂ) :
    (fun p : (X × Y) × Z => (x p.1.1 * (∑ i, c i • w i) p.1.2) * z p.2) =
      ∑ i, c i • fun p : (X × Y) × Z => (x p.1.1 * w i p.1.2) * z p.2 := by
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fun_sum_smul_first {ι X Y Z : Type} [Fintype ι] (c : ι → ℂ) (w : ι → X × Y → ℂ) (z : Z → ℂ) :
    (fun p : (X × Y) × Z => (∑ i, c i • w i) p.1 * z p.2) = ∑ i, c i • fun p : (X × Y) × Z => w i p.1 * z p.2 := by
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The Gram matrix of the padding on a product vector**:
`C^* C (a ⊗ w ⊗ d) = ∑ t_p t_{p'} r(e_{p'₁}) a ⊗ l(e_{p'₂}) r(e_{p₁}) w ⊗ l(e_{p₂}) d`. -/
theorem padConc_gram_mulVec (T : List Bool) (a : Gm → ℂ) (w : Gs × strType q T → ℂ) (d : Gh → ℂ) :
    ((padConc Ks sort T)ᴴ * padConc Ks sort T) *ᵥ (fun p => (a p.1.1 * w p.1.2) * d p.2) =
      ∑ g : Gs × Gs, cu g • ∑ g' : Gs × Gs, cu g' • fun p =>
        ((rM (eS g'.1) *ᵥ a) p.1.1 * (adjLeft (Y := strType q T) (shoreFamily M) sort (eS g'.2) *ᵥ
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (eS g.1) *ᵥ w)) p.1.2) *
          (lH (eS g.2) *ᵥ d) p.2 := by
  rw [padConc_gram Ks sort T, ← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv]
  have e1 : ((fun p : (Gm × (Gs × strType q T)) × Gh => (a p.1.1 * w p.1.2) * d p.2) ∘
      (Equiv.prodAssoc Gm (Gs × strType q T) Gh).symm) = fun x => a x.1 * (w x.2.1 * d x.2.2) := by
    funext x
    simp only [Function.comp, Equiv.prodAssoc_symm_apply]
    ring
  rw [e1, kron_mulVec_prodVec_r, Matrix.one_mulVec, bal_mulVec sort]
  have e2 : ((fun p : Gm × ((Gs × strType q T) × Gh) => a p.1 * (∑ g : Gs × Gs, cu g • fun q =>
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (eS g.1) *ᵥ w) q.1 *
        (lH (eS g.2) *ᵥ d) q.2) p.2) ∘ (Equiv.prodAssoc Gm (Gs × strType q T) Gh)) =
      ∑ g : Gs × Gs, cu g • fun p : (Gm × (Gs × strType q T)) × Gh => (a p.1.1 *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (eS g.1) *ᵥ w) p.1.2) *
          (lH (eS g.2) *ᵥ d) p.2 := by
    funext p
    simp only [Function.comp, Equiv.prodAssoc_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e2, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mulVec_smul, kron_mulVec_prodVec_l, Matrix.one_mulVec, bal_mulVec sort, fun_sum_smul_first]

/-- The padding of the concatenation, adjoint, on the padding of a concatenated product vector. -/
theorem padConcJoin_adj_mulVec (T T' : List Bool) (x : Gm → ℂ) (u : Gs × strType q T → ℂ)
    (v : Gs × strType q T' → ℂ) (y : Gh → ℂ) :
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ strConcat Ks sort T T') ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ *ᵥ
        (fun p => (x p.1.1 * (strConcat Ks sort T T' *ᵥ fun r => u r.1 * v r.2) p.1.2) * y p.2) =
      ∑ g : Gs × Gs, cu g • fun p => (x p.1.1 *
        ((adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (eS g.1) *ᵥ u) p.1.2.1 *
          (adjLeft (Y := strType q T') (shoreFamily M) sort (eS g.2) *ᵥ v) p.1.2.2)) * y p.2 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, kron_mulVec_prodVec_l, Matrix.one_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, strConcat_adjoint_mul Ks sort T T', bal_mulVec sort]
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The splitting through the cup, on the cup vector. -/
def cupPsi (T T' : List Bool) :
    Matrix ((Gs × strType q (padded T)) × (Gs × strType q (padded T')))
      (((Gm × (Gs × strType q T)) × Gh) × ((Gm × (Gs × strType q T')) × Gh)) ℂ :=
  (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')) * (padConc Ks sort T ⊗ₖ padConc Ks sort T')

theorem cupPsi_left_eq (T T' : List Bool) {X X' : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ}
    (h : padConc Ks sort T * X = padConc Ks sort T * X') :
    cupPsi M sort pc T T' * (X ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T')) × Gh) ((Gm × (Gs × strType q T')) × Gh) ℂ)) =
      cupPsi M sort pc T T' * (X' ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T')) × Gh) ((Gm × (Gs × strType q T')) × Gh) ℂ)) := by
  have e : (padConc Ks sort T ⊗ₖ padConc Ks sort T') *
      (X ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T')) × Gh) ((Gm × (Gs × strType q T')) × Gh) ℂ)) =
      (padConc Ks sort T ⊗ₖ padConc Ks sort T') *
      (X' ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T')) × Gh) ((Gm × (Gs × strType q T')) × Gh) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h]
  unfold cupPsi
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc]

theorem cupPsi_right_eq (T T' : List Bool) {X X' : Matrix ((Gm × (Gs × strType q T')) × Gh) ((Gm × (Gs × strType q T')) × Gh) ℂ}
    (h : padConc Ks sort T' * X = padConc Ks sort T' * X') :
    cupPsi M sort pc T T' * ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ X) =
      cupPsi M sort pc T T' * ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ X') := by
  have e : (padConc Ks sort T ⊗ₖ padConc Ks sort T') *
      ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ X) =
      (padConc Ks sort T ⊗ₖ padConc Ks sort T') *
      ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ X') := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h]
  unfold cupPsi
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc]

theorem one_kron_assoc3 {A B Cc : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Cc]
    [DecidableEq Cc] :
    ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix Cc Cc ℂ) = (1 : Matrix ((A × B) × Cc) ((A × B) × Cc) ℂ) := by
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- **The first slide**: `ψ(r(η) a, u, Ω, v, d) = ψ(a, l(η) u, Ω, v, d)`. -/
theorem cupPsi_slide_MU (T T' : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (Ω : Gh × Gm → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    cupPsi M sort pc T T' *ᵥ padCupVec (rM η *ᵥ a) u Ω v d =
      cupPsi M sort pc T T' *ᵥ padCupVec a (adjLeft (Y := strType q T) (shoreFamily M) sort η *ᵥ u) Ω v d := by
  rw [← padCupVec_actA, ← padCupVec_actU, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    cupPsi_left_eq M sort pc T T' (padConc_bal_MU T η).symm]

/-- **The second slide, through the cup**: `ψ(a, r(η) u, κ, v, d) = ψ(a, u, κ, l(η) v, d)`. -/
theorem cupPsi_slide_cup (T T' : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (u : Gs × strType q T → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    cupPsi M sort pc T T' *ᵥ padCupVec a (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η *ᵥ u) κ v d =
      cupPsi M sort pc T T' *ᵥ padCupVec a u κ (adjLeft (Y := strType q T') (shoreFamily M) sort η *ᵥ v) d := by
  rw [← padCupVec_actU, Matrix.mulVec_mulVec, cupPsi_left_eq M sort pc T T' (padConc_bal_UH T η),
    ← Matrix.mulVec_mulVec, padCupVec_actH, kappa_left, ← kappa_right, ← padCupVec_actM, Matrix.mulVec_mulVec,
    cupPsi_right_eq M sort pc T T' (padConc_bal_MU T' η).symm, ← Matrix.mulVec_mulVec, padCupVec_actV]

/-- **The third slide**: `ψ(a, u, Ω, r(η) v, d) = ψ(a, u, Ω, v, l(η) d)`. -/
theorem cupPsi_slide_UH (T T' : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (Ω : Gh × Gm → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    cupPsi M sort pc T T' *ᵥ padCupVec a u Ω (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η *ᵥ v) d =
      cupPsi M sort pc T T' *ᵥ padCupVec a u Ω v (lH η *ᵥ d) := by
  rw [← padCupVec_actV, ← padCupVec_actD, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    cupPsi_right_eq M sort pc T T' (padConc_bal_UH T' η)]

theorem S_adjLeft_mulVec (T T' : List Bool) (η : Gs → ℂ) (u : Gs × strType q T → ℂ) (v : Gs × strType q T' → ℂ) :
    adjLeft (Y := strType q (T ++ T')) (shoreFamily M) sort η *ᵥ (strConcat Ks sort T T' *ᵥ fun r => u r.1 * v r.2) =
      strConcat Ks sort T T' *ᵥ fun r => (adjLeft (Y := strType q T) (shoreFamily M) sort η *ᵥ u) r.1 * v r.2 := by
  rw [Matrix.mulVec_mulVec, ← strConcat_adjLeft (K := Ks) (sort := sort) T T' η, ← Matrix.mulVec_mulVec,
    kron_mulVec_prodVec, Matrix.one_mulVec]

theorem S_adjRight_mulVec (T T' : List Bool) (η : Gs → ℂ) (u : Gs × strType q T → ℂ) (v : Gs × strType q T' → ℂ) :
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T')) η *ᵥ
        (strConcat Ks sort T T' *ᵥ fun r => u r.1 * v r.2) =
      strConcat Ks sort T T' *ᵥ fun r => u r.1 *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') η *ᵥ v) r.2 := by
  rw [Matrix.mulVec_mulVec, ← strConcat_adjRight Ks sort T T' η, ← Matrix.mulVec_mulVec,
    kron_mulVec_prodVec, Matrix.one_mulVec]

theorem cupPsi_close_u (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (Ω : Gh × Gm → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    ∑ g : Gs × Gs, cu g • (cupPsi M sort pc T T' *ᵥ padCupVec a
      (adjLeft (Y := strType q T) (shoreFamily M) sort (Pi.single g.1 1) *ᵥ
        (adjLeft (Y := strType q T) (shoreFamily M) sort (Pi.single g.2 1) *ᵥ u)) Ω v d) =
      cupPsi M sort pc T T' *ᵥ padCupVec a u Ω v d := by
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [padCupVec_sum_u, coUnit_close sort _ isLeftActionOf_adjLeft]

theorem cupPsi_close_v (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (Ω : Gh × Gm → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    ∑ g : Gs × Gs, cu g • (cupPsi M sort pc T T' *ᵥ padCupVec a u Ω
      (adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g.1 1) *ᵥ
        (adjLeft (Y := strType q T') (shoreFamily M) sort (Pi.single g.2 1) *ᵥ v)) d) =
      cupPsi M sort pc T T' *ᵥ padCupVec a u Ω v d := by
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [padCupVec_sum_v, coUnit_close sort _ isLeftActionOf_adjLeft]

theorem cupPsi_close_d (T T' : List Bool) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (Ω : Gh × Gm → ℂ)
    (v : Gs × strType q T' → ℂ) (d : Gh → ℂ) :
    ∑ g : Gs × Gs, cu g • (cupPsi M sort pc T T' *ᵥ padCupVec a u Ω v
      (lH (Pi.single g.1 1) *ᵥ (lH (Pi.single g.2 1) *ᵥ d))) =
      cupPsi M sort pc T T' *ᵥ padCupVec a u Ω v d := by
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [padCupVec_sum_d, coUnit_close sort _ isLeftActionOf_adjLeft]

/-- **The splitting absorbs the kernel of the padding of the concatenation**: `Φ J₀^* J₀ = Φ`. -/
theorem cupSplit_absorb (hpc : IsPlace M sort pc) (T T' : List Bool) :
    padCupSplit M sort pc T T' * (padConcJoin M sort T T')ᴴ * padConcJoin M sort T T' = padCupSplit M sort pc T T' := by
  have hΦ : padCupSplit M sort pc T T' = cupPsi M sort pc T T' *
      insertMid (Ut := Gs × strType q T) (Vt := Gs × strType q T') κ := rfl
  refine matrix_ext_prod4m fun a u v d => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, padConcJoin_mulVec]
  have hJ : (padConcJoin M sort T T')ᴴ = (((1 : Matrix Gm Gm ℂ) ⊗ₖ strConcat Ks sort T T') ⊗ₖ
      (1 : Matrix Gh Gh ℂ))ᴴ * (padConc Ks sort (T ++ T'))ᴴ := by
    unfold padConcJoin; rw [Matrix.conjTranspose_mul]
  rw [hJ, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := (padConc Ks sort (T ++ T'))ᴴ), padConc_gram_mulVec]
  simp only [S_adjRight_mulVec, S_adjLeft_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, padConcJoin_adj_mulVec]
  rw [hΦ]
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, insertMid_mulVec_cupVec]
  simp only [cupPsi_slide_cup, cupPsi_close_v, cupPsi_slide_UH, cupPsi_slide_MU, cupPsi_close_u, cupPsi_close_d]
/-- **The kernel identity**: `λ₀ (T⁺ ⊗ T'⁺) - Φ J₀^* ev_{T,T'} = Δ Γ`, with `Γ = Γ' (C_T ⊗ C_{T'})^*`. -/
theorem kernel_identity (hpc : IsPlace M sort pc) {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (T T' : List Bool) :
    lam • (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')) -
        padCupSplit M sort pc T T' * (padConcJoin M sort T T')ᴴ * junctionConcat M sort pc T T' =
      hostDiff M sort pc T T' * (padCupLift M sort pc T T' * (padConc Ks sort T ⊗ₖ padConc Ks sort T')ᴴ) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  set Y := lam • (returning Ks sort pc (padded T) ⊗ₖ returning Ks sort pc (padded T')) -
    padCupSplit M sort pc T T' * (padConcJoin M sort T T')ᴴ * junctionConcat M sort pc T T' with hY
  suffices h : Y * (padConc Ks sort T ⊗ₖ padConc Ks sort T') = hostDiff M sort pc T T' * padCupLift M sort pc T T' by
    calc Y = Y * ((padConc Ks sort T ⊗ₖ padConc Ks sort T') * (padConc Ks sort T ⊗ₖ padConc Ks sort T')ᴴ) := by
          rw [padConc_kron_coiso, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have habs := cupSplit_absorb M sort pc hpc T T'
  refine matrix_ext_prod6 fun a u b c u' d => ?_
  have hCC : (padConc Ks sort T ⊗ₖ padConc Ks sort T') *ᵥ
      (fun p => ((a p.1.1.1 * u p.1.1.2) * b p.1.2) * ((c p.2.1.1 * u' p.2.1.2) * d p.2.2)) =
      fun q => (padConc Ks sort T *ᵥ fun r => (a r.1.1 * u r.1.2) * b r.2) q.1 *
        (padConc Ks sort T' *ᵥ fun r => (c r.1.1 * u' r.1.2) * d r.2) q.2 :=
    kron_mulVec_prodVec _ _ (fun r : (Gm × (Gs × strType q T)) × Gh => (a r.1.1 * u r.1.2) * b r.2)
      (fun r : (Gm × (Gs × strType q T')) × Gh => (c r.1.1 * u' r.1.2) * d r.2)
  -- the left side
  rw [← Matrix.mulVec_mulVec, hCC, hY, Matrix.sub_mulVec, Matrix.smul_mulVec, kron_mulVec_prodVec,
    returning_padConc_mulVec, returning_padConc_mulVec, ← Matrix.mulVec_mulVec,
    junctionConcat_mulVec M sort pc hP hQ]
  set η := ev *ᵥ fun r => b r.1 * c r.2 with hη
  have hJ := padConcJoin_mulVec M sort T T' (Pm *ᵥ a) u
    (adjLeft (Y := strType q T') (shoreFamily M) sort η *ᵥ u') (Qh *ᵥ d)
  rw [← hJ, Matrix.mulVec_mulVec, habs, padCupSplit_mulVec]
  -- the right side
  unfold padCupLift
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, padCupIns_mulVec, Matrix.mulVec_sum, Matrix.mulVec_sum]
  have hterm : ∀ i : Gh × Gm, hostDiff M sort pc T T' *ᵥ (((padConc Ks sort T ⊗ₖ εE) ⊗ₖ padConc Ks sort T') *ᵥ
      (κ i • fun p => (((a p.1.1.1.1 * u p.1.1.1.2) * (Pi.single i.1 1 : Gh → ℂ) p.1.1.2) *
        ((Pi.single i.2 1 : Gm → ℂ) p.1.2.1 * b p.1.2.2)) * ((c p.2.1.1 * u' p.2.1.2) * d p.2.2))) =
      κ i • ((fun q => (padConc Ks sort T *ᵥ fun r => ((Pm *ᵥ a) r.1.1 * u r.1.2) *
          (Qh *ᵥ (lH (ev *ᵥ fun r => (Pi.single i.1 1 : Gh → ℂ) r.1 * (Pi.single i.2 1 : Gm → ℂ) r.2) *ᵥ
            (Qh *ᵥ b))) r.2) q.1 *
        (padConc Ks sort T' *ᵥ fun r => ((Pm *ᵥ c) r.1.1 * u' r.1.2) * (Qh *ᵥ d) r.2) q.2) -
      (fun q => (padConc Ks sort T *ᵥ fun r => ((Pm *ᵥ a) r.1.1 * u r.1.2) * (Qh *ᵥ (Pi.single i.1 1 : Gh → ℂ)) r.2) q.1 *
        (padConc Ks sort T' *ᵥ fun r => ((Pm *ᵥ (rM η *ᵥ (Pm *ᵥ (Pi.single i.2 1 : Gm → ℂ)))) r.1.1 * u' r.1.2) *
          (Qh *ᵥ d) r.2) q.2)) := by
    intro i
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, padCups_mulVec, hostDiff_mulVec M sort pc hpc]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [smul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · -- the first terms: the cup is capped by `ev`
    rw [sum_prodVec_left]
    set V : (Gs → ℂ) → (Gs × strType q (padded T) → ℂ) := fun η' =>
      padConc Ks sort T *ᵥ fun r => ((Pm *ᵥ a) r.1.1 * u r.1.2) * (Qh *ᵥ (lH η' *ᵥ (Qh *ᵥ b))) r.2 with hV
    have hVf : ∀ η', V η' = ∑ g, η' g • V (Pi.single g 1) := fun η' => cv_lH_form M sort pc T _ u _ η'
    have hs := linearForm_sum M sort V hVf κ
      (fun i : Gh × Gm => ev *ᵥ fun r => (Pi.single i.1 1 : Gh → ℂ) r.1 * (Pi.single i.2 1 : Gm → ℂ) r.2)
    have hk : ∑ i : Gh × Gm, κ i • (ev *ᵥ fun r => (Pi.single i.1 1 : Gh → ℂ) r.1 * (Pi.single i.2 1 : Gm → ℂ) r.2) =
        lam • (shoreFamily M).frameUnit sort := by
      simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
      rw [kappa_basis_sum, legKappa, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hVl : V (lam • (shoreFamily M).frameUnit sort) = lam • V ((shoreFamily M).frameUnit sort) := by
      rw [hVf, hVf ((shoreFamily M).frameUnit sort), Finset.smul_sum]
      simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
    have hV1 : V ((shoreFamily M).frameUnit sort) =
        padConc Ks sort T *ᵥ fun r => ((Pm *ᵥ a) r.1.1 * u r.1.2) * (Qh *ᵥ b) r.2 := by
      rw [hV]
      simp only [adjLeft_unit, Matrix.one_mulVec, idem_mulVec hQ]
    have e1 : (∑ i : Gh × Gm, κ i • V (ev *ᵥ fun r => (Pi.single i.1 1 : Gh → ℂ) r.1 *
        (Pi.single i.2 1 : Gm → ℂ) r.2)) = lam • padConc Ks sort T *ᵥ
          fun r => ((Pm *ᵥ a) r.1.1 * u r.1.2) * (Qh *ᵥ b) r.2 := by
      rw [hs, hk, hVl, hV1]
    rw [e1]
    funext qq
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · -- the second terms, one by one
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg (κ r • ·) ?_
    funext qq
    rw [idem_mulVec hP, idem_mulVec hQ, padConc_balance_mulVec]
    have hc := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort)
      (KindCharts.strCarrier (shoreKindCharts M) [true]) pc η
    have e2 : Pm *ᵥ (rM η *ᵥ (Pm *ᵥ (Pi.single r.2 1 : Gm → ℂ))) = rM η *ᵥ (Pm *ᵥ (Pi.single r.2 1 : Gm → ℂ)) := by
      rw [Matrix.mulVec_mulVec]
      erw [hc]
      rw [← Matrix.mulVec_mulVec, idem_mulVec hP]
    rw [e2]

end Kernel

namespace Corner

/-- **Lemma 15.43(ii).** At a place `c`, the cap `ev` of the leg satisfies `ev ev^* = λ₀` with a number `λ₀ > 0`,
and `T⁺ ⊗_E T'⁺ ≅ (T T')⁺` by `λ₀^{-1/2} ev_{T,T'}`: the junction `ev_{T,T'}` satisfies `ev_{T,T'} ev_{T,T'}^* = λ₀`
on `(T T')⁺`, it vanishes on the differences `ρ(t ⊗ X) ⊗ t' - t ⊗ λ(X ⊗ t')`, and a vector `v` of `T⁺ ⊗ T'⁺`
satisfies `ev_{T,T'}^* ev_{T,T'} v = λ₀ v` exactly when it lies in the cut space and is orthogonal to the
differences, that is, in `T⁺ ⊗_E T'⁺`. -/
theorem padProduct (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) (T T' : List Bool) :
    ∃ lam : ℝ, 0 < lam ∧
      legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (lam : ℂ) • 1 ∧
      junctionConcat M sort pc T T' * (junctionConcat M sort pc T T')ᴴ =
        (lam : ℂ) • returning (shoreKindCharts M) sort pc (padded (T ++ T')) ∧
      junctionConcat M sort pc T T' * hostDiff M sort pc T T' = 0 ∧
      ∀ v : (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ×
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T')) → ℂ,
        ((junctionConcat M sort pc T T')ᴴ * junctionConcat M sort pc T T') *ᵥ v = (lam : ℂ) • v ↔
          ((returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ
              returning (shoreKindCharts M) sort pc (padded T')) *ᵥ v = v ∧
            (hostDiff M sort pc T T')ᴴ *ᵥ v = 0) := by
  obtain ⟨lnum, rnum, hl, hr, -⟩ := id hpc
  have hN : 2 ≤ N := by
    have hne : lnum ≠ rnum := fun h => by rw [h] at hl; rw [hl] at hr; exact Bool.false_ne_true hr
    have := Fin.val_ne_of_ne hne
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  obtain ⟨hgram, hpos⟩ := legCap_gram_of_isPlace hpc
  have hRR := fun T₀ : List Bool => returning_idem_of hpc T₀
  have hpj : returning (shoreKindCharts M) sort pc (padded (T ++ T')) * junctionConcat M sort pc T T' =
      junctionConcat M sort pc T T' := by
    unfold junctionConcat
    simp only [← Matrix.mul_assoc, hRR]
  have hjR : junctionConcat M sort pc T T' * (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ
      returning (shoreKindCharts M) sort pc (padded T')) = junctionConcat M sort pc T T' := by
    unfold junctionConcat
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hRR, hRR]
  have hRh : (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T'))ᴴ =
      returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T') := by
    rw [Matrix.conjTranspose_kronecker, returning_herm_of hpc, returning_herm_of hpc]
  have h1 := junctionConcat_gram M sort pc hgram hPh hP hQh hQ T T'
  have hjΔ := junctionConcat_hostDiff M sort pc hpc T T'
  have hker := kernel_identity M sort pc hpc hgram T T'
  exact ⟨_, hpos, hgram, h1, hjΔ, fun v => initialSpace_iff hpos h1 hpj hjR hRh hjΔ hker v⟩

end Corner

end SymPlGH.Paper.Section15Steps
