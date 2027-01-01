module

public import SymPlGH.Paper.Section15StepsLiftsRulesPadding

/-!
# Section 15.11, Lemma 15.43(iv) and rule (L3): the left inverse of the padding with cut legs

The left inverse `unpadGen` of the padding `padGen Y = (C ⊗ 1)(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)` traces out
the two legs `M` and `H`. Tracing them out against weights `W_M`, `W_H` (`unpadGenW`) gives `Y` weighted by
the two partial traces: `unpadGenW (padGen Y) = (A_U ⊗ B_L) Y`, with `A_U = ∂_M[(W_M ⊗ 1)(P ⊗ 1) bal(r_M, l_U)]`
and `B_L = ∂^H[ψ^* ψ (1 ⊗ W_H)]`. For the legs cut by a place `p`, `P' = P r(p)` and `Q' = Q l(p)`, the two
weights are `m l(p)` on `U` and `m' r(p)` on the lift (the weight `l(p)` of `H` crosses the product over `𝒩`
to the right action on the lift). So padding is faithful on the `p`-cut part of a passage: two maps with the
same padding agree after the cut, and the cut map is `R_T` cut by `l(p)` at the target and by `r(p)` at the
source of the string `T` (rule (L3)).

* `unpadGenW`, `unpadGenW_one_one`: the weighted partial trace; with unit weights it is `unpadGen`.
* `unpadGen_inner_padGen`: `(1 ⊗ 1 ⊗ ψ)^* (C^* ⊗ 1) padGen Y (φ ⊗ 1 ⊗ 1)^*` in terms of the legs.
* `ptrW_onLH_onMU_padA3`: the weighted trace of `onLH B (onMU A) (1 ⊗ Y ⊗ 1)`.
* `unpadGenW_padGen`: the weighted left inverse.
* `unpadGenW_padGen_cut`: the cut legs `P r(p)`, `Q l(p)`.
* `liftMap_unpadCut`, `liftMap_cut_eq_of_padGen`, `liftMap_cut_both_ends`: at the maps of a lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Lt Ht Xo Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]
  [Fintype Tp] [DecidableEq Tp]

/-- **The left inverse of the padding with weighted legs**: compose with `(1 ⊗ 1 ⊗ ψ)^* (C^* ⊗ 1)` on the
left and `(φ ⊗ 1 ⊗ 1)^*` on the right, and trace out the leg `M` against `W_M` and the leg `H` against
`W_H`. -/
def unpadGenW (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Wm : Matrix Mt Mt ℂ) (Wh : Matrix Ht Ht ℂ)
    (Z : Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ) : Matrix (Ut × Lt) (Lt × Ut) ℂ :=
  Matrix.of fun i j => ∑ a : Mt, ∑ a' : Mt, ∑ h : Ht, ∑ h' : Ht, Wm a' a * Wh h' h *
    ((padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Z * (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ)
      (a, (i.1, (i.2, h))) (((a', j.1), j.2), h')

/-- With unit weights, `unpadGenW` is `unpadGen`. -/
theorem unpadGenW_one_one (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Z : Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ) :
    unpadGenW C ψ φ 1 1 Z = unpadGen C ψ φ Z := by
  ext i j
  simp only [unpadGenW, unpadGen, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    simp [Matrix.one_apply, hb]) (by simp)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h (fun b _ hb => by simp [Matrix.one_apply, hb]) (by simp)]
  simp

theorem unpadGenW_sub (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Wm : Matrix Mt Mt ℂ) (Wh : Matrix Ht Ht ℂ)
    (Z Z' : Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ) :
    unpadGenW C ψ φ Wm Wh (Z - Z') = unpadGenW C ψ φ Wm Wh Z - unpadGenW C ψ φ Wm Wh Z' := by
  ext i j
  simp only [unpadGenW, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul, mul_sub,
    Finset.sum_sub_distrib]

/-! ### Partial traces against weights -/

section Traces

variable {A X X' : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-- The partial trace over the left factor is cyclic in that factor. -/
theorem ptrL_kron_one_mul_gen (W : Matrix A A ℂ) (Z : Matrix (A × X) (A × X') ℂ) :
    ptrL ((W ⊗ₖ (1 : Matrix X X ℂ)) * Z) = ptrL (Z * (W ⊗ₖ (1 : Matrix X' X' ℂ))) := by
  ext i j
  simp only [ptrL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A map of the right factor after `Z` leaves the partial trace over the left factor. -/
theorem ptrL_mul_one_kron_gen (Z : Matrix (A × X) (A × X') ℂ) (B : Matrix X' X' ℂ) :
    ptrL (Z * ((1 : Matrix A A ℂ) ⊗ₖ B)) = ptrL Z * B := by
  ext i j
  simp only [ptrL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A map of the left factor after `Z` leaves the partial trace over the right factor. -/
theorem ptrR_mul_kron_one_gen (Z : Matrix (X × A) (X' × A) ℂ) (B : Matrix X' X' ℂ) :
    ptrR (Z * (B ⊗ₖ (1 : Matrix A A ℂ))) = ptrR Z * B := by
  ext i j
  simp only [ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  rw [Finset.sum_comm]

end Traces

theorem sum_pair_out {A U L : Type} [Fintype A] [Fintype U] [Fintype L] (g : A → U → L → ℂ) :
    ∑ a, ∑ u, ∑ l, g a u l = ∑ u, ∑ l, ∑ a, g a u l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The weighted trace of the legs**: tracing `onLH B (onMU A) (1 ⊗ Y ⊗ 1)` over `M` against `W_M` and over
`H` against `W_H` gives `(∂_M[(W_M ⊗ 1) A] ⊗ ∂^H[B (1 ⊗ W_H)]) Y`. -/
theorem ptrW_onLH_onMU_padA3 (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (A : Matrix (Mt × Ut) (Mt × Ut) ℂ)
    (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Wm : Matrix Mt Mt ℂ) (Wh : Matrix Ht Ht ℂ) :
    (Matrix.of fun (i : Ut × Lt) (j : Lt × Ut) => ∑ a : Mt, ∑ a' : Mt, ∑ h : Ht, ∑ h' : Ht, Wm a' a * Wh h' h *
      (onLH (Mt := Mt) (Ut := Ut) B * onMU (Lt := Lt) (Ht := Ht) A * padA3 (Mt := Mt) (Ht := Ht) Y)
        (a, (i.1, (i.2, h))) (((a', j.1), j.2), h')) =
      (ptrL ((Wm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * A) ⊗ₖ ptrR (B * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Wh))) * Y := by
  ext ⟨u, l⟩ ⟨l', u'⟩
  have eA : ∀ u₂, ptrL ((Wm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * A) u u₂ = ∑ a, ∑ a', Wm a' a * A (a, u) (a', u₂) := by
    intro u₂
    simp only [ptrL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact Finset.sum_comm
  have eB : ∀ l₁, ptrR (B * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Wh)) l l₁ = ∑ h, ∑ h', Wh h' h * B (l, h) (l₁, h') := by
    intro l₁
    simp only [ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.of_apply, onLH_onMU_padA3_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, eA, eB]
  -- both sides are one sum over `a, a', h, h', u₂, l₁`
  have lhs : ∀ a a' h h', Wm a' a * Wh h' h *
      ∑ u₂, ∑ l₁, B (l, h) (l₁, h') * A (a, u) (a', u₂) * Y (u₂, l₁) (l', u') =
      ∑ u₂, ∑ l₁, Wm a' a * A (a, u) (a', u₂) * (Wh h' h * B (l, h) (l₁, h')) * Y (u₂, l₁) (l', u') := by
    intro a a' h h'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [lhs]
  have rhs : ∀ u₂ l₁, (∑ a, ∑ a', Wm a' a * A (a, u) (a', u₂)) * (∑ h, ∑ h', Wh h' h * B (l, h) (l₁, h')) *
      Y (u₂, l₁) (l', u') =
      ∑ a, ∑ a', ∑ h, ∑ h', Wm a' a * A (a, u) (a', u₂) * (Wh h' h * B (l, h) (l₁, h')) * Y (u₂, l₁) (l', u') := by
    intro u₂ l₁
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [rhs]
  calc ∑ a, ∑ a', ∑ h, ∑ h', ∑ u₂, ∑ l₁,
        Wm a' a * A (a, u) (a', u₂) * (Wh h' h * B (l, h) (l₁, h')) * Y (u₂, l₁) (l', u')
      = ∑ a, ∑ a', ∑ h, ∑ u₂, ∑ l₁, ∑ h',
        Wm a' a * A (a, u) (a', u₂) * (Wh h' h * B (l, h) (l₁, h')) * Y (u₂, l₁) (l', u') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          sum_pair_out _
    _ = ∑ a, ∑ a', ∑ u₂, ∑ l₁, ∑ h, ∑ h',
        Wm a' a * A (a, u) (a', u₂) * (Wh h' h * B (l, h) (l₁, h')) * Y (u₂, l₁) (l', u') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_pair_out _
    _ = ∑ a, ∑ u₂, ∑ l₁, ∑ a', ∑ h, ∑ h',
        Wm a' a * A (a, u) (a', u₂) * (Wh h' h * B (l, h) (l₁, h')) * Y (u₂, l₁) (l', u') :=
        Finset.sum_congr rfl fun _ _ => sum_pair_out _
    _ = _ := sum_pair_out _

section Main

variable {F : SymPlGH.Evaluation.Frames.CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The padding read between the adjoints of its outer factors**:
`(1 ⊗ 1 ⊗ ψ)^* (C^* ⊗ 1) padGen Y (φ ⊗ 1 ⊗ 1)^* = onLH(ψ^* ψ) onMU((P ⊗ 1) bal(r_M, l_U)) (1 ⊗ Y ⊗ 1)`,
under the hypotheses of `unpadGen_padGen`. -/
theorem unpadGen_inner_padGen (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ)
    (rM : (F.Tup sort → ℂ) → Matrix Mt Mt ℂ) (lU rU : (F.Tup sort → ℂ) → Matrix Ut Ut ℂ)
    (Ll : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ) (lH : (F.Tup sort → ℂ) → Matrix Ht Ht ℂ)
    (hrM : IsRightActionOf sort rM) (hlU : IsLeftActionOf sort lU) (hPm : ∀ η, Pm * rM η = rM η * Pm)
    (hGram : Cᴴ * C = (balanceWith sort rM lU ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc Mt Ut Ht)
        (Equiv.prodAssoc Mt Ut Ht)))
    (hψ : ((balanceWith sort rU lH ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc Ut Ht Xo).symm
        (Equiv.prodAssoc Ut Ht Xo).symm) * ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * ((balanceWith sort rU Ll ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
        (Equiv.prodAssoc Ut Lt Ht).symm (Equiv.prodAssoc Ut Lt Ht).symm))
    (hφ : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * balanceWith sort rM Ll)
    (hYl : ∀ η, Y * (Ll η ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (lU η ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y)
    (hYt : balanceWith sort rU Ll * Y = Y) :
    (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGen C ψ φ Y *
      (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ =
      onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) *
        onMU (Lt := Lt) (Ht := Ht) ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * balanceWith sort rM lU) *
        padA3 (Mt := Mt) (Ht := Ht) Y := by
  set BMU := balanceWith sort rM lU
  have h1 : (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      padA2 ψ = onLH (ψᴴ * ψ) * onMU BMU * onUL (balanceWith sort rU Ll) := by
    have hk : (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
        ((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          ((((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix
            (Equiv.prodAssoc Mt Ut Ht) (Equiv.prodAssoc Mt Ut Ht)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hGram, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 ψ
        = (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * ((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            (((((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix
              (Equiv.prodAssoc Mt Ut Ht) (Equiv.prodAssoc Mt Ut Ht)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 ψ) := by
          rw [Matrix.mul_assoc _ (Cᴴ ⊗ₖ _), hk]; simp only [Matrix.mul_assoc]
      _ = (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            padA2 ψ) * onUL (balanceWith sort rU Ll) := by
          rw [padA2_onUL ψ _ _ hψ]; simp only [Matrix.mul_assoc]
      _ = (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * padA2 ψ * onMU BMU * onUL (balanceWith sort rU Ll) := by
          rw [padA2_onMU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [padA2_adjoint_mul]
  have hPML : padA3 (Ht := Ht) Y * srcML (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) =
      onMU (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * padA3 Y :=
    padA3_srcML_kron Y Pm 1 1 (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
      Matrix.one_mul])
  have hBML : padA3 (Ht := Ht) Y * srcML (balanceWith sort rM Ll) = onMU BMU * padA3 Y := by
    simp only [BMU, balanceWith, srcML_sum, srcML_smul, onMU_sum, onMU_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [padA3_srcML_kron Y _ _ _ (hYl _)]
  have hcomm : (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * BMU = BMU * (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) :=
    balanceWith_commute_left hPm
  have hidem : BMU * BMU = BMU := balanceWith_idem hrM hlU
  have e1 : (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGen C ψ φ Y *
      (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ =
      ((padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        padA2 ψ) * padA3 (Mt := Mt) (Ht := Ht) Y * (padA4 (Ut := Ut) (Ht := Ht) φ * (padA4 φ)ᴴ) := by
    unfold padGen; simp only [Matrix.mul_assoc]
  rw [e1, h1, padA4_mul_adjoint]
  have e2 : onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) BMU *
      onUL (Mt := Mt) (Ht := Ht) (balanceWith sort rU Ll) * padA3 (Mt := Mt) (Ht := Ht) Y *
      srcML (Ut := Ut) (Ht := Ht) (φ * φᴴ) =
      onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) BMU *
      ((padA3 (Mt := Mt) (Ht := Ht) Y * srcML (Ut := Ut) (Ht := Ht) (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ))) *
        srcML (Ut := Ut) (Ht := Ht) (balanceWith sort rM Ll)) := by
    rw [Matrix.mul_assoc _ (onUL _), onUL_padA3_of _ _ hYt, hφ, ← srcML_mul]
    simp only [Matrix.mul_assoc]
  rw [e2, hPML]
  simp only [Matrix.mul_assoc]
  rw [hBML, ← Matrix.mul_assoc (onMU (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ))) (onMU BMU), onMU_mul,
    ← Matrix.mul_assoc (onMU BMU), onMU_mul, ← Matrix.mul_assoc BMU, ← hcomm, Matrix.mul_assoc, hidem]

/-- **The weighted left inverse of the padding**: under the hypotheses of `unpadGen_padGen`, tracing out the
legs against `W_M` and `W_H` gives `unpadGenW (padGen Y) = (A_U ⊗ B_L) Y`, where
`A_U = ∂_M[(W_M ⊗ 1)(P ⊗ 1) bal(r_M, l_U)]` and `B_L = ∂^H[ψ^* ψ (1 ⊗ W_H)]`. -/
theorem unpadGenW_padGen (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ)
    (rM : (F.Tup sort → ℂ) → Matrix Mt Mt ℂ) (lU rU : (F.Tup sort → ℂ) → Matrix Ut Ut ℂ)
    (Ll : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ) (lH : (F.Tup sort → ℂ) → Matrix Ht Ht ℂ)
    (hrM : IsRightActionOf sort rM) (hlU : IsLeftActionOf sort lU) (hPm : ∀ η, Pm * rM η = rM η * Pm)
    (hGram : Cᴴ * C = (balanceWith sort rM lU ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc Mt Ut Ht)
        (Equiv.prodAssoc Mt Ut Ht)))
    (hψ : ((balanceWith sort rU lH ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc Ut Ht Xo).symm
        (Equiv.prodAssoc Ut Ht Xo).symm) * ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * ((balanceWith sort rU Ll ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
        (Equiv.prodAssoc Ut Lt Ht).symm (Equiv.prodAssoc Ut Lt Ht).symm))
    (hφ : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * balanceWith sort rM Ll)
    (hYl : ∀ η, Y * (Ll η ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (lU η ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y)
    (hYt : balanceWith sort rU Ll * Y = Y) (Wm : Matrix Mt Mt ℂ) (Wh : Matrix Ht Ht ℂ)
    (Au : Matrix Ut Ut ℂ) (Bl : Matrix Lt Lt ℂ)
    (htrM : ptrL ((Wm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * balanceWith sort rM lU)) = Au)
    (htrH : ptrR (ψᴴ * ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Wh)) = Bl) :
    unpadGenW C ψ φ Wm Wh (padGen C ψ φ Y) = (Au ⊗ₖ Bl) * Y := by
  unfold unpadGenW
  rw [unpadGen_inner_padGen sort C ψ φ Y Pm rM lU rU Ll lH hrM hlU hPm hGram hψ hφ hYl hYt,
    ptrW_onLH_onMU_padA3, htrM, htrH]

/-- **The left inverse of the padding with legs cut by `p`**: tracing out the legs `P' = P r(p)` of `M` and
`Q' = Q l(p)` of `H` gives `unpadGenW (padGen Y) = (m l(p) ⊗ m' r(p)) Y`, where `m`, `m'` are the constants of
the uncut legs, `ψ^* ψ = bal(r_L, l_H)(1 ⊗ Q)`, and `P`, `Q` are idempotents commuting with the actions. -/
theorem unpadGenW_padGen_cut (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ)
    (rM : (F.Tup sort → ℂ) → Matrix Mt Mt ℂ) (lU rU : (F.Tup sort → ℂ) → Matrix Ut Ut ℂ)
    (Ll : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ) (lH : (F.Tup sort → ℂ) → Matrix Ht Ht ℂ)
    (hrM : IsRightActionOf sort rM) (hlU : IsLeftActionOf sort lU) (hPm : ∀ η, Pm * rM η = rM η * Pm)
    (hGram : Cᴴ * C = (balanceWith sort rM lU ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc Mt Ut Ht)
        (Equiv.prodAssoc Mt Ut Ht)))
    (hψ : ((balanceWith sort rU lH ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc Ut Ht Xo).symm
        (Equiv.prodAssoc Ut Ht Xo).symm) * ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * ((balanceWith sort rU Ll ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
        (Equiv.prodAssoc Ut Lt Ht).symm (Equiv.prodAssoc Ut Lt Ht).symm))
    (hφ : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * balanceWith sort rM Ll)
    (hYl : ∀ η, Y * (Ll η ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (lU η ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y)
    (hYt : balanceWith sort rU Ll * Y = Y) (m m' : ℂ)
    (htrM : ptrL ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * balanceWith sort rM lU) = m • 1)
    (htrH : ptrR (ψᴴ * ψ) = m' • 1)
    (rL : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ) (Qh : Matrix Ht Ht ℂ)
    (hψs : ψᴴ * ψ = balanceWith sort rL lH * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Qh))
    (hrL : IsRightActionOf sort rL) (hlH : IsLeftActionOf sort lH) (hPi : Pm * Pm = Pm)
    (hQi : Qh * Qh = Qh) (hQl : ∀ η, Qh * lH η = lH η * Qh) (p : F.Tup sort → ℂ) :
    unpadGenW C ψ φ (Pm * rM p) (Qh * lH p) (padGen C ψ φ Y) = ((m • lU p) ⊗ₖ (m' • rL p)) * Y := by
  refine unpadGenW_padGen sort C ψ φ Y Pm rM lU rU Ll lH hrM hlU hPm hGram hψ hφ hYl hYt _ _ _ _ ?_ ?_
  · -- the leg `M`: `∂_M[(P r(p) ⊗ 1)(P ⊗ 1) bal] = ∂_M[(P ⊗ 1) bal (r(p) ⊗ 1)] = ∂_M[(P ⊗ 1) bal] l(p)`
    set BMU := balanceWith sort rM lU
    have hk : ((Pm * rM p) ⊗ₖ (1 : Matrix Ut Ut ℂ)) * ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * BMU) =
        (rM p ⊗ₖ (1 : Matrix Ut Ut ℂ)) * ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * BMU) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, ← hPm p,
        ← Matrix.mul_assoc, hPi, hPm p, ← Matrix.mul_one (1 : Matrix Ut Ut ℂ), Matrix.mul_kronecker_mul,
        Matrix.mul_assoc]
      simp only [Matrix.mul_one]
    rw [hk, ptrL_kron_one_mul_gen, Matrix.mul_assoc, balanceWith_balance hrM hlU, ← Matrix.mul_assoc,
      ptrL_mul_one_kron_gen, htrM, Matrix.smul_mul, Matrix.one_mul]
  · -- the leg `H`: `∂^H[bal (1 ⊗ Q)(1 ⊗ Q l(p))] = ∂^H[bal (r(p) ⊗ 1)(1 ⊗ Q)] = ∂^H[ψ^* ψ] r(p)`
    have hk : ψᴴ * ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ (Qh * lH p)) =
        balanceWith sort rL lH * (rL p ⊗ₖ (1 : Matrix Ht Ht ℂ)) * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Qh) := by
      rw [hψs, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc Qh, hQi,
        balanceWith_balance hrL hlH, hQl p, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hc : (rL p ⊗ₖ (1 : Matrix Ht Ht ℂ)) * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Qh) =
        ((1 : Matrix Lt Lt ℂ) ⊗ₖ Qh) * (rL p ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul]
    rw [hk, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ← hψs, ptrR_mul_kron_one_gen, htrH, Matrix.smul_mul,
      Matrix.one_mul]

end Main

end Generic

section Lift

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **The padding of a map of a lift, unpadded with the legs cut by `p`**: for a map `L ⊗ U → U ⊗ L` that
carries the left action of the lift to that of `𝒩 ⊗ T` and is fixed by the product over `𝒩`, tracing out
the legs `M r(p)` and `H l(p)` gives `(m l(p) ⊗ m' r(p)) Y`, at a place whose legs have the traces `m`, `m'`
against the actions of the basis. -/
theorem liftMap_unpadCut (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T : List Bool) {Y : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hYl : ∀ η, Y * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y)
    (hYt : balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Y = Y) (p : F.Tup sort → ℂ) :
    unpadGenW (padConc K sort T) Λ.ψ Λ.φ (legMs (q := q) sort pc * adjRight F sort (K.strCarrier [true]) p)
        (legHs K sort pc * adjLeft (Y := strType q [false]) F sort p)
        (padGen (padConc K sort T) Λ.ψ Λ.φ Y) =
      ((m • adjLeft (Y := strType q T) F sort p) ⊗ₖ (m' • Λ.bim.r p)) * Y :=
  unpadGenW_padGen_cut sort (padConc K sort T) Λ.ψ Λ.φ Y (legMs sort pc)
    (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort)
    (adjRight F sort (K.strCarrier T)) Λ.bim.l (adjLeft (Y := strType q [false]) F sort)
    (isRightActionOf_adjRight _) (isLeftActionOf_adjLeft (sort := sort))
    (fun η => adjLeft_adjRight_comm F sort _ pc η) (padConc_gram K sort T) (lift_psi_balance Λ T)
    Λ.φ_range hYl hYt m m' (ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) m hM)
    (by rw [Λ.ψ_source]; exact ptrR_balance sort _ _ Λ.bim.isRightActionOf m' hH)
    Λ.bim.r (legHs K sort pc) Λ.ψ_source Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))
    hMi hHi (fun η => (adjLeft_adjRight_comm F sort _ η pc).symm) p

/-- **Padding is faithful on the `p`-cut part**: two maps of a lift with the same padding agree after the cut
`l(p) ⊗ r(p)`, when `m m' ≠ 0`. -/
theorem liftMap_cut_eq_of_padGen (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T : List Bool) {Y Y' : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hYl : ∀ η, Y * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y)
    (hY'l : ∀ η, Y' * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y')
    (hYt : balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Y = Y)
    (hY't : balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Y' = Y')
    (hpad : padGen (padConc K sort T) Λ.ψ Λ.φ Y = padGen (padConc K sort T) Λ.ψ Λ.φ Y')
    (p : F.Tup sort → ℂ) :
    (adjLeft (Y := strType q T) F sort p ⊗ₖ Λ.bim.r p) * Y =
      (adjLeft (Y := strType q T) F sort p ⊗ₖ Λ.bim.r p) * Y' := by
  have h := liftMap_unpadCut Λ m m' hM hH hMi hHi T hYl hYt p
  rw [hpad, liftMap_unpadCut Λ m m' hM hH hMi hHi T hY'l hY't p, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, Matrix.smul_mul, Matrix.smul_mul] at h
  have := congrArg (fun A => (m * m')⁻¹ • A) h
  simp only [smul_smul, inv_mul_cancel₀ hmm, one_smul] at this
  exact this.symm

/-- **The cut at both ends of the string**: for a map that carries the right action of `𝒩 ⊗ T` to that of
the lift, `(l(p) ⊗ r(p)) Y = (l(p) ⊗ 1) Y (1 ⊗ r(p))`, the map cut by `l(p)` at the target and by `r(p)` at
the source of `T`. -/
theorem liftMap_cut_both_ends (Λ : LiftAt K sort pc Xo cX) (T : List Bool)
    {Y : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hYr : ∀ η, Y * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier T) η) =
      ((1 : Matrix (F.Tup sort × strType q T) _ ℂ) ⊗ₖ Λ.bim.r η) * Y) (p : F.Tup sort → ℂ) :
    (adjLeft (Y := strType q T) F sort p ⊗ₖ Λ.bim.r p) * Y =
      (adjLeft (Y := strType q T) F sort p ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sort (K.strCarrier T) p) := by
  rw [Matrix.mul_assoc, hYr p, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end Lift

end SymPlGH.Paper.Section15Steps
