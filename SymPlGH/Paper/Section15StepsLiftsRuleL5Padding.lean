module

public import SymPlGH.Paper.Section15StepsLiftsRulesPadding

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L5): the padding of a map between two strings is faithful

For two strings `U`, `U'` with lists adjoined and a map `Y : L ⊗ U → U' ⊗ L`, the padding
`padGenR Y = (C' ⊗ 1)(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)` is defined as for a passage (`padGen`, the case `U = U'`),
and it is undone by the partial trace over the two legs (`unpadGenR_padGenR`). With the naturality of the padding
in the strings this gives the padded form of the anchor rule (15.anchor):

* `padGenR`, `unpadGenR`, `unpadGenR_padGenR`: the padding of a map between two strings and its left inverse.
* `liftMap_eq_of_padGenR`: two maps `L ⊗ U → U' ⊗ L` carrying the left actions and fixed by the product over `𝒩`
  that have the same padding agree, at a place.
* `padStringMap`, `padConc_padStringMap`: the padding `f⁺ = C' (M ⊗ f ⊗ H) C^*` of a map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that commutes with
  the two actions, and `C' (M ⊗ f ⊗ H) = f⁺ C (M ⊗ 1 ⊗ H)`.
* `liftPassage_anchor_of_padded`: **if the passages of `X` through the padded strings carry `f⁺`, then
  `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`**; `liftPassage_anchor_adjoint`: then the same holds for `f^*`.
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

variable {Mt Ut Ut' Lt Ht Xo Tp Tp' : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ut'] [DecidableEq Ut'] [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo] [Fintype Tp] [DecidableEq Tp] [Fintype Tp'] [DecidableEq Tp']

/-- `1 ⊗ Y ⊗ 1 : M L U H → M U' L H`, for a map `Y : L ⊗ U → U' ⊗ L` between two strings. -/
def padA3R (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ) :
    Matrix (Mt × (Ut' × (Lt × Ht))) (((Mt × Lt) × Ut) × Ht) ℂ :=
  (((1 : Matrix Mt Mt ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
    ((Equiv.prodCongr (Equiv.refl Mt) (Equiv.prodAssoc Ut' Lt Ht)).symm.trans
      (Equiv.prodAssoc Mt (Ut' × Lt) Ht).symm)
    (Equiv.prodCongr (Equiv.prodAssoc Mt Lt Ut) (Equiv.refl Ht))

/-- **The padding of a map between two strings**: `(C' ⊗ 1)(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)`. -/
def padGenR (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ) :
    Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ :=
  (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 (Mt := Mt) (Ut := Ut') ψ * padA3R (Mt := Mt) (Ht := Ht) Y *
    padA4 (Ut := Ut) (Ht := Ht) φ

theorem padGenR_eq_padGen (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padGenR C ψ φ Y = padGen C ψ φ Y := rfl

theorem padGenR_sub (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y Y' : Matrix (Ut' × Lt) (Lt × Ut) ℂ) :
    padGenR C ψ φ (Y - Y') = padGenR C ψ φ Y - padGenR C ψ φ Y' := by
  have h1 : ((1 : Matrix Mt Mt ℂ) ⊗ₖ (Y - Y')) ⊗ₖ (1 : Matrix Ht Ht ℂ) =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix Ht Ht ℂ) - ((1 : Matrix Mt Mt ℂ) ⊗ₖ Y') ⊗ₖ (1 : Matrix Ht Ht ℂ) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [mul_sub, sub_mul]
  unfold padGenR padA3R
  simp only [h1, Matrix.submatrix_sub, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]

/-- If `B Y = Y`, then `B` beside the other wires fixes `1 ⊗ Y ⊗ 1`. -/
theorem onUL_padA3R_of (Bl : Matrix (Ut' × Lt) (Ut' × Lt) ℂ) (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ)
    (hY : Bl * Y = Y) : onUL (Mt := Mt) (Ht := Ht) Bl * padA3R Y = padA3R Y := by
  ext ⟨a, u, l, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  have e := congrFun (congrFun hY (u, l)) (l', u')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [padA3R, onUL, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply,
    Equiv.refl_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases ha : a = a' <;> by_cases hh : h = h' <;> simp [ha, hh, e]

/-- A map `A ⊗ B` of `M L` passes `1 ⊗ Y ⊗ 1` as `A ⊗ B'` of `M U'` when `Y (B ⊗ 1) = (B' ⊗ 1) Y`. -/
theorem padA3R_srcML_kron (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ) (A : Matrix Mt Mt ℂ) (B : Matrix Lt Lt ℂ)
    (B' : Matrix Ut' Ut' ℂ) (hY : Y * (B ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (B' ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y) :
    padA3R (Ht := Ht) Y * srcML (A ⊗ₖ B) = onMU (A ⊗ₖ B') * padA3R Y := by
  ext ⟨a, u, l, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  have e := congrFun (congrFun hY (u, l)) (l', u')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  simp only [padA3R, onMU, srcML, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hh : h = h'
  · subst hh
    simp only [ite_true]
    calc ∑ x, Y (u, l) (x, u') * (A a a' * B x l') = A a a' * ∑ x, Y (u, l) (x, u') * B x l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hh]

/-- The entries of `onLH B (onMU A) (1 ⊗ Y ⊗ 1)`. -/
theorem onLH_onMU_padA3R_apply (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (A : Matrix (Mt × Ut') (Mt × Ut') ℂ)
    (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ) (a : Mt) (u : Ut') (l : Lt) (h : Ht) (a' : Mt) (l' : Lt) (u' : Ut)
    (h' : Ht) :
    (onLH (Mt := Mt) (Ut := Ut') B * onMU (Lt := Lt) (Ht := Ht) A * padA3R (Mt := Mt) (Ht := Ht) Y)
        (a, (u, (l, h))) (((a', l'), u'), h') =
      ∑ u₂, ∑ l₁, B (l, h) (l₁, h') * A (a, u) (a', u₂) * Y (u₂, l₁) (l', u') := by
  simp only [padA3R, onMU, onLH, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- **Tracing out the two legs**, for a map between two strings. -/
theorem ptr_onLH_onMU_padA3R (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (A : Matrix (Mt × Ut') (Mt × Ut') ℂ)
    (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ) (m m' : ℂ) (hA : ptrL A = m • 1) (hB : ptrR B = m' • 1) :
    (Matrix.of fun (i : Ut' × Lt) (j : Lt × Ut) => ∑ a : Mt, ∑ h : Ht,
      (onLH (Mt := Mt) (Ut := Ut') B * onMU (Lt := Lt) (Ht := Ht) A * padA3R (Mt := Mt) (Ht := Ht) Y)
        (a, (i.1, (i.2, h))) (((a, j.1), j.2), h)) = (m * m') • Y := by
  ext ⟨u, l⟩ ⟨l', u'⟩
  simp only [Matrix.of_apply, onLH_onMU_padA3R_apply]
  have eA : ∀ u₂, ∑ a, A (a, u) (a, u₂) = m * (if u = u₂ then 1 else 0) := fun u₂ => by
    have := congrFun (congrFun hA u) u₂
    simpa [ptrL, Matrix.one_apply] using this
  have eB : ∀ l₁, ∑ h, B (l, h) (l₁, h) = m' * (if l = l₁ then 1 else 0) := fun l₁ => by
    have := congrFun (congrFun hB l) l₁
    simpa [ptrR, Matrix.one_apply] using this
  calc ∑ a, ∑ h, ∑ u₂, ∑ l₁, B (l, h) (l₁, h) * A (a, u) (a, u₂) * Y (u₂, l₁) (l', u')
      = ∑ u₂, ∑ l₁, ∑ h, ∑ a, B (l, h) (l₁, h) * A (a, u) (a, u₂) * Y (u₂, l₁) (l', u') := sum_perm4_legs _
    _ = ∑ u₂, ∑ l₁, (∑ h, B (l, h) (l₁, h)) * (∑ a, A (a, u) (a, u₂)) * Y (u₂, l₁) (l', u') := by
        refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ u₂, ∑ l₁, (m' * (if l = l₁ then 1 else 0)) * (m * (if u = u₂ then 1 else 0)) *
          Y (u₂, l₁) (l', u') :=
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun l₁ _ => by rw [eA, eB]
    _ = (m * m') * Y (u, l) (l', u') := by
        rw [Finset.sum_eq_single u (fun b _ hb => Finset.sum_eq_zero fun l₁ _ => by simp [Ne.symm hb]) (by simp)]
        rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp only [if_true]
        ring

/-- **The left inverse of the padding of a map between two strings.** -/
def unpadGenR (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Z : Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ) :
    Matrix (Ut' × Lt) (Lt × Ut) ℂ :=
  Matrix.of fun i j => ∑ a : Mt, ∑ h : Ht,
    ((padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Z * (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ)
      (a, (i.1, (i.2, h))) (((a, j.1), j.2), h)

section Main

variable {F : SymPlGH.Evaluation.Frames.CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The padding of a map between two strings is undone by `unpadGenR`**: `unpadGenR (padGenR Y) = m m' Y` for a
map `Y : U' ⊗ L ← L ⊗ U` that carries the left action on `L` to that on `U'` and is fixed by the product over `𝒩`
of `U'` and `L`. -/
theorem unpadGenR_padGenR (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut' × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ)
    (rM : (F.Tup sort → ℂ) → Matrix Mt Mt ℂ) (lU rU : (F.Tup sort → ℂ) → Matrix Ut' Ut' ℂ)
    (Ll : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ) (lH : (F.Tup sort → ℂ) → Matrix Ht Ht ℂ)
    (hrM : IsRightActionOf sort rM) (hlU : IsLeftActionOf sort lU) (hPm : ∀ η, Pm * rM η = rM η * Pm)
    (hGram : Cᴴ * C = (balanceWith sort rM lU ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc Mt Ut' Ht)
        (Equiv.prodAssoc Mt Ut' Ht)))
    (hψ : ((balanceWith sort rU lH ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc Ut' Ht Xo).symm
        (Equiv.prodAssoc Ut' Ht Xo).symm) * ((1 : Matrix Ut' Ut' ℂ) ⊗ₖ ψ) =
      ((1 : Matrix Ut' Ut' ℂ) ⊗ₖ ψ) * ((balanceWith sort rU Ll ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
        (Equiv.prodAssoc Ut' Lt Ht).symm (Equiv.prodAssoc Ut' Lt Ht).symm))
    (hφ : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * balanceWith sort rM Ll)
    (hYl : ∀ η, Y * (Ll η ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (lU η ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y)
    (hYt : balanceWith sort rU Ll * Y = Y) (m m' : ℂ)
    (htrM : ptrL ((Pm ⊗ₖ (1 : Matrix Ut' Ut' ℂ)) * balanceWith sort rM lU) = m • 1)
    (htrH : ptrR (ψᴴ * ψ) = m' • 1) :
    unpadGenR C ψ φ (padGenR C ψ φ Y) = (m * m') • Y := by
  set BMU := balanceWith sort rM lU
  have h1 : (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      padA2 ψ = onLH (ψᴴ * ψ) * onMU BMU * onUL (balanceWith sort rU Ll) := by
    have hk : (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
        ((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          ((((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix
            (Equiv.prodAssoc Mt Ut' Ht) (Equiv.prodAssoc Mt Ut' Ht)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hGram, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 ψ
        = (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * ((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            (((((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix
              (Equiv.prodAssoc Mt Ut' Ht) (Equiv.prodAssoc Mt Ut' Ht)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 ψ) := by
          rw [Matrix.mul_assoc _ (Cᴴ ⊗ₖ _), hk]; simp only [Matrix.mul_assoc]
      _ = (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            padA2 ψ) * onUL (balanceWith sort rU Ll) := by
          rw [padA2_onUL ψ _ _ hψ]; simp only [Matrix.mul_assoc]
      _ = (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * padA2 ψ * onMU BMU * onUL (balanceWith sort rU Ll) := by
          rw [padA2_onMU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [padA2_adjoint_mul]
  have hPML : padA3R (Ht := Ht) Y * srcML (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) =
      onMU (Pm ⊗ₖ (1 : Matrix Ut' Ut' ℂ)) * padA3R Y :=
    padA3R_srcML_kron Y Pm 1 1 (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
      Matrix.one_mul])
  have hBML : padA3R (Ht := Ht) Y * srcML (balanceWith sort rM Ll) = onMU BMU * padA3R Y := by
    simp only [BMU, balanceWith, srcML_sum, srcML_smul, onMU_sum, onMU_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [padA3R_srcML_kron Y _ _ _ (hYl _)]
  have hcomm : (Pm ⊗ₖ (1 : Matrix Ut' Ut' ℂ)) * BMU = BMU * (Pm ⊗ₖ (1 : Matrix Ut' Ut' ℂ)) :=
    balanceWith_commute_left hPm
  have hidem : BMU * BMU = BMU := balanceWith_idem hrM hlU
  have hW : (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGenR C ψ φ Y *
      (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ =
      onLH (Mt := Mt) (Ut := Ut') (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) ((Pm ⊗ₖ (1 : Matrix Ut' Ut' ℂ)) * BMU) *
        padA3R (Mt := Mt) (Ht := Ht) Y := by
    have e1 : (padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGenR C ψ φ Y *
        (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ =
        ((padA2 (Mt := Mt) (Ut := Ut') ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 ψ) * padA3R (Mt := Mt) (Ht := Ht) Y * (padA4 (Ut := Ut) (Ht := Ht) φ * (padA4 φ)ᴴ) := by
      unfold padGenR; simp only [Matrix.mul_assoc]
    rw [e1, h1, padA4_mul_adjoint]
    have e2 : onLH (Mt := Mt) (Ut := Ut') (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) BMU *
        onUL (Mt := Mt) (Ht := Ht) (balanceWith sort rU Ll) * padA3R (Mt := Mt) (Ht := Ht) Y *
        srcML (Ut := Ut) (Ht := Ht) (φ * φᴴ) =
        onLH (Mt := Mt) (Ut := Ut') (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) BMU *
        ((padA3R (Mt := Mt) (Ht := Ht) Y * srcML (Ut := Ut) (Ht := Ht) (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ))) *
          srcML (Ut := Ut) (Ht := Ht) (balanceWith sort rM Ll)) := by
      rw [Matrix.mul_assoc _ (onUL _), onUL_padA3R_of _ _ hYt, hφ, ← srcML_mul]
      simp only [Matrix.mul_assoc]
    rw [e2, hPML]
    simp only [Matrix.mul_assoc]
    rw [hBML, ← Matrix.mul_assoc (onMU (Pm ⊗ₖ (1 : Matrix Ut' Ut' ℂ))) (onMU BMU), onMU_mul,
      ← Matrix.mul_assoc (onMU BMU), onMU_mul, ← Matrix.mul_assoc BMU, ← hcomm, Matrix.mul_assoc, hidem]
  unfold unpadGenR
  rw [hW]
  exact ptr_onLH_onMU_padA3R _ _ Y m m' htrM htrH

end Main

/-! ### Naturality of the padding in the two strings -/

theorem padA3R_mul_right (Y : Matrix (Ut' × Lt) (Lt × Ut') ℂ) (f : Matrix Ut' Ut ℂ) :
    padA3R (Mt := Mt) (Ht := Ht) (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ f)) =
      padA3 (Mt := Mt) (Ht := Ht) Y * (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3R, padA3, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]

theorem padA3R_mul_left (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (f : Matrix Ut' Ut ℂ) :
    padA3R (Mt := Mt) (Ht := Ht) ((f ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y) =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) * padA3 (Mt := Mt) (Ht := Ht) Y := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3R, padA3, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]

theorem kronF_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (f : Matrix Ut' Ut ℂ) :
    (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ)) * padA4 (Ut := Ut) (Ht := Ht) φ =
      padA4 (Ut := Ut') (Ht := Ht) φ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA2_kronF (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (f : Matrix Ut' Ut ℂ) :
    padA2 (Mt := Mt) (Ut := Ut') ψ * ((1 : Matrix Mt Mt ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) =
      ((((1 : Matrix Mt Mt ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        padA2 (Mt := Mt) (Ut := Ut) ψ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨u', ⟨l', h'⟩⟩⟩
  simp only [padA2, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

/-- **A map between the strings applied before `Y` passes to the source of the padding.** -/
theorem padGenR_mul_right (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut' × Lt) (Lt × Ut') ℂ) (f : Matrix Ut' Ut ℂ) :
    padGenR C ψ φ (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ f)) =
      padGen C ψ φ Y * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  unfold padGenR padGen
  rw [padA3R_mul_right]
  simp only [Matrix.mul_assoc]
  rw [kronF_padA4]

/-- **A map between the strings applied after `Y` passes to the concatenation.** -/
theorem padGenR_mul_left (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (f : Matrix Ut' Ut ℂ) :
    padGenR C ψ φ ((f ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y) =
      padGen (C * (((1 : Matrix Mt Mt ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ))) ψ φ Y := by
  unfold padGenR padGen
  rw [padA3R_mul_left]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (padA2 ψ), padA2_kronF, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-! ### Balancing projections and maps between two wires -/

variable {F : SymPlGH.Evaluation.Frames.CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

/-- `B` passes every map of the first factor that carries its right action. -/
theorem balanceWith_map_left {X X' Z : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype Z] [DecidableEq Z] {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {rX' : (F.Tup sort → ℂ) → Matrix X' X' ℂ}
    {lZ : (F.Tup sort → ℂ) → Matrix Z Z ℂ} {A : Matrix X' X ℂ} (hA : ∀ η, A * rX η = rX' η * A) :
    (A ⊗ₖ (1 : Matrix Z Z ℂ)) * balanceWith sort rX lZ = balanceWith sort rX' lZ * (A ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

/-- `B` passes every map of the second factor that carries its left action. -/
theorem balanceWith_map_right {X Z Z' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype Z'] [DecidableEq Z'] {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {lZ : (F.Tup sort → ℂ) → Matrix Z Z ℂ}
    {lZ' : (F.Tup sort → ℂ) → Matrix Z' Z' ℂ} {A : Matrix Z' Z ℂ} (hA : ∀ η, A * lZ η = lZ' η * A) :
    ((1 : Matrix X X ℂ) ⊗ₖ A) * balanceWith sort rX lZ = balanceWith sort rX lZ' * ((1 : Matrix X X ℂ) ⊗ₖ A) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

end Generic

section Lift

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **Padding is faithful on the maps of a lift between two strings**: two maps `L ⊗ U → U' ⊗ L` that carry the
left action of the lift to that of `𝒩 ⊗ T'`, are fixed by the product over `𝒩` and have the same padding agree. -/
theorem liftMap_eq_of_padGenR (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (T T' : List Bool) {Y Y' : Matrix ((F.Tup sort × strType q T') × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hYl : ∀ η, Y * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y)
    (hY'l : ∀ η, Y' * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y')
    (hYt : balanceWith sort (adjRight F sort (K.strCarrier T')) Λ.bim.l * Y = Y)
    (hY't : balanceWith sort (adjRight F sort (K.strCarrier T')) Λ.bim.l * Y' = Y')
    (hpad : padGenR (padConc K sort T') Λ.ψ Λ.φ Y = padGenR (padConc K sort T') Λ.ψ Λ.φ Y') : Y = Y' := by
  have hpad0 : padGenR (padConc K sort T') Λ.ψ Λ.φ (Y - Y') = 0 := by
    rw [padGenR_sub, hpad, sub_self]
  have key := unpadGenR_padGenR sort (padConc K sort T') Λ.ψ Λ.φ (Y - Y') (legMs sort pc)
    (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T') F sort)
    (adjRight F sort (K.strCarrier T')) Λ.bim.l (adjLeft (Y := strType q [false]) F sort)
    (isRightActionOf_adjRight _) (isLeftActionOf_adjLeft (sort := sort))
    (fun η => adjLeft_adjRight_comm F sort _ pc η) (padConc_gram K sort T') (lift_psi_balance Λ T')
    Λ.φ_range
    (fun η => by simp only [Matrix.sub_mul, Matrix.mul_sub, hYl η, hY'l η])
    (by rw [Matrix.mul_sub, hYt, hY't])
    m m' (ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) m hM)
    (by rw [Λ.ψ_source]; exact ptrR_balance sort _ _ Λ.bim.isRightActionOf m' hH)
  rw [hpad0] at key
  have h0 : unpadGenR (padConc K sort T') Λ.ψ Λ.φ
      (0 : Matrix ((F.Tup sort × strType q (padded T')) × Xo)
        (Xo × (((F.Tup sort × strType q [true]) × (F.Tup sort × strType q T)) × (F.Tup sort × strType q [false])))
        ℂ) = 0 := by
    ext i j
    simp [unpadGenR]
  rw [h0] at key
  have hz : Y - Y' = 0 := by
    have := congrArg (fun A => (m * m')⁻¹ • A) key
    simp only [smul_zero, smul_smul, inv_mul_cancel₀ hmm, one_smul] at this
    exact this.symm
  exact sub_eq_zero.mp hz

/-- **The padding `f⁺ = C' (M ⊗ f ⊗ H) C^*`** of a map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'`. -/
def padStringMap (T T' : List Bool) (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ) :
    Matrix (F.Tup sort × strType q (padded T')) (F.Tup sort × strType q (padded T)) ℂ :=
  padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * (padConc K sort T)ᴴ

/-- **`(M ⊗ f ⊗ H)` carries the product over `𝒩` of the padding of `T` to that of `T'`**, for a map `f` that commutes
with the two actions. -/
theorem legsMap_gram (T T' : List Bool) (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hfl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hfr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f) :
    ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * ((padConc K sort T)ᴴ * padConc K sort T) =
      ((padConc K sort T')ᴴ * padConc K sort T') * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) := by
  set W := (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc with hW
  set b1 := fun (S : List Bool) => balanceWith sort (adjRight F sort (K.strCarrier [true]))
    (adjLeft (Y := strType q S) F sort)
  set b2 := fun (S : List Bool) => balanceWith sort (adjRight F sort (K.strCarrier S))
    (adjLeft (Y := strType q [false]) F sort)
  have h1 : W * (b1 T ⊗ₖ (1 : Matrix (F.Tup sort × strType q [false]) _ ℂ)) =
      (b1 T' ⊗ₖ (1 : Matrix (F.Tup sort × strType q [false]) _ ℂ)) * W := by
    have hl := balanceWith_commute_left (sort := sort) (rX := adjRight F sort (K.strCarrier [true]))
      (lX' := adjLeft (Y := strType q T') F sort)
      (A := legMs (q := q) sort pc) (fun η => adjLeft_adjRight_comm F sort (K.strCarrier [true]) pc η)
    have hr := balanceWith_map_right (sort := sort) (rX := adjRight F sort (K.strCarrier [true]))
      (lZ := adjLeft (Y := strType q T) F sort) (lZ' := adjLeft (Y := strType q T') F sort) (A := f) hfl
    have hk : legMs (q := q) sort pc ⊗ₖ f =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T') _ ℂ)) *
          ((1 : Matrix (F.Tup sort × strType q [true]) _ ℂ) ⊗ₖ f) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hc : (legMs (q := q) sort pc ⊗ₖ f) * b1 T = b1 T' * (legMs (q := q) sort pc ⊗ₖ f) := by
      simp only [b1]
      rw [hk, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
    rw [hW, ← mul_kronecker_mul, ← mul_kronecker_mul, hc, Matrix.mul_one, Matrix.one_mul]
  have hWeq : ∀ (A : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ)
      (B : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
      (Cm : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ),
      (A ⊗ₖ B) ⊗ₖ Cm = (A ⊗ₖ (B ⊗ₖ Cm)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    intro A B Cm
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [kroneckerMap_apply, mul_assoc]
  have h2 : W * (((1 : Matrix (F.Tup sort × strType q [true]) _ ℂ) ⊗ₖ b2 T).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)) = (((1 : Matrix (F.Tup sort × strType q [true]) _ ℂ) ⊗ₖ b2 T').submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * W := by
    have hl := balanceWith_map_left (sort := sort) (lZ := adjLeft (Y := strType q [false]) F sort)
      (rX := adjRight F sort (K.strCarrier T)) (rX' := adjRight F sort (K.strCarrier T')) (A := f) hfr
    have hr' := balanceWith_commute_right (sort := sort) (rX := adjRight F sort (K.strCarrier T))
      (A := legHs K sort pc) (fun η => (adjLeft_adjRight_comm F sort _ η pc).symm)
    have hk : f ⊗ₖ legHs K sort pc = (f ⊗ₖ (1 : Matrix (F.Tup sort × strType q [false]) _ ℂ)) *
        ((1 : Matrix (F.Tup sort × strType q T) _ ℂ) ⊗ₖ legHs K sort pc) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hc : (f ⊗ₖ legHs K sort pc) * b2 T = b2 T' * (f ⊗ₖ legHs K sort pc) := by
      simp only [b2]
      rw [hk, Matrix.mul_assoc, hr', ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
    rw [hW, hWeq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hc, Matrix.mul_one, Matrix.one_mul]
  rw [padConc_gram, padConc_gram, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- **`C' (M ⊗ f ⊗ H) = f⁺ C (M ⊗ 1 ⊗ H)`** for a map `f` that commutes with the two actions, at a central place
whose legs are idempotent. -/
theorem padConc_padStringMap (T T' : List Bool) (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hfl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hfr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f)
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) =
      padStringMap (K := K) (pc := pc) T T' f * padConc K sort T *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
          legHs K sort pc) := by
  set W := (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc with hW
  have hB := legsMap_gram (K := K) (pc := pc) T T' f hfl hfr
  have hWP : W * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc) = W := by
    rw [hW, ← mul_kronecker_mul, ← mul_kronecker_mul, hMi, hHi, Matrix.mul_one]
  have hCC : padConc K sort T' * ((padConc K sort T')ᴴ * padConc K sort T') = padConc K sort T' := by
    rw [← Matrix.mul_assoc, padConc_coisometry, Matrix.one_mul]
  rw [padStringMap, ← hW]
  symm
  calc padConc K sort T' * W * (padConc K sort T)ᴴ * padConc K sort T *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc)
      = padConc K sort T' * (W * ((padConc K sort T)ᴴ * padConc K sort T)) *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc) := by
        simp only [Matrix.mul_assoc]
    _ = padConc K sort T' * W *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc) := by
        rw [hB, ← Matrix.mul_assoc (padConc K sort T'), hCC]
    _ = padConc K sort T' * W := by rw [Matrix.mul_assoc, hWP]

/-- **The padded form of the anchor rule gives the anchor rule** (L5, (15.anchor)): if `f : 𝒩 ⊗ T → 𝒩 ⊗ T'`
commutes with the two actions and the passages of `X` through the padded strings carry its padding
`f⁺ = C' (M ⊗ f ⊗ H) C^*`, then `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`. -/
theorem liftPassage_anchor_of_padded (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs (q := q) sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T T' : List Bool) {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    {Rm' : Matrix ((F.Tup sort × strType q T') × Λ.L) (Λ.L × (F.Tup sort × strType q T')) ℂ}
    (hR : IsLiftPassage Λ T Rm) (hR' : IsLiftPassage Λ T' Rm')
    (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hfl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hfr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f)
    (hrule : cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padStringMap (K := K) (pc := pc) T T' f) =
      (padStringMap (K := K) (pc := pc) T T' f ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX T) :
    Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := by
  obtain ⟨hφL, hφR, hψL, hψR⟩ := lift_legs Λ hMi hHi
  set Fp := padStringMap (K := K) (pc := pc) T T' f with hFp
  set Pl := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
    legHs K sort pc with hPl
  set Pl' := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T') ℂ)) ⊗ₖ
    legHs K sort pc with hPl'
  set W := ((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
    (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ) with hW
  have hPW : Pl' * W = (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc := by
    simp only [hPl', hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hWP : W * Pl = (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc := by
    simp only [hPl, hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hC := padConc_padStringMap (K := K) (pc := pc) T T' f hfl hfr hMi hHi
  have hsrc' := padGen_src_legs (padConc K sort T') Λ.ψ Λ.φ Rm' (legMs (q := q) sort pc) (legHs K sort pc) hφR hψR
  have hsrc := padGen_src_legs (padConc K sort T) Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφR hψR
  have hpad := isLiftPassage_padGen Λ hR
  have hpad' := isLiftPassage_padGen Λ hR'
  refine liftMap_eq_of_padGenR Λ m m' hmm hM hH T T' (fun η => ?_) (fun η => ?_) ?_ ?_ ?_
  · have hk : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f) * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
        (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T') _ ℂ)) * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f) := by
      simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, hk, ← Matrix.mul_assoc, hR'.2.2.1 η]
    exact Matrix.mul_assoc _ _ _
  · rw [Matrix.mul_assoc, hR.2.2.1 η]
    refine (Matrix.mul_assoc _ _ _).symm.trans ?_
    rw [← mul_kronecker_mul, hfl, mul_kronecker_mul]
    exact Matrix.mul_assoc _ _ _
  · rw [← Matrix.mul_assoc, isLiftPassage_target Λ hR']
  · have hb := balanceWith_map_left (sort := sort) (lZ := Λ.bim.l) hfr
    have ht := isLiftPassage_target Λ hR
    calc balanceWith sort (adjRight F sort (K.strCarrier T')) Λ.bim.l * ((f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm)
        = (f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Rm) := by
          rw [← Matrix.mul_assoc, ← hb, Matrix.mul_assoc]
      _ = (f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := by rw [ht]
  · calc padGenR (padConc K sort T') Λ.ψ Λ.φ (Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f))
        = padGen (padConc K sort T') Λ.ψ Λ.φ Rm' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl') *
            ((1 : Matrix Xo Xo ℂ) ⊗ₖ W) := by
          rw [padGenR_mul_right, hsrc']
      _ = cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ
            legHs K sort pc))) := by
          rw [Matrix.mul_assoc, oneKron_mul_oneKron_pad, hPW, hpad', Matrix.mul_assoc, oneKron_mul_oneKron_pad]
      _ = (Fp ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (padGen (padConc K sort T) Λ.ψ Λ.φ Rm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl)) := by
          rw [hC, ← oneKron_mul_oneKron_pad, ← oneKron_mul_oneKron_pad]
          simp only [← Matrix.mul_assoc]
          rw [hrule, hpad, ← Matrix.mul_assoc]
      _ = padGenR (padConc K sort T') Λ.ψ Λ.φ ((f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) := by
          rw [hsrc, padGenR_mul_left]
          conv_rhs => rw [← padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL,
            Matrix.mul_assoc, hWP, hC, Matrix.mul_assoc, padGen_mul_conc,
            padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL]

/-- **The anchor rule for the adjoint** (L5): a passage `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}` with `f` commuting with
the two actions gives `R_{X,T} (1 ⊗ f^*) = (f^* ⊗ 1) R_{X,T'}`. -/
theorem liftPassage_anchor_adjoint (Λ : LiftAt K sort pc Xo cX) (T T' : List Bool)
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    {Rm' : Matrix ((F.Tup sort × strType q T') × Λ.L) (Λ.L × (F.Tup sort × strType q T')) ℂ}
    (hR : IsLiftPassage Λ T Rm) (hR' : IsLiftPassage Λ T' Rm')
    (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hfl' : ∀ η, fᴴ * adjLeft F sort η = adjLeft F sort η * fᴴ)
    (hfr' : ∀ η, fᴴ * adjRight F sort (K.strCarrier T') η = adjRight F sort (K.strCarrier T) η * fᴴ)
    (h : Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) :
    Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ fᴴ) = (fᴴ ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm' := by
  have hadj : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ fᴴ) * Rm'ᴴ = Rmᴴ * (fᴴ ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) := by
    have e := congrArg conjTranspose h
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using e
  -- the source projection of `R_{X,T}` passes `1 ⊗ f^*`
  have hsrc : Rm * (balanceWith sort Λ.bim.r (adjLeft (Y := strType q T) F sort)) = Rm := by
    rw [← hR.1, ← Matrix.mul_assoc]
    have hP : (Rmᴴ * Rm) * (Rmᴴ * Rm) = Rmᴴ * Rm := by
      rw [hR.1]; exact balanceWith_idem Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))
    exact fixed_of_partialIsometry Rm hP
  have hbs := balanceWith_map_right (sort := sort) (rX := Λ.bim.r) (lZ := adjLeft (Y := strType q T') F sort)
    (lZ' := adjLeft (Y := strType q T) F sort) (A := fᴴ) hfl'
  have hbt := balanceWith_map_left (sort := sort) (lZ := Λ.bim.l) (A := fᴴ) hfr'
  have htT := isLiftPassage_target Λ hR'
  calc Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ fᴴ)
      = Rm * (balanceWith sort Λ.bim.r (adjLeft (Y := strType q T) F sort) * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ fᴴ)) := by
        rw [← Matrix.mul_assoc, hsrc]
    _ = Rm * (((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ fᴴ) * (Rm'ᴴ * Rm')) := by rw [← hbs, ← hR'.1]
    _ = (Rm * Rmᴴ) * ((fᴴ ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm') := by
        rw [← Matrix.mul_assoc ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ fᴴ), hadj]; simp only [Matrix.mul_assoc]
    _ = (fᴴ ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (balanceWith sort (adjRight F sort (K.strCarrier T')) Λ.bim.l * Rm') := by
        rw [hR.2.1, ← Matrix.mul_assoc, ← hbt, Matrix.mul_assoc]
    _ = (fᴴ ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm' := by rw [htT]

end Lift

end SymPlGH.Paper.Section15Steps
