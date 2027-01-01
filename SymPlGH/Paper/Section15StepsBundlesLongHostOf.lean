module

public import SymPlGH.Paper.Section15StepsBundlesLongHost

/-!
# Section 15.11, Lemma 15.56 (v): the projection of the lift over the longer lists, for any passing wire

The projection `Π'` of the lift over `𝒩' = 𝒩 ⊗ ℛ` is `J (Π ⊗ 1) J^*` for every wire whose passage through the host
over `𝒩'` is its passage over `𝒩` followed by a unitary passage `ρ` of the further lists through it, commuting with
the passages of `ℛ` and respecting the product of `ℛ` (`longHost_core_of`). The objects of grade zero are one case;
the strings of fine classes, passed by the further lists letter by letter, are another (`longHost_core_string`).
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Core

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ} (c : ℝ)

set_option maxHeartbeats 2000000 in
/-- **The projection of the lift over the longer lists, for any passing wire** (Lemma 15.56, (v)): if the passage `p'`
of a wire through the host over `𝒩'` is its passage `p` over `𝒩` followed by a unitary passage `ρ` of the further
lists through the wire, which commutes with the passages of `ℛ` and respects the product of `ℛ`, then
`J (Π ⊗ 1) J^* = Π'`. -/
theorem longHost_core_of (hpc : IsPlace M s pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (p : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ)
    (p' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ)
    (ρ : Matrix ((shoreFamily M).Tup t × Xo) (Xo × (shoreFamily M).Tup t) ℂ)
    (hS : PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))) p' p ρ)
    (uρ : ρᴴ * ρ = 1 ∧ ρ * ρᴴ = 1)
    (hbr : CommutesPass
      (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))))
      (successiveCarrierPassage (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))) ρᴴ) p)
    (hLaw : LeftProductLaw (successiveCarrierPassage ρᴴ
      (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) ((shoreFamily M).frameMul t)) :
    longEmbed (shoreFamily M) t (successiveCarrierPassage ρᴴ
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *
      (hostPiFull pc c p ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
      (longEmbed (shoreFamily M) t (successiveCarrierPassage ρᴴ
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ =
    hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c p' := by
  set Φt := longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΦt
  set ΦE := longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])) with hΦE
  set ΦN := successiveCarrierPassage ρᴴ Φt with hΦN
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set mR := (shoreFamily M).frameMul t with hmR
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  have uN := successiveCarrierPassage_unitary ρᴴ Φt (by rw [conjTranspose_conjTranspose]; exact uρ.2)
    (by rw [conjTranspose_conjTranspose]; exact uρ.1) ut.2 ut.1
  have uh := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
  have um := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  -- the naturality of the insertion followed by the passage of `X`
  have hnat := insPass_natural p (cupIns M s pc c) ρᴴ ΦE Φt
    hbr (cupIns_longStrPass M s t pc c hpc)
  have hK : ∀ (e : (shoreFamily M).Tup s × strType q (padded [])) (n₂ : Xo × ((shoreFamily M).Tup s × strType q [true]))
      (y r₁ : (shoreFamily M).Tup t) (n₁ : Xo × ((shoreFamily M).Tup s × strType q [true])),
      ∑ n₃, insPass p (cupIns M s pc c) (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) =
        ∑ e', ∑ n₄, ∑ k, ΦE (e, k) (r₁, e') * ΦN (n₂, y) (k, n₄) * insPass p (cupIns M s pc c) (e', n₄) n₁ := by
    intro e n₂ y r₁ n₁
    have := congrFun (congrFun hnat ((e, n₂), y)) (r₁, n₁)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul] at this
    simp only [Fintype.sum_prod_type, hΦN]
    rw [← this]
  have hcore := absJ_pi_absJ (H := (shoreFamily M).Tup s × strType q [false]) (capCon M s pc c)
    (insPass p (cupIns M s pc c)) ΦE ΦN mR (frameMul_frobeniusLaw_all (shoreFamily M) t)
    hLaw uN.1 hK
  have hC := hostPiFull_conj M s pc c t hpc p _ ρ hS
  have hG : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, uh.2, um.2, Matrix.one_mul, one_kronecker_one, one_kronecker_one]
  have hPk : (absPi (capCon M s pc c) (insPass p (cupIns M s pc c))).submatrix
      (longIdx3 Xo _ _) (longIdx3 Xo _ _) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) =
      (absPi (capCon M s pc c) (insPass p (cupIns M s pc c)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)).submatrix
        (longIdx2 Xo _ _ _) (longIdx2 Xo _ _ _) := by
    ext ⟨⟨x, h, m⟩, r⟩ ⟨⟨x', h', m'⟩, r'⟩
    rfl
  rw [longEmbed_eq_absJ, hostPiFull_eq_absPi, hPk, conjTranspose_mul, conjTranspose_submatrix,
    conjTranspose_conjTranspose]
  calc _ = ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ *
        ((absJ ΦN mR).submatrix (longIdx1 _ _ _ _) (longIdx2 _ _ _ _) *
          (absPi (capCon M s pc c) (insPass p (cupIns M s pc c)) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix
            (longIdx2 _ _ _ _) (longIdx2 _ _ _ _) *
          (absJ ΦN mR)ᴴ.submatrix (longIdx2 _ _ _ _) (longIdx1 _ _ _ _)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) := by simp only [Matrix.mul_assoc, hmR]
    _ = ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ *
        (((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) *
          hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
            p' *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) := by
        rw [submatrix_mul_equiv, submatrix_mul_equiv, hcore, hC]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [hG, Matrix.one_mul, Matrix.mul_assoc, hG, Matrix.mul_one]


end Core

end SymPlGH.Paper.Section15Steps
