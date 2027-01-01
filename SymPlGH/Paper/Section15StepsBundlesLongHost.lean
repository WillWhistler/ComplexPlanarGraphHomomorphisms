module

public import SymPlGH.Paper.Section15StepsBundlesLongCore
public import SymPlGH.Paper.Section15StepsBundlesPhiNatural
public import SymPlGH.Paper.Section15StepsBundlesLawsPhi
public import SymPlGH.Paper.Section15StepsBundlesObjectBraid
public import SymPlGH.Paper.Section15StepsBundlesEmbed

/-!
# Section 15.11, Lemma 15.56 (v): the projection of the lift over the longer lists

The projection `Π'` of the lift over `𝒩' = 𝒩 ⊗ ℛ` at a place of `𝒩` is `J (Π ⊗ 1) J^*`, for the isometry `J`
(`longEmbed`) that splits `ℛ` by its coproduct and carries one factor back through `X ⊗ M`:

* `longEmbed_eq_absJ`, `hostPiFull_eq_absPi`: `J` and `Π` in the coordinates of `Section15StepsBundlesLongAbstract`;
* `longHost_core`: `J (Π ⊗ 1) J^* = Π'`; `longHost_range`: `J J^* Π' = Π'`.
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

section Reindex

variable {Xo H M R : Type} [Fintype Xo] [DecidableEq Xo] [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]
  [Fintype R] [DecidableEq R]

/-- The coordinates `X ⊗ ((H ⊗ ℛ) ⊗ (M ⊗ ℛ)) ≃ (H ⊗ ℛ) ⊗ ((X ⊗ M) ⊗ ℛ)`. -/
def longIdx1 (Xo H M R : Type) : Xo × ((H × R) × (M × R)) ≃ (H × R) × ((Xo × M) × R) where
  toFun p := (p.2.1, ((p.1, p.2.2.1), p.2.2.2))
  invFun p := (p.2.1.1, (p.1, (p.2.1.2, p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates `(X ⊗ (H ⊗ M)) ⊗ ℛ ≃ (H ⊗ (X ⊗ M)) ⊗ ℛ`. -/
def longIdx2 (Xo H M R : Type) : (Xo × (H × M)) × R ≃ (H × (Xo × M)) × R where
  toFun p := ((p.1.2.1, (p.1.1, p.1.2.2)), p.2)
  invFun p := ((p.1.2.1, (p.1.1, p.1.2.2)), p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates `X ⊗ (H ⊗ M) ≃ H ⊗ (X ⊗ M)`. -/
def longIdx3 (Xo H M : Type) : Xo × (H × M) ≃ H × (Xo × M) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The embedding in coordinates**: `longEmbed` with `Γ` stripped is `absJ`. -/
theorem longEmbed_eq_absJ (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool) {Hh' Mm' : Type} [Fintype Hh']
    [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm'] (ΦN : Matrix ((Xo × M) × F.Tup t) (F.Tup t × (Xo × M)) ℂ)
    (Γh : Matrix (H × F.Tup t) Hh' ℂ) (Γm : Matrix (M × F.Tup t) Mm' ℂ) :
    longEmbed F t ΦNᴴ Γh Γm = ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ *
      (absJ (H := H) ΦN (F.frameMul t)).submatrix (longIdx1 Xo H M (F.Tup t)) (longIdx2 Xo H M (F.Tup t)) := by
  unfold longEmbed
  rw [Matrix.mul_assoc]
  congr 1
  · rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
  · ext ⟨x, ⟨h, ra⟩, ⟨m, rb⟩⟩ ⟨⟨x₁, h₁, m₁⟩, r⟩
    simp only [Matrix.mul_apply, submatrix_apply, longEmbedEquivOut, longEmbedEquivIn, longIdx1, longIdx2, absJ, of_apply,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Reindex

section Natural

variable {E M Xo R : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype Xo] [DecidableEq Xo]
  [Fintype R] [DecidableEq R]

theorem insPass_eq (S : Matrix (E × Xo) (Xo × E) ℂ) (ι : Matrix (E × M) M ℂ) :
    insPass S ι = (Carrier.assocMat E Xo M)ᴴ * ((S ⊗ₖ (1 : Matrix M M ℂ)) * (Carrier.assocMat Xo E M *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ ι))) := by
  ext ⟨e, y, m₂⟩ ⟨x, m₁⟩
  simp only [insPass, of_apply, Matrix.mul_apply, passageBlock, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
    Carrier.assocMat, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_and]

/-- **The insertion followed by the passage of `X` is natural for the passages of `ℛ`.** -/
theorem insPass_natural (S : Matrix (E × Xo) (Xo × E) ℂ) (ι : Matrix (E × M) M ℂ) (ΦX : Matrix (Xo × R) (R × Xo) ℂ)
    (ΦE : Matrix (E × R) (R × E) ℂ) (ΦM : Matrix (M × R) (R × M) ℂ)
    (hS : CommutesPass (successiveCarrierPassage ΦX ΦE) (successiveCarrierPassage ΦE ΦX) S)
    (hι : CommutesPass ΦM (successiveCarrierPassage ΦE ΦM) ι) :
    CommutesPass (successiveCarrierPassage ΦX ΦM) (successiveCarrierPassage ΦE (successiveCarrierPassage ΦX ΦM))
      (insPass S ι) := by
  rw [insPass_eq]
  have c1 := (CommutesPass.passOne (cX := ΦX)).passKron hι
  have c2 := commutesPass_assoc ΦX ΦE ΦM
  have c3 := hS.passKron (CommutesPass.passOne (cX := ΦM))
  have c4 := (commutesPass_assoc ΦE ΦX ΦM).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  exact ((c1.passComp c2).passComp c3).passComp c4

end Natural

section Pi

/-- Sums with the first two last. -/
theorem sum_perm6g {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, ∑ b, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, ∑ b, f a b c d e g = ∑ p : C × D × F × G × A × B, f p.2.2.2.2.1 p.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `1 2 5 6 3 4`. -/
theorem sum_perm6h {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ a, ∑ b, ∑ e, ∑ g, ∑ c, ∑ d, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ b, ∑ e, ∑ g, ∑ c, ∑ d, f a b c d e g = ∑ p : A × B × F × G × C × D, f p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1)
      invFun := fun p => (p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {n : ℕ} (s : Fin (n + 2) → Bool)
  (pc : (shoreFamily M).Tup s → ℂ) (c : ℝ) {Xo : Type} [Fintype Xo] [DecidableEq Xo] {P : ℕ} (t : Fin P → Bool)

/-- **The projection of the lift in coordinates**: `Π = (β ⊗ 1)(1 ⊗ K)` with `K` the insertion followed by the
passage of `X` through the host. -/
theorem hostPiFull_eq_absPi
    (sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ) :
    hostPiFull pc c sX = (absPi (capCon M s pc c) (insPass sX (cupIns M s pc c))).submatrix
      (longIdx3 Xo _ _) (longIdx3 Xo _ _) := by
  ext ⟨y, h, m₂⟩ ⟨x, h₁, m₁⟩
  simp only [hostPiFull, blkMat, hostPi, hostInsW, absPi, insPass, of_apply, submatrix_apply, longIdx3,
    Equiv.coe_fn_mk, Matrix.mul_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem absContract_eq_capCon :
    absContract (strConcatTo (shoreKindCharts M) s [] [false] [false] rfl) (normCapN M s pc c)
      (strConcatTo (shoreKindCharts M) s [true] [false] (padded []) rfl) = capCon M s pc c := by
  ext h ⟨h₁, e⟩
  simp only [absContract, capCon, leftConc, of_apply, Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm6g]

theorem absInsert_eq_cupIns :
    absInsert (strConcatTo (shoreKindCharts M) s [true] [] [true] rfl) (normCapN M s pc c)
      (strConcatTo (shoreKindCharts M) s [true] [false] (padded []) rfl) = cupIns M s pc c := by
  ext ⟨e, m₂⟩ m₁
  simp only [absInsert, cupIns, cupInsN, rightConc, of_apply, Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm6h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 2000000 in
/-- **The projection of the lift over the longer lists in coordinates** (Lemma 15.56, (v)): read through `Γ` on the
two legs it is `Π~`, the passage of `X` through the host over `𝒩'` being its passage over `𝒩` followed by `ρ`. -/
theorem hostPiFull_conj (hpc : IsPlace M s pc)
    (sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ)
    (sX' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ)
    (ρ : Matrix ((shoreFamily M).Tup t × Xo) (Xo × (shoreFamily M).Tup t) ℂ)
    (hS : PassBeside (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))) sX' sX ρ) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))) *
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX' *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ =
    (absPiT (capCon M s pc c) (insPass sX (cupIns M s pc c))
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])))
        (successiveCarrierPassage ρᴴ (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))
        ((shoreFamily M).frameMul t)).submatrix (longIdx1 Xo _ _ _) (longIdx1 Xo _ _ _) := by
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set ΓE := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])) with hΓE
  have uE := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))
  have hPm := (legs_longStrPass M s t pc hpc).1
  have uf := longStrPass_unitary (shoreKindCharts M) s t [false]
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  have u0 := longStrPass_unitary (shoreKindCharts M) s t []
  have hAs : ∀ r a b t' : (shoreFamily M).Tup t, ∑ k, (shoreFamily M).frameMul t r (k, t') *
      (shoreFamily M).frameMul t k (a, b) = ∑ j, (shoreFamily M).frameMul t r (a, j) * (shoreFamily M).frameMul t j (b, t') :=
    fun r a b t' => (shoreFamily M).frameMul_assoc t r a b t'
  have hSp := listMul_coisometry (shoreFamily M) t
  -- the contraction beside `ℛ`
  have hβ : Γh * capCon M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c *
      (Γh ⊗ₖ ΓE)ᴴ = absBetaT (capCon M s pc c)
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))) ((shoreFamily M).frameMul t) := by
    rw [capCon_conj M s t pc c hpc hPm, ← contract_form, ← absContract_eq_capCon M s pc c]
    exact contract_tilde _ _ _ _ _ _ _ (longPhi_rightProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
      uf.1 hAs hSp (hostConc_longStrPass_adjoint M s t)
  -- the insertion beside `ℛ`
  have hι : (ΓE ⊗ₖ Γm) * cupIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c *
      Γmᴴ = absKT (cupIns M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
        ((shoreFamily M).frameMul t) := by
    rw [cupIns_conj M s t pc c hpc hPm, ← insert_form, ← absInsert_eq_cupIns M s pc c]
    exact insert_tilde _ _ _ _ _ _ _ (normCapN_longStrPass_adjoint M s t pc c hpc) u0.1 ut.2
      (longPhi_leftProductLaw (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) hAs hSp
  -- the blocks of the passage of `X` through the host
  rw [passBeside_iff_block] at hS
  have hK : ∀ y x, (ΓE ⊗ₖ Γm) * ((passageBlock sX' y x ⊗ₖ (1 : Matrix _ _ ℂ)) *
      cupIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c) * Γmᴴ =
      ((∑ h, passageBlock sX h x ⊗ₖ passageBlock ρ y h) ⊗ₖ (1 : Matrix _ _ ℂ)) *
        absKT (cupIns M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
          ((shoreFamily M).frameMul t) := by
    intro y x
    rw [← hι, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, hS y x, Matrix.mul_one,
      ← Matrix.mul_one Γm, mul_kronecker_mul, Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unfold hostPiFull
  rw [one_kron_blkMat, conjTranspose_kronecker, conjTranspose_one, blkMat_kron_one]
  ext ⟨y, ⟨h, r⟩, ⟨m₂, rb⟩⟩ ⟨x, ⟨h₁, r₁⟩, ⟨m₁, r₂⟩⟩
  have e := congrFun (congrFun (conj_contract Γh Γm ΓE uE.2 (capCon M (n := P + n) (CodeFamily.appendSort t s)
    ((shoreFamily M).appendedConst t s pc) c) (hostInsW (M := M) (n := P + n) (sort := CodeFamily.appendSort t s)
      ((shoreFamily M).appendedConst t s pc) c sX' y x)) ((h, r), (m₂, rb))) ((h₁, r₁), (m₁, r₂))
  simp only [blkMat, of_apply, submatrix_apply, longIdx1, Equiv.coe_fn_mk]
  rw [show (Γh ⊗ₖ Γm) * hostPi (M := M) (n := P + n) (sort := CodeFamily.appendSort t s)
      ((shoreFamily M).appendedConst t s pc) c sX' y x * (Γh ⊗ₖ Γm)ᴴ = _ from by
    unfold hostPi; exact conj_contract Γh Γm ΓE uE.2 _ _]
  simp only [hostInsW]
  rw [hβ, hK, absKT_block]
  simp only [Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply, of_apply,
    absPiT, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Pi

section Core

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ} (c : ℝ)

set_option maxHeartbeats 2000000 in
/-- **Lemma 15.56, (v): the projection of the lift over the longer lists**: for an object `X` of grade zero at a place
of `𝒩`, with `J` the embedding of `X ⊗ H ⊗ M ⊗ ℛ` (`longEmbed`, the further lists split by the coproduct of `ℛ`, one
factor carried back through `X ⊗ M`), `J (Π ⊗ 1) J^* = Π'`, `Π` and `Π'` the projections of the lifts over `𝒩` and
over `𝒩' = 𝒩 ⊗ ℛ`. -/
theorem longHost_core (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    longEmbed (shoreFamily M) t (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *
      (hostPiFull pc c (X.pass []) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
      (longEmbed (shoreFamily M) t (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ =
    hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
      (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X []) := by
  set ρ := objRhoOf M d X.word X.incl t with hρ
  set Φt := longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΦt
  set ΦE := longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])) with hΦE
  set ΦN := successiveCarrierPassage ρᴴ Φt with hΦN
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set mR := (shoreFamily M).frameMul t with hmR
  have hFP : ∀ (T : List Bool) (b : Bool), PassBeside
      (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) b)
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  have hk := GradeZeroRange.keepsAll xfer conj keep X
  have hS := objectPass_appended M d t hpc hFP X hk []
  have uρ := objRho_unitary M d t hpc hFP X hk'
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  have uN := successiveCarrierPassage_unitary ρᴴ Φt (by rw [conjTranspose_conjTranspose]; exact uρ.2)
    (by rw [conjTranspose_conjTranspose]; exact uρ.1) ut.2 ut.1
  have uh := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
  have um := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  -- the naturality of the insertion followed by the passage of `X`
  have hnat := insPass_natural (X.pass []) (cupIns M s pc c) ρᴴ ΦE Φt
    (objectPass_rho_braid M xfer roots conj keep positive d t hpc X hk' []) (cupIns_longStrPass M s t pc c hpc)
  have hK : ∀ (e : (shoreFamily M).Tup s × strType q (padded [])) (n₂ : X.Xo × ((shoreFamily M).Tup s × strType q [true]))
      (y r₁ : (shoreFamily M).Tup t) (n₁ : X.Xo × ((shoreFamily M).Tup s × strType q [true])),
      ∑ n₃, insPass (X.pass []) (cupIns M s pc c) (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) =
        ∑ e', ∑ n₄, ∑ k, ΦE (e, k) (r₁, e') * ΦN (n₂, y) (k, n₄) * insPass (X.pass []) (cupIns M s pc c) (e', n₄) n₁ := by
    intro e n₂ y r₁ n₁
    have := congrFun (congrFun hnat ((e, n₂), y)) (r₁, n₁)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul] at this
    simp only [Fintype.sum_prod_type, hΦN]
    rw [← this]
  have hcore := absJ_pi_absJ (H := (shoreFamily M).Tup s × strType q [false]) (capCon M s pc c)
    (insPass (X.pass []) (cupIns M s pc c)) ΦE ΦN mR (frameMul_frobeniusLaw_all (shoreFamily M) t)
    (objLongPassage_leftProductLaw M d t hpc hFP X hk' [true]) uN.1 hK
  have hC := hostPiFull_conj M s pc c t hpc (X.pass []) _ ρ hS
  have hG : ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, uh.2, um.2, Matrix.one_mul, one_kronecker_one, one_kronecker_one]
  have hPk : (absPi (capCon M s pc c) (insPass (X.pass []) (cupIns M s pc c))).submatrix
      (longIdx3 X.Xo _ _) (longIdx3 X.Xo _ _) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) =
      (absPi (capCon M s pc c) (insPass (X.pass []) (cupIns M s pc c)) ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)).submatrix
        (longIdx2 X.Xo _ _ _) (longIdx2 X.Xo _ _ _) := by
    ext ⟨⟨x, h, m⟩, r⟩ ⟨⟨x', h', m'⟩, r'⟩
    rfl
  rw [longEmbed_eq_absJ, hostPiFull_eq_absPi, hPk, conjTranspose_mul, conjTranspose_submatrix,
    conjTranspose_conjTranspose]
  calc _ = ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ *
        ((absJ ΦN mR).submatrix (longIdx1 _ _ _ _) (longIdx2 _ _ _ _) *
          (absPi (capCon M s pc c) (insPass (X.pass []) (cupIns M s pc c)) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix
            (longIdx2 _ _ _ _) (longIdx2 _ _ _ _) *
          (absJ ΦN mR)ᴴ.submatrix (longIdx2 _ _ _ _) (longIdx1 _ _ _ _)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) := by simp only [Matrix.mul_assoc, hmR]
    _ = ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ *
        (((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) *
          hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
            (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
              (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X []) *
          ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm))ᴴ) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ (Γh ⊗ₖ Γm)) := by
        rw [submatrix_mul_equiv, submatrix_mul_equiv, hcore, hC]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [hG, Matrix.one_mul, Matrix.mul_assoc, hG, Matrix.mul_one]

/-- **The range of the embedding contains the lift over the longer lists**: `J J^* Π' = Π'`. -/
theorem longHost_range (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    longEmbed (shoreFamily M) t (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *
      (longEmbed (shoreFamily M) t (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])))ᴴ *
      hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
        (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
          (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X []) =
    hostPiFull (M := M) (n := Pt + n) ((shoreFamily M).appendedConst t s pc) c
      (objPassAppended M d t (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) X []) := by
  have hFP : ∀ (T : List Bool) (b : Bool), PassBeside
      (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded T)))
      (finePassOf (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d
        (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)) b)
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) b)
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) :=
    fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b
  have uρ := objRho_unitary M d t hpc hFP X hk'
  have ut := longStrPass_unitary (shoreKindCharts M) s t [true]
  have uN := successiveCarrierPassage_unitary (objRhoOf M d X.word X.incl t)ᴴ
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (by rw [conjTranspose_conjTranspose]; exact uρ.2) (by rw [conjTranspose_conjTranspose]; exact uρ.1) ut.2 ut.1
  have hJ := longEmbed_isometry (shoreFamily M) t _ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (by rw [conjTranspose_conjTranspose]; exact uN.2)
    (longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])).1
    (longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])).1
  rw [← longHost_core M xfer roots conj keep positive d s t c hpc X hk']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (longEmbed _ _ _ _ _), hJ, Matrix.one_mul]

end Core

end SymPlGH.Paper.Section15Steps
