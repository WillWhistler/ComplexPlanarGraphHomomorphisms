module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps
public import SymPlGH.Paper.Section15StepsLiftsMoritaClauseGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43(iv): the insertion and the contraction through a padded string, for charts with either leg

The statements of `Section15StepsLiftsStringLiftMaps` that read the charts of the shore, for charts `K` of the shore with the
laws of the legs at the place (`LegPlaceLaws K sort pc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

variable (L : LegPlaceLaws K sort pc)
include L

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "κ" => legKappaGen (K := K) M sort pc
local notation "lcap" => legCap K sort pc
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

/-- The cup against a map of `H ⊗ M`: `κ^* A κ = 𝟙^* ev A ev^* 𝟙`. -/
theorem legKappa_sandwichGen (A : Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * A r r' * κ r' = ∑ g, ∑ g', (lcap * A * lcapᴴ) g g' := by
  simp only [legKappaGen, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    star_sum, star_star, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1)
      invFun := fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk])

/-- **The cup against the left action**: `κ^* (l(η) Q ⊗ M) κ = c 𝟙^*(η)`. -/
theorem legKappa_gram_leftGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (h : lcap * lcapᴴ = (c : ℂ) • 1) (η : Gs → ℂ) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * ((lH η * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) r r' * κ r' =
      (c : ℂ) * ∑ z, η z := by
  have hQ1 : lcap * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = lcap := by
    conv_lhs => rw [← legCap_cutGen (K := K) M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, legCap_cutGen (K := K) M sort pc hQi hPi]
  rw [legKappa_sandwichGen (K := K) (L := L), show (lH η * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, legCap_leftGen (K := K) M sort pc η, Matrix.mul_assoc (listLeft (shoreFamily M) sort η),
    hQ1, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, listLeft_rowSum]

variable (M K sort pc c) in
/-- **The insertion through `T⁺`**: `ι_T : M ⊗ U → T⁺ ⊗ M`, `m ⊗ u ↦ c^{-1/2} E_T C_T (m ⊗ u ⊗ κ)`. -/
def strInsGen (T : List Bool) : Matrix ((Gs × strType q (padded T)) × Gm) (Gm × (Gs × strType q T)) ℂ :=
  rtci • (((returning K sort pc (padded T)) * padConc K sort T) ⊗ₖ
    (1 : Matrix Gm Gm ℂ)) * kapInsW (Z := Gm × (Gs × strType q T)) κ

/-- The balance of `U ⊗ H` beside `M`, expanded. -/
theorem one_kron_balance_assoc_strGen (T : List Bool) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier T))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier T) (Pi.single p.1 1)) ⊗ₖ
          lH (Pi.single p.2 1)) := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The insertion through `T⁺` is an isometry onto the balance**: `ι_T^* ι_T = (P ⊗ U) B_{MU}`. -/
theorem strIns_gramGen (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (h : lcap * lcapᴴ = (c : ℂ) • 1) (T : List Bool)
    (hET : (returning K sort pc (padded T))ᴴ = returning K sort pc (padded T)) :
    (strInsGen (K := K) M sort pc c T)ᴴ * strInsGen (K := K) M sort pc c T =
      (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) *
        balanceWith sort rM (adjLeft (Y := strType q T) (shoreFamily M) sort) := by
  set ET := returning K sort pc (padded T) with hETd
  set Cc := padConc K sort T with hCc
  set rU := adjRight (shoreFamily M) sort (K.strCarrier T) with hrUd
  set BMU := balanceWith sort rM (adjLeft (Y := strType q T) (shoreFamily M) sort) with hBMU
  have hrU := isRightActionOf_adjRight (Y := strType q T) (sort := sort) (K.strCarrier T)
  have hEE : ET * ET = ET := returning_idem K sort pc (padded T) hp
  have hEC : ET * Cc = Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) :=
    returning_padConc K sort pc T
  have h1 : (ET * Cc)ᴴ * (ET * Cc) = ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort)
      ((shoreFamily M).frameUnit sort) p • ((BMU * ((1 : Matrix Gm Gm ℂ) ⊗ₖ rU (Pi.single p.1 1)) *
        (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ))) ⊗ₖ (lH (Pi.single p.2 1) * Qh)) := by
    rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc ET ET Cc, hEE, hEC, ← Matrix.mul_assoc,
      hCc, padConc_gram K sort T, one_kron_balance_assoc_strGen (K := K) (L := L), Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h2 : (strInsGen (K := K) M sort pc c T)ᴴ * strInsGen (K := K) M sort pc c T = (star rtci * rtci) •
      ((kapInsW (Z := Gm × (Gs × strType q T)) κ)ᴴ * (((ET * Cc)ᴴ * (ET * Cc)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        kapInsW (Z := Gm × (Gs × strType q T)) κ) := by
    simp only [strInsGen, conjTranspose_mul, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · ring
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((Ccᴴ * ETᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      rfl
  have hsum : ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (BMU * ((1 : Matrix Gm Gm ℂ) ⊗ₖ rU (Pi.single p.1 1)) *
        (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ))) =
      BMU * (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) := by
    have hu := rightAction_coUnit hrU ((shoreFamily M).frameUnit sort) (fun _ => 1)
      (fun a => by simp only [mul_one, coUnit_sum_snd, CodeFamily.frameUnit])
    rw [hrU.unit] at hu
    calc _ = BMU * ((1 : Matrix Gm Gm ℂ) ⊗ₖ ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort)
          ((shoreFamily M).frameUnit sort) p • ((1 : ℂ) • rU (Pi.single p.1 1))) *
          (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) := by
          rw [kron_sum_factor_right, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [one_smul, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [← hu, Matrix.one_kronecker_one, Matrix.mul_one]
  have hcomm : BMU * (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) =
      (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) * BMU := by
    rw [hBMU, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, adjLeft_adjRight_comm (shoreFamily M) sort _ pc]
  rw [h2, h1, kron_sum_factor_left, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, kapInsW_sandwich,
    legKappa_gram_leftGen (K := K) (L := L) hQi hPi h, sum_single_one, mul_one, smul_smul]
  rw [← hcomm, ← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, show star rtci * rtci * (coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
    (c : ℂ)) = coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p * (star rtci * rtci * c) by
      ring, rtci_sq hc, mul_one]

theorem legCap_adj_leftGen (η : Gs → ℂ) :
    (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * lcapᴴ = lcapᴴ * listLeft (shoreFamily M) sort η :=
  (adj_comm_left sort (lA := fun η => lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) (lB := listLeft (shoreFamily M) sort)
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h)) (fun _ _ h => h) lcap
    (legCap_leftGen (K := K) M sort pc) η).symm

theorem legCap_adj_rightGen (η : Gs → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) * lcapᴴ = lcapᴴ * listRight (shoreFamily M) sort η :=
  (adj_comm_right sort (rA := fun η => (1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) (rB := listRight (shoreFamily M) sort)
    (fun η η' h => one_kron_respects (adjRight_respects sort _ η η' h)) (fun _ _ h => h) lcap
    (legCap_rightGen (K := K) (L := L) M sort pc) η).symm

/-- **The cup is central**: `(l(η) ⊗ M) κ = ev^* η = (H ⊗ r(η)) κ`. -/
theorem kappa_leftGen (η : Gs → ℂ) : (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ κ = lcapᴴ *ᵥ η := by
  rw [legKappaGen, Matrix.mulVec_mulVec, legCap_adj_leftGen (K := K) (L := L), ← Matrix.mulVec_mulVec, listLeft_unit_vec]

theorem kappa_rightGen (η : Gs → ℂ) : ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) *ᵥ κ = lcapᴴ *ᵥ η := by
  rw [legKappaGen, Matrix.mulVec_mulVec, legCap_adj_rightGen (K := K) (L := L), ← Matrix.mulVec_mulVec, listRight_unit_vec]

/-- **The cup against the right action**: `κ^* (H ⊗ r(η) P) κ = c 𝟙^*(η)`. -/
theorem legKappa_gram_rightGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (h : lcap * lcapᴴ = (c : ℂ) • 1) (η : Gs → ℂ) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM η * Pm)) r r' * κ r' =
      (c : ℂ) * ∑ z, η z := by
  have hP1 : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cutGen (K := K) M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cutGen (K := K) M sort pc hQi hPi]
  have hrow : ∀ g, ∑ g', listRight (shoreFamily M) sort η g g' = η g := fun g => by
    have := congrFun (listRight_unit_vec (M := M) (sort := sort) η) g
    simpa only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] using this
  rw [legKappa_sandwichGen (K := K) (L := L), show (1 : Matrix Gh Gh ℂ) ⊗ₖ (rM η * Pm) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, legCap_rightGen (K := K) (L := L) M sort pc η, Matrix.mul_assoc (listRight (shoreFamily M) sort η), hP1,
    Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow]

/-- The padding moves a list from the string to `H`: `C_T (M ⊗ r(η) ⊗ H) = C_T (M ⊗ U ⊗ l(η))`. -/
theorem padConc_bal_UHGen (T : List Bool) (η : Gs → ℂ) :
    padConc K sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier T) η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      padConc K sort T *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) := by
  have hB : strConcatTo K sort [true] T (true :: T) rfl *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier T) η) =
      adjRight (shoreFamily M) sort (K.strCarrier (true :: T)) η *
        strConcatTo K sort [true] T (true :: T) rfl :=
    strConcat_adjRight K sort [true] T η
  have hA : strConcatTo K sort (true :: T) [false] (padded T) rfl *
      (adjRight (shoreFamily M) sort (K.strCarrier (true :: T)) η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      strConcatTo K sort (true :: T) [false] (padded T) rfl *
        ((1 : Matrix (Gs × strType q (true :: T)) (Gs × strType q (true :: T)) ℂ) ⊗ₖ lH η) :=
    (strConcat_balance (K := K) (sort := sort) (true :: T) [false] η).symm
  unfold padConc
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB,
    show (adjRight (shoreFamily M) sort (K.strCarrier (true :: T)) η *
        strConcatTo K sort [true] T (true :: T) rfl) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (adjRight (shoreFamily M) sort (K.strCarrier (true :: T)) η ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (strConcatTo K sort [true] T (true :: T) rfl ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hA, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The padding moves a list from the string to `M`: `C_T (M ⊗ l(η) ⊗ H) = C_T (r(η) ⊗ U ⊗ H)`. -/
theorem padConc_bal_MUGen (T : List Bool) (η : Gs → ℂ) :
    padConc K sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjLeft (Y := strType q T) (shoreFamily M) sort η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      padConc K sort T *
        ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  have hB : strConcatTo K sort [true] T (true :: T) rfl *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort η) =
      strConcatTo K sort [true] T (true :: T) rfl *
        (rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) :=
    strConcat_balance (K := K) (sort := sort) [true] T η
  unfold padConc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hB]

theorem strIns_rightGen (T : List Bool) (η : Gs → ℂ) :
    strInsGen (K := K) M sort pc c T * ((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (K.strCarrier T) η) =
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ rM η) * strInsGen (K := K) M sort pc c T := by
  set J := returning K sort pc (padded T) * padConc K sort T with hJ
  set rU := adjRight (shoreFamily M) sort (K.strCarrier T) η with hrU
  have hJb : J * (((1 : Matrix Gm Gm ℂ) ⊗ₖ rU) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) := by
    rw [hJ, Matrix.mul_assoc, padConc_bal_UHGen (K := K) (L := L), ← Matrix.mul_assoc]
  have hκ : (((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) ⊗ₖ
      (1 : Matrix Gm Gm ℂ)) * kapInsW (Z := Gm × (Gs × strType q T)) κ =
      (((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ rM η) *
        kapInsW (Z := Gm × (Gs × strType q T)) κ := by
    rw [kapInsW_vec, kapInsW_vec, kappa_leftGen (K := K) (L := L), kappa_rightGen (K := K) (L := L)]
  rw [strInsGen, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, kapInsW_nat, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJb,
    show (J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η)) ⊗ₖ
        (1 : Matrix Gm Gm ℂ) = (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          (((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, hκ, Matrix.one_kronecker_one, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable (M K sort pc c) in
/-- `U ⊗ H → H ⊗ T⁺`, `u ⊗ h ↦ c^{-1/2} (H ⊗ E_T C_T)(κ ⊗ u ⊗ h)`, the cup inserted on the left. -/
def strInsLGen (T : List Bool) : Matrix (Gh × (Gs × strType q (padded T))) ((Gs × strType q T) × Gh) ℂ :=
  rtci • ((1 : Matrix Gh Gh ℂ) ⊗ₖ
    ((returning K sort pc (padded T)) * padConc K sort T)) *
    kapInsL (V := Gs × strType q T) (H' := Gh) κ

variable (M K sort pc c) in
/-- **The contraction through `T⁺`**: `β_T : H ⊗ T⁺ → U ⊗ H`, `h ⊗ t ↦ c^{-1/2} (κ^* ⊗ U ⊗ H)(h ⊗ C_T^* E_T t)`. -/
def strConGen (T : List Bool) : Matrix ((Gs × strType q T) × Gh) (Gh × (Gs × strType q (padded T))) ℂ :=
  (strInsLGen (K := K) M sort pc c T)ᴴ

theorem strInsL_leftGen (T : List Bool) (η : Gs → ℂ) :
    strInsLGen (K := K) M sort pc c T * (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (lH η ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)) * strInsLGen (K := K) M sort pc c T := by
  set J := returning K sort pc (padded T) * padConc K sort T with hJ
  have hJb : J * (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort η) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) =
      J * ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [hJ, Matrix.mul_assoc, padConc_bal_MUGen (K := K) (L := L), ← Matrix.mul_assoc]
  have hκ : ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ
      (1 : Matrix Gh Gh ℂ))) * kapInsL (V := Gs × strType q T) (H' := Gh) κ =
      (lH η ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ))) * kapInsL (V := Gs × strType q T) (H' := Gh) κ := by
    rw [kapInsL_vec, kapInsL_vec, kappa_leftGen (K := K) (L := L), kappa_rightGen (K := K) (L := L)]
  rw [strInsLGen, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, kapInsL_nat, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJb,
    show (1 : Matrix Gh Gh ℂ) ⊗ₖ (J * ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ))) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ
          ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ))) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, hκ, Matrix.one_kronecker_one, Matrix.one_kronecker_one, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **The contraction through `T⁺` is left linear**: `β_T (l(η) ⊗ T⁺) = (l(η) ⊗ H) β_T`. -/
theorem strCon_leftGen (T : List Bool) (η : Gs → ℂ) :
    strConGen (K := K) M sort pc c T * (lH η ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * strConGen (K := K) M sort pc c T :=
  adj_comm_left sort (lA := fun η => adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ))
    (lB := fun η => lH η ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ))
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h))
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h)) (strInsLGen (K := K) M sort pc c T)
    (strInsL_leftGen (K := K) (L := L) T) η

/-- **The contraction through `T⁺` is a coisometry onto the balance**: `β_T β_T^* = B_{UH} (U ⊗ Q)`. -/
theorem strCon_gramGen (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (h : lcap * lcapᴴ = (c : ℂ) • 1) (T : List Bool)
    (hET : (returning K sort pc (padded T))ᴴ = returning K sort pc (padded T)) :
    strConGen (K := K) M sort pc c T * (strConGen (K := K) M sort pc c T)ᴴ =
      balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier T)) lH *
        ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh) := by
  set ET := returning K sort pc (padded T) with hETd
  set Cc := padConc K sort T with hCc
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlUd
  set BUH := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier T)) lH with hBUH
  have hlU := isLeftActionOf_adjLeft (Y := strType q T) (F := shoreFamily M) (sort := sort)
  have hEE : ET * ET = ET := returning_idem K sort pc (padded T) hp
  have hEC : ET * Cc = Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) :=
    returning_padConc K sort pc T
  have h1 : (ET * Cc)ᴴ * (ET * Cc) = ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort)
      ((shoreFamily M).frameUnit sort) p • ((((rM (Pi.single p.1 1) * Pm) ⊗ₖ
        (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((lU (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * BUH *
          ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh))).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _)) := by
    rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc ET ET Cc, hEE, hEC, ← Matrix.mul_assoc,
      hCc, padConc_gram K sort T, balanceWith, kron_sum_factor_left, Matrix.sum_mul,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, kron_bal_split]
  have h2 : strConGen (K := K) M sort pc c T * (strConGen (K := K) M sort pc c T)ᴴ = (star rtci * rtci) •
      ((kapInsL (V := Gs × strType q T) (H' := Gh) κ)ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((ET * Cc)ᴴ * (ET * Cc))) *
        kapInsL (V := Gs × strType q T) (H' := Gh) κ) := by
    rw [strConGen, conjTranspose_conjTranspose, strInsLGen]
    simp only [conjTranspose_mul, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · ring
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Ccᴴ * ETᴴ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      rfl
  have hsum : ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      ((lU (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * BUH *
        ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh)) =
      BUH * ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh) := by
    have hu := leftAction_coUnit hlU ((shoreFamily M).frameUnit sort) (fun _ => 1)
      (fun b => by simp only [mul_one, coUnit_sum_fst, CodeFamily.frameUnit])
    rw [hlU.unit] at hu
    calc _ = ((∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          ((1 : ℂ) • lU (Pi.single p.2 1))) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * BUH *
          ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh) := by
          rw [kron_sum_factor_left, Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [one_smul, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul]
      _ = _ := by rw [← hu, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [h2, h1, kron_sum_factor_right, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, kapInsL_sandwich,
    legKappa_gram_rightGen (K := K) (L := L) hQi hPi h, sum_single_one, mul_one, smul_smul]
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, show star rtci * rtci * (coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
    (c : ℂ)) = coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p * (star rtci * rtci * c) by
      ring, rtci_sq hc, mul_one]

end Shores

end SymPlGH.Paper.Section15Steps
