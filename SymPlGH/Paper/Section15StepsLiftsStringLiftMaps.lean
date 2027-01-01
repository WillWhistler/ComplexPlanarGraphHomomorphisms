module

public import SymPlGH.Paper.Section15StepsLiftsMoritaAssembly
public import SymPlGH.Paper.Section15StepsLiftsPadProduct
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange

/-!
# Section 15.11, Lemma 15.43(iv): the insertion and the contraction through a padded string

For a string `T`, with `U = 𝒩 ⊗ T`, the padding `C_T : M ⊗ U ⊗ H → T⁺` and the cup `κ = ev^*(𝟙)` of the leg:

* `strIns T : M ⊗ U → T⁺ ⊗ M`, `m ⊗ u ↦ c^{-1/2} E_T C_T (m ⊗ u ⊗ κ)`;
* `strCon T : H ⊗ T⁺ → U ⊗ H`, `h ⊗ t ↦ c^{-1/2} (κ^* ⊗ U ⊗ H)(h ⊗ C_T^* E_T t)`;
* `legKappa_gram_left`: `κ^* (l(η) Q ⊗ M) κ = c 𝟙^*(η)`, the scalar of the cup against the left action;
* `strIns_gram`: `ι_T^* ι_T = (P ⊗ U) B_{MU}`.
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

section Generic

variable {Z Gh Gm W : Type} [Fintype Z] [DecidableEq Z] [Fintype Gh] [DecidableEq Gh] [Fintype Gm]
  [DecidableEq Gm] [Fintype W] [DecidableEq W]

/-- `Z → (Z ⊗ H) ⊗ M`, `z ↦ z ⊗ κ`. -/
def kapInsW (κ : Gh × Gm → ℂ) : Matrix ((Z × Gh) × Gm) Z ℂ :=
  Matrix.of fun p z => if p.1.1 = z then κ (p.1.2, p.2) else 0

/-- `H ⊗ (M ⊗ W) → W`, `h ⊗ m ⊗ w ↦ κ^*(h ⊗ m) w`. -/
def kapConW (κ : Gh × Gm → ℂ) : Matrix W (Gh × (Gm × W)) ℂ :=
  Matrix.of fun w p => if p.2.2 = w then star (κ (p.1, p.2.1)) else 0

/-- `κ^*` between two copies of the insertion of `κ`, on a product. -/
theorem kapInsW_sandwich (κ : Gh × Gm → ℂ) (F : Matrix Z Z ℂ) (G : Matrix Gh Gh ℂ) :
    (kapInsW (Z := Z) κ)ᴴ * ((F ⊗ₖ G) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapInsW κ =
      (∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * (G ⊗ₖ (1 : Matrix Gm Gm ℂ)) r r' * κ r') • F := by
  ext z z'
  simp only [kapInsW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, apply_ite star, star_zero,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum, mul_one, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2, x.2.1, x.1)
      invFun := fun x => (x.2.2, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

/-- `W → H ⊗ ((M ⊗ V) ⊗ H')`, `(v, h') ↦ κ ⊗ (v ⊗ h')`: the cup inserted on the left. -/
def kapInsL {V H' : Type} [Fintype V] [DecidableEq V] [Fintype H'] [DecidableEq H'] (κ : Gh × Gm → ℂ) :
    Matrix (Gh × ((Gm × V) × H')) (V × H') ℂ :=
  Matrix.of fun p w => if p.2.1.2 = w.1 ∧ p.2.2 = w.2 then κ (p.1, p.2.1.1) else 0

theorem kapInsW_nat {Z' : Type} [Fintype Z'] [DecidableEq Z'] (κ : Gh × Gm → ℂ) (A : Matrix Z' Z ℂ) :
    kapInsW (Z := Z') κ * A = ((A ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapInsW (Z := Z) κ := by
  ext ⟨⟨z, h⟩, m⟩ z'
  simp only [kapInsW, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact mul_comm _ _

theorem kapInsW_vec (κ : Gh × Gm → ℂ) (Lh : Matrix Gh Gh ℂ) (Lm : Matrix Gm Gm ℂ) :
    (((1 : Matrix Z Z ℂ) ⊗ₖ Lh) ⊗ₖ Lm) * kapInsW (Z := Z) κ = kapInsW (Z := Z) ((Lh ⊗ₖ Lm) *ᵥ κ) := by
  ext ⟨⟨z, h⟩, m⟩ z'
  simp only [kapInsW, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mulVec, dotProduct, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem kapInsL_nat {V V' H' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype H']
    [DecidableEq H'] (κ : Gh × Gm → ℂ) (A : Matrix V' V ℂ) :
    kapInsL (V := V') (H' := H') κ * (A ⊗ₖ (1 : Matrix H' H' ℂ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix H' H' ℂ))) * kapInsL (V := V) κ := by
  ext ⟨h, ⟨m, v⟩, h'⟩ ⟨v', h''⟩
  simp only [kapInsL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and]
  split_ifs <;> simp_all [mul_comm]

theorem kapInsL_vec {V H' : Type} [Fintype V] [DecidableEq V] [Fintype H'] [DecidableEq H'] (κ : Gh × Gm → ℂ)
    (Lh : Matrix Gh Gh ℂ) (Lm : Matrix Gm Gm ℂ) :
    (Lh ⊗ₖ ((Lm ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix H' H' ℂ))) * kapInsL (V := V) (H' := H') κ =
      kapInsL (V := V) (H' := H') ((Lh ⊗ₖ Lm) *ᵥ κ) := by
  ext ⟨h, ⟨m, v⟩, h'⟩ ⟨v', h''⟩
  simp only [kapInsL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mulVec, dotProduct, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ite_and]
  split_ifs <;> simp_all [Finset.mul_sum, mul_assoc]

theorem kapInsL_sandwich {V H' : Type} [Fintype V] [DecidableEq V] [Fintype H'] [DecidableEq H'] (κ : Gh × Gm → ℂ)
    (A : Matrix Gm Gm ℂ) (B : Matrix (V × H') (V × H') ℂ) :
    (kapInsL (V := V) (H' := H') κ)ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ
        ((A ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix H' H' ℂ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))) * kapInsL κ =
      (∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ A) r r' * κ r') • B := by
  ext ⟨v, h'⟩ ⟨v', h''⟩
  simp only [kapInsL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, apply_ite star, star_zero,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, ite_and,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum, mul_one, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.1, x.2.2, x.2.1)
      invFun := fun x => (x.1, x.2.2, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

theorem kron_bal_split {U : Type} [Fintype U] [DecidableEq U] (A₁ P' : Matrix Gm Gm ℂ) (A₂ : Matrix U U ℂ)
    (Bh : Matrix (U × Gh) (U × Gh) ℂ) (Q' : Matrix Gh Gh ℂ) :
    ((A₁ ⊗ₖ A₂) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Bh).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) * ((P' ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ Q') =
      (((A₁ * P') ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ
        ((A₂ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Bh * ((1 : Matrix U U ℂ) ⊗ₖ Q'))).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.1, x.2.2, x.1)
      invFun := fun x => (x.2.2, x.1, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "κ" => legKappa M sort pc
local notation "lcap" => legCap (shoreKindCharts M) sort pc
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

/-- The cup against a map of `H ⊗ M`: `κ^* A κ = 𝟙^* ev A ev^* 𝟙`. -/
theorem legKappa_sandwich (A : Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * A r r' * κ r' = ∑ g, ∑ g', (lcap * A * lcapᴴ) g g' := by
  simp only [legKappa, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    star_sum, star_star, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1)
      invFun := fun x => (x.2.2.2, x.2.2.1, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk])

/-- **The cup against the left action**: `κ^* (l(η) Q ⊗ M) κ = c 𝟙^*(η)`. -/
theorem legKappa_gram_left (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (h : lcap * lcapᴴ = (c : ℂ) • 1) (η : Gs → ℂ) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * ((lH η * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) r r' * κ r' =
      (c : ℂ) * ∑ z, η z := by
  have hQ1 : lcap * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  rw [legKappa_sandwich, show (lH η * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, legCap_left M sort pc η, Matrix.mul_assoc (listLeft (shoreFamily M) sort η),
    hQ1, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, listLeft_rowSum]

/-- `rtci² c = 1`. -/
theorem rtci_sq (hc : 0 < c) : star rtci * rtci * (c : ℂ) = 1 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']

theorem sum_single_one (b : Gs) : ∑ z, (Pi.single b (1 : ℂ) : Gs → ℂ) z = 1 := by
  simp [Pi.single_apply]

variable (M sort pc c) in
/-- **The insertion through `T⁺`**: `ι_T : M ⊗ U → T⁺ ⊗ M`, `m ⊗ u ↦ c^{-1/2} E_T C_T (m ⊗ u ⊗ κ)`. -/
def strIns (T : List Bool) : Matrix ((Gs × strType q (padded T)) × Gm) (Gm × (Gs × strType q T)) ℂ :=
  rtci • (((returning (shoreKindCharts M) sort pc (padded T)) * padConc (shoreKindCharts M) sort T) ⊗ₖ
    (1 : Matrix Gm Gm ℂ)) * kapInsW (Z := Gm × (Gs × strType q T)) κ

/-- The balance of `U ⊗ H` beside `M`, expanded. -/
theorem one_kron_balance_assoc_str (T : List Bool) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (Pi.single p.1 1)) ⊗ₖ
          lH (Pi.single p.2 1)) := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The insertion through `T⁺` is an isometry onto the balance**: `ι_T^* ι_T = (P ⊗ U) B_{MU}`. -/
theorem strIns_gram (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (h : lcap * lcapᴴ = (c : ℂ) • 1) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (strIns M sort pc c T)ᴴ * strIns M sort pc c T =
      (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) *
        balanceWith sort rM (adjLeft (Y := strType q T) (shoreFamily M) sort) := by
  set ET := returning (shoreKindCharts M) sort pc (padded T) with hETd
  set Cc := padConc (shoreKindCharts M) sort T with hCc
  set rU := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) with hrUd
  set BMU := balanceWith sort rM (adjLeft (Y := strType q T) (shoreFamily M) sort) with hBMU
  have hrU := isRightActionOf_adjRight (Y := strType q T) (sort := sort) ((shoreKindCharts M).strCarrier T)
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hEC : ET * Cc = Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) :=
    returning_padConc (shoreKindCharts M) sort pc T
  have h1 : (ET * Cc)ᴴ * (ET * Cc) = ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort)
      ((shoreFamily M).frameUnit sort) p • ((BMU * ((1 : Matrix Gm Gm ℂ) ⊗ₖ rU (Pi.single p.1 1)) *
        (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ))) ⊗ₖ (lH (Pi.single p.2 1) * Qh)) := by
    rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc ET ET Cc, hEE, hEC, ← Matrix.mul_assoc,
      hCc, padConc_gram (shoreKindCharts M) sort T, one_kron_balance_assoc_str, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h2 : (strIns M sort pc c T)ᴴ * strIns M sort pc c T = (star rtci * rtci) •
      ((kapInsW (Z := Gm × (Gs × strType q T)) κ)ᴴ * (((ET * Cc)ᴴ * (ET * Cc)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        kapInsW (Z := Gm × (Gs × strType q T)) κ) := by
    simp only [strIns, conjTranspose_mul, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one,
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
    legKappa_gram_left hQi hPi h, sum_single_one, mul_one, smul_smul]
  rw [← hcomm, ← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, show star rtci * rtci * (coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
    (c : ℂ)) = coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p * (star rtci * rtci * c) by
      ring, rtci_sq hc, mul_one]

theorem frameProd_unit_left (η : Gs → ℂ) :
    (shoreFamily M).frameProd sort ((shoreFamily M).frameUnit sort) η = η := by
  funext z
  simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, (shoreFamily M).frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem listLeft_unit_vec (η : Gs → ℂ) :
    listLeft (shoreFamily M) sort η *ᵥ (shoreFamily M).frameUnit sort = η := by
  funext z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
  exact listLeft_rowSum sort η z

theorem listRight_unit_vec (η : Gs → ℂ) :
    listRight (shoreFamily M) sort η *ᵥ (shoreFamily M).frameUnit sort = η := by
  rw [listRight_mulVec_frameProd, frameProd_unit_left]

theorem legCap_adj_left (η : Gs → ℂ) :
    (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * lcapᴴ = lcapᴴ * listLeft (shoreFamily M) sort η :=
  (adj_comm_left sort (lA := fun η => lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) (lB := listLeft (shoreFamily M) sort)
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h)) (fun _ _ h => h) lcap
    (legCap_left M sort pc) η).symm

theorem legCap_adj_right (η : Gs → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) * lcapᴴ = lcapᴴ * listRight (shoreFamily M) sort η :=
  (adj_comm_right sort (rA := fun η => (1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) (rB := listRight (shoreFamily M) sort)
    (fun η η' h => one_kron_respects (adjRight_respects sort _ η η' h)) (fun _ _ h => h) lcap
    (legCap_right M sort pc) η).symm

/-- **The cup is central**: `(l(η) ⊗ M) κ = ev^* η = (H ⊗ r(η)) κ`. -/
theorem kappa_left (η : Gs → ℂ) : (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ κ = lcapᴴ *ᵥ η := by
  rw [legKappa, Matrix.mulVec_mulVec, legCap_adj_left, ← Matrix.mulVec_mulVec, listLeft_unit_vec]

theorem kappa_right (η : Gs → ℂ) : ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) *ᵥ κ = lcapᴴ *ᵥ η := by
  rw [legKappa, Matrix.mulVec_mulVec, legCap_adj_right, ← Matrix.mulVec_mulVec, listRight_unit_vec]

/-- **The cup against the right action**: `κ^* (H ⊗ r(η) P) κ = c 𝟙^*(η)`. -/
theorem legKappa_gram_right (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (h : lcap * lcapᴴ = (c : ℂ) • 1) (η : Gs → ℂ) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, star (κ r) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM η * Pm)) r r' * κ r' =
      (c : ℂ) * ∑ z, η z := by
  have hP1 : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  have hrow : ∀ g, ∑ g', listRight (shoreFamily M) sort η g g' = η g := fun g => by
    have := congrFun (listRight_unit_vec (M := M) (sort := sort) η) g
    simpa only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] using this
  rw [legKappa_sandwich, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (rM η * Pm) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, legCap_right M sort pc η, Matrix.mul_assoc (listRight (shoreFamily M) sort η), hP1,
    Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow]

/-- The padding moves a list from the string to `H`: `C_T (M ⊗ r(η) ⊗ H) = C_T (M ⊗ U ⊗ l(η))`. -/
theorem padConc_bal_UH (T : List Bool) (η : Gs → ℂ) :
    padConc (shoreKindCharts M) sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      padConc (shoreKindCharts M) sort T *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) := by
  have hB : strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T)) η *
        strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl :=
    strConcat_adjRight (shoreKindCharts M) sort [true] T η
  have hA : strConcatTo (shoreKindCharts M) sort (true :: T) [false] (padded T) rfl *
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T)) η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      strConcatTo (shoreKindCharts M) sort (true :: T) [false] (padded T) rfl *
        ((1 : Matrix (Gs × strType q (true :: T)) (Gs × strType q (true :: T)) ℂ) ⊗ₖ lH η) :=
    (strConcat_balance (K := shoreKindCharts M) (sort := sort) (true :: T) [false] η).symm
  unfold padConc
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB,
    show (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T)) η *
        strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T)) η ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hA, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The padding moves a list from the string to `M`: `C_T (M ⊗ l(η) ⊗ H) = C_T (r(η) ⊗ U ⊗ H)`. -/
theorem padConc_bal_MU (T : List Bool) (η : Gs → ℂ) :
    padConc (shoreKindCharts M) sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjLeft (Y := strType q T) (shoreFamily M) sort η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      padConc (shoreKindCharts M) sort T *
        ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  have hB : strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort η) =
      strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl *
        (rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) :=
    strConcat_balance (K := shoreKindCharts M) (sort := sort) [true] T η
  unfold padConc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hB]

theorem strIns_right (T : List Bool) (η : Gs → ℂ) :
    strIns M sort pc c T * ((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) =
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ rM η) * strIns M sort pc c T := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set rU := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η with hrU
  have hJb : J * (((1 : Matrix Gm Gm ℂ) ⊗ₖ rU) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) := by
    rw [hJ, Matrix.mul_assoc, padConc_bal_UH, ← Matrix.mul_assoc]
  have hκ : (((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) ⊗ₖ
      (1 : Matrix Gm Gm ℂ)) * kapInsW (Z := Gm × (Gs × strType q T)) κ =
      (((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ rM η) *
        kapInsW (Z := Gm × (Gs × strType q T)) κ := by
    rw [kapInsW_vec, kapInsW_vec, kappa_left, kappa_right]
  rw [strIns, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, kapInsW_nat, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJb,
    show (J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η)) ⊗ₖ
        (1 : Matrix Gm Gm ℂ) = (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          (((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, hκ, Matrix.one_kronecker_one, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable (M sort pc c) in
/-- `U ⊗ H → H ⊗ T⁺`, `u ⊗ h ↦ c^{-1/2} (H ⊗ E_T C_T)(κ ⊗ u ⊗ h)`, the cup inserted on the left. -/
def strInsL (T : List Bool) : Matrix (Gh × (Gs × strType q (padded T))) ((Gs × strType q T) × Gh) ℂ :=
  rtci • ((1 : Matrix Gh Gh ℂ) ⊗ₖ
    ((returning (shoreKindCharts M) sort pc (padded T)) * padConc (shoreKindCharts M) sort T)) *
    kapInsL (V := Gs × strType q T) (H' := Gh) κ

variable (M sort pc c) in
/-- **The contraction through `T⁺`**: `β_T : H ⊗ T⁺ → U ⊗ H`, `h ⊗ t ↦ c^{-1/2} (κ^* ⊗ U ⊗ H)(h ⊗ C_T^* E_T t)`. -/
def strCon (T : List Bool) : Matrix ((Gs × strType q T) × Gh) (Gh × (Gs × strType q (padded T))) ℂ :=
  (strInsL M sort pc c T)ᴴ

theorem strInsL_left (T : List Bool) (η : Gs → ℂ) :
    strInsL M sort pc c T * (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (lH η ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)) * strInsL M sort pc c T := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  have hJb : J * (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort η) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) =
      J * ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [hJ, Matrix.mul_assoc, padConc_bal_MU, ← Matrix.mul_assoc]
  have hκ : ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ
      (1 : Matrix Gh Gh ℂ))) * kapInsL (V := Gs × strType q T) (H' := Gh) κ =
      (lH η ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ))) * kapInsL (V := Gs × strType q T) (H' := Gh) κ := by
    rw [kapInsL_vec, kapInsL_vec, kappa_left, kappa_right]
  rw [strInsL, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, kapInsL_nat, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJb,
    show (1 : Matrix Gh Gh ℂ) ⊗ₖ (J * ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ))) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ
          ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ))) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, hκ, Matrix.one_kronecker_one, Matrix.one_kronecker_one, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **The contraction through `T⁺` is left linear**: `β_T (l(η) ⊗ T⁺) = (l(η) ⊗ H) β_T`. -/
theorem strCon_left (T : List Bool) (η : Gs → ℂ) :
    strCon M sort pc c T * (lH η ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * strCon M sort pc c T :=
  adj_comm_left sort (lA := fun η => adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gh Gh ℂ))
    (lB := fun η => lH η ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ))
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h))
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h)) (strInsL M sort pc c T)
    (strInsL_left T) η

/-- **The contraction through `T⁺` is a coisometry onto the balance**: `β_T β_T^* = B_{UH} (U ⊗ Q)`. -/
theorem strCon_gram (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (h : lcap * lcapᴴ = (c : ℂ) • 1) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    strCon M sort pc c T * (strCon M sort pc c T)ᴴ =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) lH *
        ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh) := by
  set ET := returning (shoreKindCharts M) sort pc (padded T) with hETd
  set Cc := padConc (shoreKindCharts M) sort T with hCc
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlUd
  set BUH := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) lH with hBUH
  have hlU := isLeftActionOf_adjLeft (Y := strType q T) (F := shoreFamily M) (sort := sort)
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hEC : ET * Cc = Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) :=
    returning_padConc (shoreKindCharts M) sort pc T
  have h1 : (ET * Cc)ᴴ * (ET * Cc) = ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort)
      ((shoreFamily M).frameUnit sort) p • ((((rM (Pi.single p.1 1) * Pm) ⊗ₖ
        (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((lU (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * BUH *
          ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh))).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _)) := by
    rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc ET ET Cc, hEE, hEC, ← Matrix.mul_assoc,
      hCc, padConc_gram (shoreKindCharts M) sort T, balanceWith, kron_sum_factor_left, Matrix.sum_mul,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, kron_bal_split]
  have h2 : strCon M sort pc c T * (strCon M sort pc c T)ᴴ = (star rtci * rtci) •
      ((kapInsL (V := Gs × strType q T) (H' := Gh) κ)ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((ET * Cc)ᴴ * (ET * Cc))) *
        kapInsL (V := Gs × strType q T) (H' := Gh) κ) := by
    rw [strCon, conjTranspose_conjTranspose, strInsL]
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
    legKappa_gram_right hQi hPi h, sum_single_one, mul_one, smul_smul]
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, show star rtci * rtci * (coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
    (c : ℂ)) = coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p * (star rtci * rtci * c) by
      ring, rtci_sq hc, mul_one]

end Shores

end SymPlGH.Paper.Section15Steps
