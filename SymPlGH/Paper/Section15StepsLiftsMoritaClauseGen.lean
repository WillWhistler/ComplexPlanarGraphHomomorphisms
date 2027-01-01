module

public import SymPlGH.Paper.Section15StepsLiftsMoritaClause
public import SymPlGH.Paper.Section15StepsLiftsMoritaHostLawGen

/-!
# Section 15.11, Lemma 15.43(iv): the Morita clause of the lift, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

With `κ = ev^*(𝟙)` the cup of the leg (`legKappaGen`, `κ = √c ω`):

* `cupIns_kappaGen`: `(e^* ⊗ M)(M ⊗ κ) P = √c ι P` and `capCon_kappaGen`: `(κ^* ⊗ H)(H ⊗ e) = √c β (H ⊗ E)`, the
  `ω`-formulas of the insertion and the contraction;
* `liftPsi_kappaGen`: `(ψ ⊗ M)(l ⊗ κ) = √c i l`, `liftPhi_adj_kappaGen`: `(H ⊗ φ^*)(κ ⊗ l) = √c i l`;
* `liftMoritaGen`: **the Morita clause** `(H ⊗ φ)(ψ ⊗ M)(l ⊗ κ) = (H ⊗ φ φ^*)(κ ⊗ l)`.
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
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

variable (L : LegPlaceLaws K sort pc)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "ιN" => cupInsGen M K sort pc c
local notation "βN" => capConGen M K sort pc c
local notation "aN" => normCapNGen M K sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rtc" => ((Real.sqrt c : ℝ) : ℂ)

variable (M K sort pc) in
/-- **The cup of the leg** `κ = ev^*(𝟙) ∈ H ⊗ M`. -/
def legKappaGen : Gh × Gm → ℂ := (legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort

/-- `κ^* w = √c 𝟙^* a(w)`. -/
theorem legKappa_pairGen (hc : 0 < c) (w : Gh × Gm → ℂ) :
    ∑ r, star (legKappaGen M K sort pc r) * w r = rtc * ∑ g, (aN *ᵥ w) (nilPt M sort g) := by
  have hs : rtc * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', Complex.ofReal_one]
  have e : ∑ g, (aN *ᵥ w) (nilPt M sort g) =
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) * ∑ g, ∑ r, legCap K sort pc g r * w r := by
    simp only [normCapNGen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [e, ← mul_assoc, hs, one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [legKappaGen, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    star_sum, star_star, Finset.sum_mul]

theorem conc_colsGen {X₀ : Type} (A B : Matrix X₀ (Eh × Gm) ℂ)
    (h : A * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) = B * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ))) : A = B := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have e1 : ∀ X : Matrix X₀ (Eh × Gm) ℂ,
      X = X * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (εEᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 A, h, ← e1]

/-- The host against the concatenation, on a product vector: `e ε(x ⊗ y) = B(P x ⊗ Q y)`, expanded. -/
theorem host_conc_mulVecGen (x : Gm → ℂ) (y : Gh → ℂ) :
    (εEᴴ * E) *ᵥ (εE *ᵥ fun r => x r.1 * y r.2) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        fun r => (rM (Pi.single p.1 1) *ᵥ (Pm *ᵥ x)) r.1 * (lH (Pi.single p.2 1) *ᵥ (Qh *ᵥ y)) r.2 := by
  rw [Matrix.mulVec_mulVec, host_mhGen, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, balanceWith_mulVec_prod_morita]

/-- **The `ω`-formula of the insertion**: `P (e^* ⊗ M)(M ⊗ κ))^* = √c P ι^*`. -/
theorem cupIns_kappa_adjGen (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    Pm * (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns (legKappaGen M K sort pc))ᴴ = rtc • (Pm * ιNᴴ) := by
  have hr := isRightActionOf_adjRight (Y := strType q [true]) (sort := sort)
    (KindCharts.strCarrier K [true])
  have hcutQ : aN * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hQa : ∀ (v : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) =
      aN *ᵥ fun r => v r.1 * x r.2 := by
    intro v x
    rw [show (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => v r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutQ]
  have hPr : ∀ (lam : Gs → ℂ) (x : Gm → ℂ), Pm *ᵥ (rM lam *ᵥ x) = rM lam *ᵥ (Pm *ᵥ x) := by
    intro lam x
    simp only [Matrix.mulVec_mulVec]
    rw [show Pm * rM lam = rM lam * Pm from adjLeft_adjRight_comm _ sort _ pc lam]
  have hPP : ∀ x : Gm → ℂ, Pm *ᵥ (Pm *ᵥ x) = Pm *ᵥ x := fun x => by rw [Matrix.mulVec_mulVec, hPi]
  refine conc_colsGen (K := K) _ _ (matrix_ext_prod3l fun x y x' => ?_)
  -- the left side
  have hL : (Pm * (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns (legKappaGen M K sort pc))ᴴ *
      (εE ⊗ₖ (1 : Matrix Gm Gm ℂ))) *ᵥ (fun p => (x p.1.1 * y p.1.2) * x' p.2) =
      rtc • (rM (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) (nilPt M sort g)) *ᵥ (Pm *ᵥ x)) := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
    simp only [← Matrix.mulVec_mulVec]
    rw [kron_mulVec_prodVec εE (1 : Matrix Gm Gm ℂ) (fun r : Gm × Gh => x r.1 * y r.2) x', Matrix.one_mulVec,
      kron_mulVec_prodVec (εEᴴ * E) (1 : Matrix Gm Gm ℂ), Matrix.one_mulVec,
      host_conc_mulVecGen, prodVec_sum_left, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, kapIns_adj_mulVec, legKappa_pairGen hc, normCapN_left_vecGen, hQa]
    rw [rightAction_coUnit hr _ _ (coUnit_unitPair_left sort _), Matrix.sum_mulVec, Matrix.mulVec_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, hPr, hPP, smul_smul,
      smul_smul, smul_smul]
    congr 1
    ring
  have hR : (rtc • (Pm * ιNᴴ) * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ))) *ᵥ (fun p => (x p.1.1 * y p.1.2) * x' p.2) =
      rtc • (rM (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) (nilPt M sort g)) *ᵥ (Pm *ᵥ x)) := by
    rw [Matrix.smul_mul, Matrix.smul_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    rw [kron_mulVec_prodVec εE (1 : Matrix Gm Gm ℂ) (fun r : Gm × Gh => x r.1 * y r.2) x', Matrix.one_mulVec,
      cupIns_adj_mulVecGen, hPr]
  rw [hL, hR]

/-- **The `ω`-formula of the insertion**, on `M`: `(e^* ⊗ M)(M ⊗ κ) P = √c ι P`. -/
theorem cupIns_kappaGen (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hPh : Pmᴴ = Pm) :
    (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns (legKappaGen M K sort pc)) * Pm = rtc • (ιN * Pm) := by
  have h := congrArg conjTranspose (cupIns_kappa_adjGen (M := M) (K := K) hc hQi hPi)
  rw [conjTranspose_mul Pm, conjTranspose_conjTranspose, hPh, conjTranspose_smul, conjTranspose_mul Pm,
    conjTranspose_conjTranspose, hPh, Complex.star_def, Complex.conj_ofReal] at h
  exact h

include L in
/-- **The `ω`-formula of the contraction**: `(κ^* ⊗ H)(H ⊗ e) = √c β (H ⊗ E)`. -/
theorem capCon_kappaGen (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    kapCap (legKappaGen M K sort pc) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)) =
      rtc • (βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E)) := by
  have hl := isLeftActionOf_adjLeft (Y := strType q [false]) (F := shoreFamily M) (sort := sort)
  refine capCon_colsGen M K sort _ _ (matrix_ext_prod3' fun v x y => ?_)
  have hL : (kapCap (legKappaGen M K sort pc) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)) *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE)) *ᵥ (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      rtc • (lH (fun g => (aN *ᵥ fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) (nilPt M sort g)) *ᵥ (Qh *ᵥ y)) := by
    rw [← Matrix.mulVec_mulVec, one_kron_conc_mulVecGen, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) (εEᴴ * E), Matrix.one_mulVec, host_conc_mulVecGen, prodVec_sum_right,
      Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, kapCap_mulVec, legKappa_pairGen hc, normCapN_right_vecGen (L := L)]
    rw [leftAction_coUnit hl _ _ (coUnit_unitPair_right sort _), Matrix.sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.smul_mulVec, smul_smul]
    congr 1
    ring
  have hR : (rtc • (βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE)) *ᵥ
      (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      rtc • (lH (fun g => (aN *ᵥ fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) (nilPt M sort g)) *ᵥ (Qh *ᵥ y)) := by
    rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      returning_host_concatGen, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (εE * (Pm ⊗ₖ Qh)) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Pm ⊗ₖ Qh)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) (Pm ⊗ₖ Qh) v (fun r : Gm × Gh => x r.1 * y r.2), Matrix.one_mulVec,
      kron_mulVec_prodVec Pm Qh x y, one_kron_conc_mulVecGen, capCon_mulVecGen (L := L)]
  rw [hL, hR]

/-- **`(V ⊗ M)(Y ⊗ κ) = √c Π`** on the entries, on the cut of `M`. -/
theorem hostPi_kappa_blockGen (H : HostHypsGen K pc c s) (a y : Xo) :
    Matrix.of (fun (p q : Gh × Gm) => ∑ h₁, hostVVGen K pc c s a y p.1 (q.1, (q.2, h₁)) * legKappaGen M K sort pc (h₁, p.2)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = rtc • (hostPiGen K pc c s a y * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) := by
  rw [show hostVVGen K pc c s a y = hostVGen K pc c s a y * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) from rfl,
    psi_block_entries, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    cupIns_kappaGen H.hc H.hQi H.hPi H.hPh, Matrix.kronecker_smul, Matrix.mul_smul, hostPi_eq_vGen, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem hostPi_kappa_fullGen (H : HostHypsGen K pc c s) :
    blkMat (fun a y => Matrix.of fun (p q : Gh × Gm) =>
        ∑ h₁, hostVVGen K pc c s a y p.1 (q.1, (q.2, h₁)) * legKappaGen M K sort pc (h₁, p.2)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) =
      rtc • (hostPiFullGen K pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm))) := by
  rw [blkMat_kron_one, hostPiFullGen, blkMat_kron_one, blkMat_smul]
  exact congrArg blkMat (funext fun a => funext fun y => hostPi_kappa_blockGen H a y)

/-- **`(ψ ⊗ M)(l ⊗ κ) = √c i l`**. -/
theorem liftPsi_kappaGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s) (l : Lw → ℂ) :
    ((liftPsiGen K pc c s i ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Xo Gm).symm
        (Equiv.prodAssoc Lw Gh Gm).symm) *ᵥ (fun p => l p.1 * legKappaGen M K sort pc p.2) =
      fun r => (rtc • (i *ᵥ l)) (r.2.1, (r.1, r.2.2)) := by
  have hP : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) * i = i := lift_i_fixGen i hi hii (hostPiFull_McutGen H)
  have hPii : hostPiFullGen K pc c s * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  have key : blkMat (fun a y => Matrix.of fun (p q : Gh × Gm) =>
      ∑ h₁, hostVVGen K pc c s a y p.1 (q.1, (q.2, h₁)) * legKappaGen M K sort pc (h₁, p.2)) * i = rtc • i := by
    rw [← hP, ← Matrix.mul_assoc, hostPi_kappa_fullGen H, Matrix.smul_mul, Matrix.mul_assoc, hP, hPii]
  rw [liftPsiGen, psi_kron_vec, hostVFullGen, psi_blocks_vec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec]

include L in
/-- **`(H ⊗ W^*)(κ ⊗ Y) = √c Π^*`** on the entries. -/
theorem hostPi_kappa_adj_blockGen (H : HostHypsGen K pc c s) (x y : Xo) :
    (Matrix.of fun (p q : Gh × Gm) =>
        ∑ g, star (hostWWGen K pc c s y x ((g, q.1), q.2) p.2) * legKappaGen M K sort pc (p.1, g))ᴴ =
      rtc • hostPiGen K pc c s y x := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) H.hp
  rw [show hostWWGen K pc c s y x = ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsWGen K pc c s y x from rfl,
    phi_block_entries, capCon_kappaGen (L := L) H.hc H.hQi H.hPi, Matrix.smul_kronecker, submatrix_smul', Matrix.smul_mul,
    cap_cut_beside, hostW_EcutGen H.hU H.hEh hEE]
  rfl

include L in
/-- **`(H ⊗ φ^*)(κ ⊗ l) = √c i l`**. -/
theorem liftPhi_adj_kappaGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s) (l : Lw → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhiGen K pc c s i)ᴴ) *ᵥ
        (fun p : Gh × (Gm × Lw) => legKappaGen M K sort pc (p.1, p.2.1) * l p.2.2) =
      fun r => (rtc • (i *ᵥ l)) (r.2.1, (r.1, r.2.2)) := by
  have hPii : hostPiFullGen K pc c s * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  have hW : blkMat (fun x y => Matrix.of fun (p q : Gh × Gm) =>
      ∑ g, star (hostWWGen K pc c s y x ((g, q.1), q.2) p.2) * legKappaGen M K sort pc (p.1, g)) = rtc • hostPiFullGen K pc c s := by
    have e : ∀ x y, (Matrix.of fun (p q : Gh × Gm) =>
        ∑ g, star (hostWWGen K pc c s y x ((g, q.1), q.2) p.2) * legKappaGen M K sort pc (p.1, g)) =
        rtc • (hostPiGen K pc c s y x)ᴴ := by
      intro x y
      have h := hostPi_kappa_adj_blockGen (L := L) H x y
      conv_lhs => rw [← conjTranspose_conjTranspose (Matrix.of _), h]
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [e]
    rw [← blkMat_smul, ← blkMat_conjTranspose, ← hostPiFullGen, hostPiFull_hermGen (L := L) H]
  rw [liftPhiGen, phi_adj_vec, hostWFullGen, phi_blocks_vec, Matrix.mulVec_mulVec, hW, Matrix.smul_mul, hPii,
    Matrix.smul_mulVec]

include L in
/-- **The Morita clause of the lift** (Lemma 15.43(iv)): `ψ` followed by `φ`, applied to `l ⊗ ev^*(𝟙)`,
is `φ φ^*` applied to `ev^*(𝟙) ⊗ l`. -/
theorem liftMoritaGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s) (l : Lw → ℂ) :
    (((1 : Matrix Gh Gh ℂ) ⊗ₖ liftPhiGen K pc c s i) *
      ((liftPsiGen K pc c s i ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Xo Gm).symm
        (Equiv.prodAssoc Lw Gh Gm).symm)) *ᵥ
      (fun p : Lw × (Gh × Gm) => l p.1 * ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhiGen K pc c s i * (liftPhiGen K pc c s i)ᴴ)) *ᵥ
      (fun p : Gh × (Gm × Lw) =>
        ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2) := by
  have h1 := liftPsi_kappaGen H i hi hii l
  have h2 := liftPhi_adj_kappaGen (L := L) H i hi hii l
  simp only [legKappaGen] at h1 h2
  rw [← Matrix.mulVec_mulVec, h1, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhiGen K pc c s i * (liftPhiGen K pc c s i)ᴴ) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ liftPhiGen K pc c s i) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhiGen K pc c s i)ᴴ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mulVec_mulVec, h2]

end Shores

end SymPlGH.Paper.Section15Steps
