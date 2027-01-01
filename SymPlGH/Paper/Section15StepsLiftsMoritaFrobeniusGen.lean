module

public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobenius
public import SymPlGH.Paper.Section15StepsLiftsMoritaModuleGen

/-!
# Section 15.11, Lemma 15.43(iv): the two Frobenius laws of the host modules, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

With the normalised product `m = c^{-1/2} m_E` of the host `E`, the insertion `ι : M → E ⊗ M` and the
contraction `β : H ⊗ E → H`:

* `cupIns_cutGen`: `(E ⊗ 1) ι = ι P`;
* `cupIns_rightConcGen`, `cupInsAdjH_slideGen`: the insertion slides past the right action;
* `cupIns_frobGen`: **`ι ι^* (E ⊗ 1) = (m ⊗ M)(E ⊗ ι)`**, (64a);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

variable (L : LegPlaceLaws K sort pc)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "aN" => normCapNGen M K sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "ιN" => cupInsGen M K sort pc c
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc

variable {M K sort pc c} in
/-- **The insertion is cut to the host**: `(E ⊗ 1) ι = ι P`. -/
theorem cupIns_cutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) :
    (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN = ιN * Pm := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  have h1 : E * εE = εE * (balanceWith sort rM lH * (Pm ⊗ₖ Qh)) := by
    rw [returning_host_concatGen, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco, Matrix.one_mul]
  rw [cupInsGen, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h1,
    show (εE * (balanceWith sort rM lH * (Pm ⊗ₖ Qh))) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((balanceWith sort rM lH * (Pm ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, mul_sub_conj', cupInsN_hostGen hQi hPi hQh hPh,
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc]

variable {M K sort pc c} in
theorem cupIns_adj_cutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm)
    (hEh : Eᴴ = E) : Pm * ιNᴴ = ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have := congrArg conjTranspose (cupIns_cutGen (c := c) hQi hPi hQh hPh)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hEh, hPh, eq_comm] at this

/-- The right action of `𝒩` beside a vector of `E ⊗ M`. -/
theorem rightConc_beside_mulVecGen (u : Eh × Gm → ℂ) (lam : Gs → ℂ) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ rightConcGen M K sort).submatrix id (Equiv.prodAssoc Eh Gm G0) *ᵥ
        (fun p => u p.1 * lam p.2.1) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM lam) *ᵥ u := by
  have hent : ∀ (m : Gm) (x : Gs) (y : strType q [true]),
      ∑ x₁ : Gs, ∑ x₂ : strType q [], rightConcGen M K sort m ((x, y), x₁, x₂) * lam x₁ = rM lam m (x, y) := by
    intro m x y
    have h := congrFun (strConcat_nilRight_mulVecGen M K sort (Pi.single (x, y) 1) lam) m
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, Prod.mk.injEq, ite_and] at h
    exact h
  funext ⟨e, m⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← hent m x y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

include L in
/-- **The insertion slides past the right action**: `(1 ⊗ m_r)(ι ⊗ 𝒩) = ι m_r` on `M ⊗ 𝒩`. -/
theorem cupIns_rightConcGen :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ rightConcGen M K sort).submatrix id (Equiv.prodAssoc Eh Gm G0) *
      (ιN ⊗ₖ (1 : Matrix G0 G0 ℂ)) = ιN * rightConcGen M K sort := by
  refine matrix_ext_prod2 fun x y => ?_
  obtain ⟨lam, hlam⟩ : ∃ lam : Gs → ℂ, lam = fun g => y (nilPt M sort g) := ⟨_, rfl⟩
  have hy : (fun p : Gm × G0 => x p.1 * y p.2) = fun p => x p.1 * lam p.2.1 := by
    subst hlam
    funext p
    obtain ⟨m, g, u⟩ := p
    cases u
    rfl
  have h2 : (ιN ⊗ₖ (1 : Matrix G0 G0 ℂ)) *ᵥ (fun p : Gm × G0 => x p.1 * lam p.2.1) =
      fun p => (ιN *ᵥ x) p.1 * lam p.2.1 := by
    have := kron_mulVec_prodVec ιN (1 : Matrix G0 G0 ℂ) x (fun r : G0 => lam r.1)
    rw [Matrix.one_mulVec] at this
    exact this
  rw [hy, ← Matrix.mulVec_mulVec, h2, rightConc_beside_mulVecGen, ← Matrix.mulVec_mulVec,
    strConcat_nilRight_mulVecGen M K sort x lam, Matrix.mulVec_mulVec x ιN, cupIns_rightGen (L := L), ← Matrix.mulVec_mulVec]

include L in
/-- `ι^* ⊗ H` slides past the insertion of the cup: `(ι^* ⊗ H M)(E ⊗ N) = N ι^*`. -/
theorem cupInsAdjH_slideGen :
    (cupInsAdjHGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ (cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id).submatrix
          (Equiv.prodAssoc Eh (Gm × Gh) Gm) id =
      (cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * ιNᴴ := by
  have hadj := congrArg conjTranspose (cupIns_rightConcGen (L := L) M K sort pc c)
  simp only [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one] at hadj
  rw [cupInsAdjHGen, cupInsNGen, disjoint_interchange, hadj, Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.mul_assoc]

variable {M K sort pc c} in
include L in
/-- **(64a) The Frobenius law of `E ⊗ M`**: `ι ι^* (E ⊗ 1) = (m ⊗ M)(E ⊗ ι)`, with `m = c^{-1/2} m_E`. -/
theorem cupIns_frobGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) :
    ιN * ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hm : hostMulGen M K sort pc * (E ⊗ₖ E) = hostMulGen M K sort pc := by
    rw [hostMulGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE]
  have step1 : (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        (E ⊗ₖ ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN)).submatrix (Equiv.prodAssoc Eh Eh Gm) id := by
    rw [← kron_kron_one_mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul, hm]
  have hEι : (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN =
      ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id := by
    rw [cupInsGen, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have step2 : (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id =
      ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * ιNᴴ) := by
    rw [step1, hEι, ← kron_kron_one_mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.smul_mul, host_split_adjGen (L := L) hQi hPi,
      show (E * εE * cupInsAdjHGen M K sort pc c) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (cupInsAdjHGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, cupInsAdjH_slideGen (L := L)]
  have hfin : ((E * εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      ((cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * ιNᴴ) =
      (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN * ιNᴴ := by
    rw [hEι, Matrix.mul_assoc]
  rw [step2, hfin, cupIns_cutGen hQi hPi hQh hPh, Matrix.mul_assoc ιN Pm, cupIns_adj_cutGen hQi hPi hQh hPh hEh,
    ← Matrix.mul_assoc]

local notation "βN" => capConGen M K sort pc c

/-- The normalised cap is left linear, on vectors read at the points of `𝒩`. -/
theorem normCapN_left_vecGen (v : Gh → ℂ) (x : Gm → ℂ) (η : Gs → ℂ) :
    (fun g => (aN *ᵥ fun r : Gh × Gm => (lH η *ᵥ v) r.1 * x r.2) (nilPt M sort g)) =
      (shoreFamily M).frameProd sort η (fun g => (aN *ᵥ fun r : Gh × Gm => v r.1 * x r.2) (nilPt M sort g)) := by
  have hv : (fun r : Gh × Gm => (lH η *ᵥ v) r.1 * x r.2) =
      (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => v r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, normCapN_leftGen, ← Matrix.mulVec_mulVec, ← listLeft_mulVec_frameProd]
  funext g
  simp only [Matrix.mulVec, dotProduct, adjLeft, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, sum_strNil,
    nil_one_entry, mul_one]

/-- The columns of the contraction through the host coordinates. -/
theorem capCon_colsGen {X₀ : Type} (A B : Matrix X₀ (Gh × Eh) ℂ)
    (h : A * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) = B * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE)) : A = B := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have e1 : ∀ X : Matrix X₀ (Gh × Eh) ℂ,
      X = X * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 A, h, ← e1]

/-- The product vector `v ⊗ ε(x ⊗ y)`. -/
theorem one_kron_conc_mulVecGen (v : Gh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) *ᵥ (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      fun p => v p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2 := by
  rw [kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) εE v (fun r => x r.1 * y r.2), Matrix.one_mulVec]

include L in
/-- **The contraction is left linear**: `β (l(η) ⊗ E) = l(η) β`. -/
theorem capCon_leftGen (η : Gs → ℂ) : βN * (lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) = lH η * βN := by
  refine capCon_colsGen M K sort _ _ ?_
  refine matrix_ext_prod3' fun v x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [one_kron_conc_mulVecGen, kron_mulVec_prodVec (lH η) (1 : Matrix Eh Eh ℂ) v (εE *ᵥ fun r => x r.1 * y r.2),
    Matrix.one_mulVec, capCon_mulVecGen (L := L), capCon_mulVecGen (L := L), normCapN_left_vecGen, adjLeft_mul,
    ← Matrix.mulVec_mulVec]

include L in
theorem capCon_adj_leftGen (η : Gs → ℂ) : βNᴴ * lH η = (lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) * βNᴴ :=
  adj_comm_left sort (lA := fun η => lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) (lB := lH)
    (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h))
    (fun η η' h => adjLeft_respects sort η η' h) βN (capCon_leftGen (L := L) M K sort pc c) η

variable {M K sort pc c} in
include L in
/-- **The contraction is cut to the host**: `β (H ⊗ E) = Q β`. -/
theorem capCon_cutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) = Qh * βN := by
  have hE : ∀ x y, E *ᵥ (εE *ᵥ fun r : Gm × Gh => x r.1 * y r.2) = εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concatGen, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  have hcutP : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hPa : ∀ (v : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) =
      aN *ᵥ fun r => v r.1 * x r.2 := by
    intro v x
    rw [show (fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun r => v r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutP]
  refine capCon_colsGen M K sort _ _ ?_
  refine matrix_ext_prod3' fun v x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [one_kron_conc_mulVecGen, kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) E v (εE *ᵥ fun r => x r.1 * y r.2),
    Matrix.one_mulVec, hE, capCon_mulVecGen (L := L), capCon_mulVecGen (L := L), hPa, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, adjLeft_adjRight_comm]

include L in
variable {M K sort pc c} in
theorem capCon_adj_cutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ = βNᴴ * Qh := by
  have := congrArg conjTranspose (capCon_cutGen (L := L) (M := M) (K := K) (c := c) hQi hPi)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hEh, hQh] at this

variable {M K sort pc c} in
include L in
/-- The contraction absorbs the cut of its first `H`: `β (Q ⊗ E) = β`. -/
theorem capCon_QcutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    βN * (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) = βN := by
  have hcutQ : aN * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hQa : ∀ (v : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) =
      aN *ᵥ fun r => v r.1 * x r.2 := by
    intro v x
    rw [show (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => v r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutQ]
  refine capCon_colsGen M K sort _ _ ?_
  refine matrix_ext_prod3' fun v x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [one_kron_conc_mulVecGen, kron_mulVec_prodVec Qh (1 : Matrix Eh Eh ℂ) v (εE *ᵥ fun r => x r.1 * y r.2),
    Matrix.one_mulVec, capCon_mulVecGen (L := L), capCon_mulVecGen (L := L), hQa]

include L in
variable {M K sort pc c} in
theorem capCon_adj_QcutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) :
    (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) * βNᴴ = βNᴴ := by
  have := congrArg conjTranspose (capCon_QcutGen (L := L) (M := M) (K := K) (c := c) hQi hPi)
  rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at this

/-- The left action of `𝒩` beside a vector of `H ⊗ E`. -/
theorem leftConc_beside_mulVecGen (u : Gh × Eh → ℂ) (lam : Gs → ℂ) :
    (leftConcGen M K sort ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc G0 Gh Eh).symm *ᵥ
        (fun p => lam p.1.1 * u p.2) = (lH lam ⊗ₖ (1 : Matrix Eh Eh ℂ)) *ᵥ u := by
  have hent : ∀ (h : Gh) (x : Gs) (y : strType q [false]),
      ∑ x₁ : Gs, leftConcGen M K sort h ((x₁, ()), x, y) * lam x₁ = lH lam h (x, y) := by
    intro h x y
    have e := congrFun (strConcat_nil_mulVec K sort [false] lam (Pi.single (x, y) 1)) h
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, Prod.mk.injEq, ite_and, sum_strNil] at e
    rw [← e]
    rfl
  set Lm := lH lam with hLm
  funext ⟨h, e⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sum_strNil]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hent h x y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

include L in
/-- **The adjoint of the contraction slides past the left action**: `(m_l ⊗ E)(𝒩 ⊗ β^*) = β^* m_l`. -/
theorem capCon_leftConcGen :
    (leftConcGen M K sort ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc G0 Gh Eh).symm *
      ((1 : Matrix G0 G0 ℂ) ⊗ₖ βNᴴ) = βNᴴ * leftConcGen M K sort := by
  refine matrix_ext_prod2 fun x y => ?_
  obtain ⟨lam, hlam⟩ : ∃ lam : Gs → ℂ, lam = fun g => x (nilPt M sort g) := ⟨_, rfl⟩
  have hx : (fun p : G0 × Gh => x p.1 * y p.2) = fun p => lam p.1.1 * y p.2 := by
    subst hlam
    funext p
    obtain ⟨⟨g, u⟩, h⟩ := p
    cases u
    rfl
  have h2 : ((1 : Matrix G0 G0 ℂ) ⊗ₖ βNᴴ) *ᵥ (fun p : G0 × Gh => lam p.1.1 * y p.2) =
      fun p => lam p.1.1 * (βNᴴ *ᵥ y) p.2 := by
    have := kron_mulVec_prodVec (1 : Matrix G0 G0 ℂ) βNᴴ (fun r : G0 => lam r.1) y
    rw [Matrix.one_mulVec] at this
    exact this
  have h3 : leftConcGen M K sort *ᵥ (fun p : G0 × Gh => lam p.1.1 * y p.2) = lH lam *ᵥ y :=
    strConcat_nil_mulVec K sort [false] lam y
  rw [hx, ← Matrix.mulVec_mulVec, h2, leftConc_beside_mulVecGen, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_mulVec y βNᴴ, capCon_adj_leftGen (L := L),
    ← Matrix.mulVec_mulVec]

include L in
/-- `(Φ ⊗ E)(H ⊗ (M ⊗ β^*)) = β^* Φ`, `Φ` the contraction before the host coordinates. -/
theorem capConN_slideGen :
    (capConNGen M K sort pc c ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh (Gm × Gh) Eh).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (mCapConGen M K sort pc c)ᴴ) = βNᴴ * capConNGen M K sort pc c := by
  rw [mCapConGen, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, capConNGen, disjoint_interchange',
    capCon_leftConcGen (L := L), Matrix.mul_assoc]

variable {M K sort pc c} in
include L in
/-- The adjoint of (64a) `e m = (M ⊗ β)(e ⊗ E)`: `m^* = (e^* ⊗ E)(M ⊗ β^*) ε^*`. -/
theorem hostMulN_adj_splitGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) :
    mNᴴ = ((E * εE) ⊗ₖ E) * (mCapConGen M K sort pc c)ᴴ * εEᴴ := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hEm : E * hostMulGen M K sort pc = hostMulGen M K sort pc := by
    rw [hostMulGen]
    simp only [← Matrix.mul_assoc, hEE]
  have hmE : (hostMulGen M K sort pc)ᴴ * E = (hostMulGen M K sort pc)ᴴ := by
    have := congrArg conjTranspose hEm
    rwa [conjTranspose_mul, hEh] at this
  have hs : star ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have hc := congrArg conjTranspose (host_contractGen (L := L) (c := c) hp hQi hPi)
  simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose, hEh,
    hs] at hc
  rw [conjTranspose_smul, hs, ← hmE, ← Matrix.mul_one ((hostMulGen M K sort pc)ᴴ * E), ← hco, ← Matrix.mul_assoc,
    ← Matrix.smul_mul, Matrix.mul_assoc _ E εE, hc]

variable {M K sort pc c} in
include L in
/-- **(64a) The Frobenius law of `H ⊗ E`**: `(H ⊗ E) β^* β = (β ⊗ E)(H ⊗ m^*)`, with `m = c^{-1/2} m_E`. -/
theorem capCon_frobGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ * βN =
      (βN ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
  have hβ : βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * εE)) = Qh * capConNGen M K sort pc c := by
    rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * εE)) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, capCon_cutGen (L := L) hQi hPi, Matrix.mul_assoc,
      capCon_absorbGen (L := L)]
  have hsplit : ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((E * εE) ⊗ₖ E) * (mCapConGen M K sort pc c)ᴴ * εEᴴ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((E * εE) ⊗ₖ E)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (mCapConGen M K sort pc c)ᴴ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hostMulN_adj_splitGen (L := L) hp hQi hPi hEh, hsplit, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_sub_mul_one_kron, hβ,
    show (Qh * capConNGen M K sort pc c) ⊗ₖ E = (Qh ⊗ₖ E) * (capConNGen M K sort pc c ⊗ₖ (1 : Matrix Eh Eh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc (Qh ⊗ₖ E),
    capConN_slideGen (L := L), Matrix.mul_assoc (Qh ⊗ₖ E) (βNᴴ * capConNGen M K sort pc c), Matrix.mul_assoc βNᴴ (capConNGen M K sort pc c),
    ← capCon_eqGen M K sort pc c,
    show Qh ⊗ₖ E = ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) (βNᴴ * βN),
    ← Matrix.mul_assoc (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) βNᴴ βN, capCon_adj_QcutGen (L := L) hQi hPi hQh, ← Matrix.mul_assoc]

end Shores

end SymPlGH.Paper.Section15Steps
