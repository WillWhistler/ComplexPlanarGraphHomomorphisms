module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Centres
public import SymPlGH.Paper.Section15StepsLiftsCapGen
public import SymPlGH.Paper.Section15StepsLiftsHostCoordsGen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyCoordsGen
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobeniusGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaMapsGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaModuleGen
public import SymPlGH.Paper.Section15StepsLiftsOfMapsGen
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43, rule (L3): the centre of the host is the centre of the list algebra

At a place `p_c` of the distinguished classes the host `E = M ⊗_𝒩 H` acts on the leg `M = l(p_c)(𝒩 ⊗ V)` by
`hostAct`, `e ⊗ x ↦ c^{1/2} P ι^*(e ⊗ x)`, with the insertion `ι` of the cup (Lemma 15.43(iv)); on the vectors
`ε(x₁ ⊗ y)` of the host it is `x ↦ x₁ ev(y ⊗ x)`, the cap of the leg acting from the right
(`hostAct_concat`). The product of the host is read off this action (`hostMul_act`); the action is
multiplicative (`hostAct_mul`), right linear (`hostAct_right`), faithful on the host (`hostAct_faithful`), and the
unit acts by `P` (`hostAct_unit`). A central element `y` of `𝒩` acts through `ŷ = r₁(y) u_E` by its right
action (`hostAct_hostHat`), the right action of `𝒩` on `M` being faithful (`rightAct_faithful`). Hence
`y ↦ ŷ` is an isomorphism of the two centres (`hostHat_centres_shore`).
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

section Act

variable (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "aN" => normCapNGen (K := K) M sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "ιN" => cupInsGen (K := K) M sort pc c
local notation "lcap" => legCap K sort pc

/-- **The action of the host on the leg `M`**: `e ⊗ x ↦ c^{1/2} P ι^*(e ⊗ x)`. -/
def hostActGen : Matrix Gm (Eh × Gm) ℂ := ((Real.sqrt c : ℝ) : ℂ) • (Pm * (cupInsGen (K := K) M sort pc c)ᴴ)

variable {M K sort pc c}

/-- **The action of a vector `ε(x₁ ⊗ y)` of the host**: `x ↦ (P x₁) ev(y ⊗ x)`. -/
theorem hostAct_concatGen (hc : 0 < c) (x₁ x : Gm → ℂ) (y : Gh → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * x p.2) =
      rM (lcap *ᵥ fun u => y u.1 * x u.2) *ᵥ (Pm *ᵥ x₁) := by
  have hlam : (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x r.2) (nilPt M sort g)) =
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (lcap *ᵥ fun u => y u.1 * x u.2) := by
    funext g
    simp only [normCapNGen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum, mul_assoc]
  have hs : ((Real.sqrt c : ℝ) : ℂ) * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one]
  unfold hostActGen
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, cupIns_adj_mulVecGen (K := K), hlam, adjRight_smul_vec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, hs, one_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adjLeft_adjRight_comm]

/-- The right action is additive in the list. -/
theorem rM_subGen (η η' : Gs → ℂ) : rM (η - η') = rM η - rM η' := by
  ext p p'
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

theorem rM_addGen (η η' : Gs → ℂ) : rM (η + η') = rM η + rM η' := by
  ext p p'
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

theorem rM_zeroGen : rM (0 : Gs → ℂ) = 0 := by
  have h := rM_subGen (K := K) (M := M) (sort := sort) (0 : Gs → ℂ) 0
  rw [sub_self, sub_self] at h
  exact h

theorem rM_sumGen {ι : Type} (s : Finset ι) (f : ι → Gs → ℂ) : rM (∑ i ∈ s, f i) = ∑ i ∈ s, rM (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, rM_zeroGen (K := K)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rM_addGen (K := K), ih]

/-- **The right action of the list obtained by a matrix, applied to a vector, is linear in the argument.** -/
theorem rM_mulVec_linearGen {Xt : Type} [Fintype Xt] [DecidableEq Xt] (A : Matrix Gs Xt ℂ) (v : Xt → ℂ) (z : Gm → ℂ) :
    rM (A *ᵥ v) *ᵥ z = ∑ r, v r • (rM (A *ᵥ (Pi.single r (1 : ℂ) : Xt → ℂ)) *ᵥ z) := by
  have hv : v = ∑ r, v r • (Pi.single r (1 : ℂ) : Xt → ℂ) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [hv]
  rw [Matrix.mulVec_sum, rM_sumGen (K := K), Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_smul, adjRight_smul_vec, Matrix.smul_mulVec]

/-- **The right action of the list algebra on `M` cancels**: a vector killed by the right action of every
`ev(y ⊗ x)` is zero. -/
theorem rightAct_cancelGen (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (z : Gm → ℂ)
    (h : ∀ (y : Gh → ℂ) (x : Gm → ℂ), rM (lcap *ᵥ fun u => y u.1 * x u.2) *ᵥ z = 0) : z = 0 := by
  have hN : ∀ r : Gh × Gm, rM (lcap *ᵥ (Pi.single r (1 : ℂ) : Gh × Gm → ℂ)) *ᵥ z = 0 := by
    intro r
    have hs : (Pi.single r (1 : ℂ) : Gh × Gm → ℂ) =
        fun u => (Pi.single r.1 (1 : ℂ) : Gh → ℂ) u.1 * (Pi.single r.2 (1 : ℂ) : Gm → ℂ) u.2 := by
      funext u
      obtain ⟨a, b⟩ := u
      obtain ⟨a', b'⟩ := r
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [Pi.single_apply, h1, h2]
    rw [hs, h]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hu : lcap *ᵥ (lcapᴴ *ᵥ (shoreFamily M).frameUnit sort) = (c : ℂ) • (shoreFamily M).frameUnit sort := by
    rw [Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e := rM_mulVec_linearGen (K := K) lcap (lcapᴴ *ᵥ (shoreFamily M).frameUnit sort) z
  simp only [hN, smul_zero, Finset.sum_const_zero] at e
  rw [hu, adjRight_smul_vec, adjRight_unit, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  exact (smul_eq_zero.mp e).resolve_left hc0

/-- `ev (1 ⊗ P) = ev`. -/
theorem legCap_cutP_matGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
  conv_lhs => rw [← legCap_cutGen (K := K) M sort pc hQi hPi]
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cutGen (K := K) M sort pc hQi hPi]

theorem legCap_cutPGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (y : Gh → ℂ) (x : Gm → ℂ) :
    lcap *ᵥ (fun u : Gh × Gm => y u.1 * (Pm *ᵥ x) u.2) = lcap *ᵥ fun u => y u.1 * x u.2 := by
  have k : (fun u : Gh × Gm => y u.1 * (Pm *ᵥ x) u.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun u => y u.1 * x u.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [k, Matrix.mulVec_mulVec, legCap_cutP_matGen (K := K) hQi hPi]

/-- **The right action of the list algebra on `M` is faithful** (15.listfull). -/
theorem rightAct_faithfulGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (k : Gs → ℂ) (h : rM k * Pm = 0) : k = 0 := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 : listRight (shoreFamily M) sort k * lcap = 0 := by
    rw [← legCap_rightGen (K := K) (L := L) M sort pc k, ← legCap_cutP_matGen (K := K) hQi hPi, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, adjLeft_adjRight_comm, h, Matrix.kronecker_zero, Matrix.mul_zero]
  have h2 : listRight (shoreFamily M) sort k = 0 := by
    have e : listRight (shoreFamily M) sort k * (lcap * lcapᴴ) = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
    rw [hgram, Matrix.mul_smul, Matrix.mul_one] at e
    exact (smul_eq_zero.mp e).resolve_left hc0
  have e := listRight_mulVec_frameProd M sort k ((shoreFamily M).frameUnit sort)
  rw [h2, Matrix.zero_mulVec, frameProd_unit_left'] at e
  exact e.symm

/-- The action lands in `M`. -/
theorem legM_hostActGen (hPi : Pm * Pm = Pm) : Pm * hostActGen (K := K) M sort pc c = hostActGen (K := K) M sort pc c := by
  unfold hostActGen
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPi]

theorem legM_hostAct_vecGen (hPi : Pm * Pm = Pm) (v : Eh × Gm → ℂ) :
    Pm *ᵥ (hostActGen (K := K) M sort pc c *ᵥ v) = hostActGen (K := K) M sort pc c *ᵥ v := by
  rw [Matrix.mulVec_mulVec, legM_hostActGen (K := K) hPi]

/-- **The action is cut by the host**: `act (E ⊗ 1) = act`. -/
theorem hostAct_cutEGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) :
    hostActGen (K := K) M sort pc c * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) = hostActGen (K := K) M sort pc c := by
  have h := cupIns_cutGen (K := K) (M := M) (sort := sort) (pc := pc) (c := c) hQi hPi hQh hPh
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hEh, hPh] at h'
  unfold hostActGen
  rw [Matrix.smul_mul, Matrix.mul_assoc, h', ← Matrix.mul_assoc, hPi]

theorem hostAct_cutE_vecGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E)
    (e : Eh → ℂ) (x : Gm → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => (E *ᵥ e) p.1 * x p.2) = hostActGen (K := K) M sort pc c *ᵥ (fun p => e p.1 * x p.2) := by
  conv_rhs => rw [← hostAct_cutEGen (K := K) hQi hPi hQh hPh hEh]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec E (1 : Matrix Gm Gm ℂ) e x).trans (by rw [Matrix.one_mulVec])).symm

/-- `(ε ⊗ 1)` on a product vector. -/
theorem concat_kron_one_vecGen {W : Type} [Fintype W] [DecidableEq W] (x₁ : Gm → ℂ) (y : Gh → ℂ) (z : W → ℂ) :
    (εE ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ (fun p : (Gm × Gh) × W => (x₁ p.1.1 * y p.1.2) * z p.2) =
      fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * z p.2 :=
  (kron_mulVec_prodVec εE (1 : Matrix W W ℂ) (fun r : Gm × Gh => x₁ r.1 * y r.2) z).trans (by rw [Matrix.one_mulVec])

/-- **The action is cut by `P` on the acted vector**: `act (1 ⊗ P) = act`. -/
theorem hostAct_cutPGen (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    hostActGen (K := K) M sort pc c * ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) = hostActGen (K := K) M sort pc c := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  refine eq_of_mul_coiso_left εE hco _ _ ?_
  refine matrix_ext_prod3l fun x₁ y x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, concat_kron_one_vecGen (K := K)]
  have k : ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * x p.2) =
      fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * (Pm *ᵥ x) p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) Pm _ x).trans (by rw [Matrix.one_mulVec])
  rw [k, hostAct_concatGen (K := K) hc, hostAct_concatGen (K := K) hc, legCap_cutPGen (K := K) hQi hPi]

theorem hostAct_cutP_vecGen (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (e : Eh → ℂ) (x : Gm → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => e p.1 * (Pm *ᵥ x) p.2) = hostActGen (K := K) M sort pc c *ᵥ (fun p => e p.1 * x p.2) := by
  conv_rhs => rw [← hostAct_cutPGen (K := K) hc hQi hPi]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) Pm e x).trans (by rw [Matrix.one_mulVec])).symm

/-- **The product of the host, read through the action**, as matrices. -/
theorem hostMul_act_matGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hQi : Qh * Qh = Qh) :
    hostMulGen (K := K) M sort pc * ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) =
      E * εE * ((hostActGen (K := K) M sort pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm) := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  refine eq_of_mul_coiso_left εE hco _ _ ?_
  refine matrix_ext_prod4 fun x₁ y₁ x y => ?_
  set e₁ := εE *ᵥ fun r => x₁ r.1 * y₁ r.2 with he₁
  have hv : (εE ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) *ᵥ
      (fun p : (Gm × Gh) × (Gm × Gh) => (x₁ p.1.1 * y₁ p.1.2) * (x p.2.1 * y p.2.2)) =
      fun p => e₁ p.1 * (x p.2.1 * y p.2.2) :=
    (kron_mulVec_prodVec εE (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) (fun r : Gm × Gh => x₁ r.1 * y₁ r.2)
      (fun r => x r.1 * y r.2)).trans (by rw [Matrix.one_mulVec])
  have hL : ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) *ᵥ (fun p : Eh × (Gm × Gh) => e₁ p.1 * (x p.2.1 * y p.2.2)) =
      fun p => e₁ p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) εE e₁ (fun r => x r.1 * y r.2)).trans (by rw [Matrix.one_mulVec])
  have hR : (hostActGen (K := K) M sort pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm *ᵥ
      (fun p : Eh × (Gm × Gh) => e₁ p.1 * (x p.2.1 * y p.2.2)) =
      fun r => (hostActGen (K := K) M sort pc c *ᵥ fun p => e₁ p.1 * x p.2) r.1 * y r.2 := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have hw : ((fun p : Eh × (Gm × Gh) => e₁ p.1 * (x p.2.1 * y p.2.2)) ∘
        ⇑(Equiv.prodAssoc Eh Gm Gh).symm.symm) = fun p : (Eh × Gm) × Gh => (e₁ p.1.1 * x p.1.2) * y p.2 := by
      funext p; simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply, mul_assoc]
    rw [hw]
    exact (kron_mulVec_prodVec (hostActGen (K := K) M sort pc c) (1 : Matrix Gh Gh ℂ) (fun p : Eh × Gm => e₁ p.1 * x p.2) y).trans
      (by rw [Matrix.one_mulVec])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hR,
    he₁, hostMul_concatGen (K := K) (L := L), hostAct_concatGen (K := K) hc, ← Matrix.mulVec_mulVec _ E εE, returning_host_concat_mulVecGen (K := K),
    returning_host_concat_mulVecGen (K := K), Matrix.mulVec_mulVec y Qh Qh, hQi]

/-- **The product of the host, read through the action**: `m_E (w ⊗ ε(x ⊗ y)) = E ε(act(w ⊗ x) ⊗ y)`. -/
theorem hostMul_actGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hQi : Qh * Qh = Qh) (w : Eh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    hostMulGen (K := K) M sort pc *ᵥ (fun p => w p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2) =
      E *ᵥ (εE *ᵥ fun r => (hostActGen (K := K) M sort pc c *ᵥ fun p => w p.1 * x p.2) r.1 * y r.2) := by
  have k := congrArg (fun A => A *ᵥ fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2))
    (hostMul_act_matGen (K := K) (L := L) (M := M) (sort := sort) (pc := pc) (c := c) hc hQi)
  have hL : ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) *ᵥ (fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2)) =
      fun p => w p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) εE w (fun r => x r.1 * y r.2)).trans (by rw [Matrix.one_mulVec])
  have hR : (hostActGen (K := K) M sort pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm *ᵥ
      (fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2)) =
      fun r => (hostActGen (K := K) M sort pc c *ᵥ fun p => w p.1 * x p.2) r.1 * y r.2 := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have hw : ((fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2)) ∘
        ⇑(Equiv.prodAssoc Eh Gm Gh).symm.symm) = fun p : (Eh × Gm) × Gh => (w p.1.1 * x p.1.2) * y p.2 := by
      funext p; simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply, mul_assoc]
    rw [hw]
    exact (kron_mulVec_prodVec (hostActGen (K := K) M sort pc c) (1 : Matrix Gh Gh ℂ) (fun p : Eh × Gm => w p.1 * x p.2) y).trans
      (by rw [Matrix.one_mulVec])
  simp only at k
  rw [← Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR] at k
  exact k

/-- **The action is multiplicative**: `act(m_E(e₁ ⊗ e₂) ⊗ x) = act(e₁ ⊗ act(e₂ ⊗ x))`. -/
theorem hostAct_mulGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (e₁ e₂ : Eh → ℂ) (x : Gm → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => (hostMulGen (K := K) M sort pc *ᵥ fun r => e₁ r.1 * e₂ r.2) p.1 * x p.2) =
      hostActGen (K := K) M sort pc c *ᵥ (fun p => e₁ p.1 * (hostActGen (K := K) M sort pc c *ᵥ fun r => e₂ r.1 * x r.2) p.2) := by
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hsinv : s * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [hs, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one]
  have k := congrArg (fun A => A *ᵥ fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2)
    (cupIns_coassocGen (K := K) (L := L) (M := M) (sort := sort) (pc := pc) (c := c) hp hQi hPi)
  simp only at k
  have hL : ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen (K := K) M sort pc) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
      (fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2) =
      fun p => (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMulGen (K := K) M sort pc *ᵥ fun r => e₁ r.1 * e₂ r.2)) p.1 * x p.2 := by
    exact (kron_mulVec_prodVec _ (1 : Matrix Gm Gm ℂ) (fun r : Eh × Eh => e₁ r.1 * e₂ r.2) x).trans
      (by rw [Matrix.one_mulVec, Matrix.smul_mulVec])
  have hR : ((1 : Matrix Eh Eh ℂ) ⊗ₖ (cupInsGen (K := K) M sort pc c)ᴴ).submatrix id (Equiv.prodAssoc Eh Eh Gm) *ᵥ
      (fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2) =
      fun p => e₁ p.1 * ((cupInsGen (K := K) M sort pc c)ᴴ *ᵥ fun r => e₂ r.1 * x r.2) p.2 := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have hw : ((fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2) ∘ ⇑(Equiv.prodAssoc Eh Eh Gm).symm) =
        fun p : Eh × (Eh × Gm) => e₁ p.1 * (e₂ p.2.1 * x p.2.2) := by
      funext p; simp only [Function.comp, Equiv.prodAssoc_symm_apply, mul_assoc]
    rw [hw]
    exact (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) (cupInsGen (K := K) M sort pc c)ᴴ e₁ (fun r : Eh × Gm => e₂ r.1 * x r.2)).trans
      (by rw [Matrix.one_mulVec])
  simp only [← Matrix.mulVec_mulVec] at k
  rw [hL, hR] at k
  -- the left side
  have hmul : hostMulGen (K := K) M sort pc *ᵥ (fun r => e₁ r.1 * e₂ r.2) =
      s • ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMulGen (K := K) M sort pc *ᵥ fun r => e₁ r.1 * e₂ r.2))) := by
    rw [smul_smul, hsinv, one_smul]
  have hact : ∀ v : Eh × Gm → ℂ, hostActGen (K := K) M sort pc c *ᵥ v = s • (Pm *ᵥ ((cupInsGen (K := K) M sort pc c)ᴴ *ᵥ v)) := by
    intro v; unfold hostActGen; rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hmul, prodVec_smul_left, Matrix.mulVec_smul, hact, k]
  -- the right side
  have hin : hostActGen (K := K) M sort pc c *ᵥ (fun r => e₂ r.1 * x r.2) =
      Pm *ᵥ (s • ((cupInsGen (K := K) M sort pc c)ᴴ *ᵥ fun r => e₂ r.1 * x r.2)) := by
    rw [hact, Matrix.mulVec_smul]
  rw [hin, hostAct_cutP_vecGen (K := K) hc hQi hPi, prodVec_smul_right, Matrix.mulVec_smul, hact]

/-- **The action is right linear**: `act(e ⊗ r(η) x) = r(η) act(e ⊗ x)`. -/
theorem hostAct_rightGen (L : LegPlaceLaws K sort pc) (η : Gs → ℂ) :
    hostActGen (K := K) M sort pc c * ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM η) = rM η * hostActGen (K := K) M sort pc c := by
  obtain ⟨η₁, h₁⟩ := adjRight_star sort (KindCharts.strCarrier K [true]) η
  have h := congrArg conjTranspose (cupIns_rightGen (K := K) (L := L) M sort pc c η₁)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ← h₁,
    conjTranspose_conjTranspose] at h
  unfold hostActGen
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, adjLeft_adjRight_comm,
    Matrix.mul_assoc]

theorem hostAct_right_vecGen (L : LegPlaceLaws K sort pc) (η : Gs → ℂ) (e : Eh → ℂ) (x : Gm → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => e p.1 * (rM η *ᵥ x) p.2) = rM η *ᵥ (hostActGen (K := K) M sort pc c *ᵥ fun p => e p.1 * x p.2) := by
  rw [Matrix.mulVec_mulVec, ← hostAct_rightGen (K := K) (L := L), ← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) (rM η) e x).trans (by rw [Matrix.one_mulVec])).symm

/-- **The action cancels on the host**: if `E ε(a ⊗ y) = E ε(b ⊗ y)` for every `y`, then `P a = P b`. -/
theorem hostAct_cancelGen (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (a b : Gm → ℂ)
    (h : ∀ y : Gh → ℂ, E *ᵥ (εE *ᵥ fun r => a r.1 * y r.2) = E *ᵥ (εE *ᵥ fun r => b r.1 * y r.2)) :
    Pm *ᵥ a = Pm *ᵥ b := by
  have key : ∀ (y : Gh → ℂ) (x : Gm → ℂ), rM (lcap *ᵥ fun u => y u.1 * x u.2) *ᵥ (Pm *ᵥ a - Pm *ᵥ b) = 0 := by
    intro y x
    have e : hostActGen (K := K) M sort pc c *ᵥ (fun p => (E *ᵥ (εE *ᵥ fun r => a r.1 * y r.2)) p.1 * x p.2) =
        hostActGen (K := K) M sort pc c *ᵥ (fun p => (E *ᵥ (εE *ᵥ fun r => b r.1 * y r.2)) p.1 * x p.2) := by rw [h y]
    rw [hostAct_cutE_vecGen (K := K) hQi hPi hQh hPh hEh, hostAct_cutE_vecGen (K := K) hQi hPi hQh hPh hEh, hostAct_concatGen (K := K) hc,
      hostAct_concatGen (K := K) hc] at e
    rw [Matrix.mulVec_sub, e, sub_self]
  exact sub_eq_zero.mp (rightAct_cancelGen (K := K) hc hgram _ key)

/-- **The unit of the host acts by `P`.** -/
theorem hostAct_unitGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (x : Gm → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => hostUnitGen (K := K) M sort pc p.1 * x p.2) = Pm *ᵥ x := by
  have h := hostAct_cancelGen (K := K) hc hgram hQi hPi hQh hPh hEh (hostActGen (K := K) M sort pc c *ᵥ fun p => hostUnitGen (K := K) M sort pc p.1 * x p.2) x
    (fun y => by
      rw [← hostMul_actGen (K := K) (L := L) hc hQi, hostMul_unit_leftGen (K := K) (L := L) M sort pc hp])
  rwa [legM_hostAct_vecGen (K := K) hPi] at h

/-- **The action is faithful on the host**: a vector of the host acting by zero is zero. -/
theorem hostAct_faithfulGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (e : Eh → ℂ) (he : E *ᵥ e = e) (h : ∀ x : Gm → ℂ, hostActGen (K := K) M sort pc c *ᵥ (fun p => e p.1 * x p.2) = 0) :
    e = 0 := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  set v := εEᴴ *ᵥ hostUnitGen (K := K) M sort pc
  have hu : εE *ᵥ v = hostUnitGen (K := K) M sort pc := by rw [Matrix.mulVec_mulVec, hco, Matrix.one_mulVec]
  have hz := kron_assoc_mulVec_zero (hostActGen (K := K) M sort pc c) e h v
  have k := congrArg (fun A => A *ᵥ fun p : Eh × (Gm × Gh) => e p.1 * v p.2)
    (hostMul_act_matGen (K := K) (L := L) (M := M) (sort := sort) (pc := pc) (c := c) hc hQi)
  simp only at k
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero,
    Matrix.mulVec_zero] at k
  have hk : ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) *ᵥ (fun p : Eh × (Gm × Gh) => e p.1 * v p.2) =
      fun p => e p.1 * hostUnitGen (K := K) M sort pc p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) εE e v).trans (by rw [Matrix.one_mulVec, hu])
  rw [hk, hostMul_unit_rightGen (K := K) (L := L) M sort pc hp, he] at k
  exact k

/-- The junction action of a central element commutes with the projection onto a string returning to the place. -/
theorem junctionAt_returning_comm'Gen (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    junctionAt K sort S S' h y * returning K sort pc T =
      returning K sort pc T * junctionAt K sort S S' h y := by
  subst h
  change junctionAction K sort S S' y *
      (adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) pc) =
    adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort (K.strCarrier (S ++ S')) pc *
      junctionAction K sort S S' y
  rw [← Matrix.mul_assoc, junctionAction_adjLeft_comm, Matrix.mul_assoc, junctionAction_adjRight_commGen (K := K) S S' y hy,
    Matrix.mul_assoc]

/-- **A central element acts through `ŷ` by its right action**: `act (J_y ⊗ 1) = r(y) act`. -/
theorem hostAct_junctionGen (hc : 0 < c) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    hostActGen (K := K) M sort pc c * (junctionAt K sort [true] [false] (T := padded []) rfl y ⊗ₖ
      (1 : Matrix Gm Gm ℂ)) = rM y * hostActGen (K := K) M sort pc c := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hJ : junctionAt K sort [true] [false] (T := padded []) rfl y * εE = εE * (rM y ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    strConcat_junction (K := K) [true] [false] y hy
  refine eq_of_mul_coiso_left εE hco _ _ ?_
  refine matrix_ext_prod3l fun x₁ y₁ x => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [concat_kron_one_vecGen (K := K)]
  have k : (junctionAt K sort [true] [false] (T := padded []) rfl y ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
      (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * x p.2) =
      fun p => (εE *ᵥ fun r => (rM y *ᵥ x₁) r.1 * y₁ r.2) p.1 * x p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [k, hostAct_concatGen (K := K) hc, hostAct_concatGen (K := K) hc]
  have hm : ∀ kk : Gs → ℂ, rM kk * (Pm * rM y) = rM y * (rM kk * Pm) := by
    intro kk
    rw [adjLeft_adjRight_comm, ← Matrix.mul_assoc, ← adjRight_mul, hy, adjRight_mul, Matrix.mul_assoc]
  simp only [Matrix.mulVec_mulVec, hm]

/-- `ŷ` lies in the host, for a central element `y`. -/
theorem host_hostHatGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    E *ᵥ hostHatGen (K := K) M sort pc y = hostHatGen (K := K) M sort pc y := by
  unfold hostHatGen
  rw [Matrix.mulVec_mulVec, ← junctionAt_returning_comm'Gen (K := K) (T := padded []) [true] [false] rfl y hy, ← Matrix.mulVec_mulVec]
  congr 1
  rw [hostUnitGen, Matrix.mulVec_mulVec, host_idemGen (K := K) M sort pc hp]

/-- **`ŷ` acts on `M` by the right action of `y`**, for a central element `y`. -/
theorem hostAct_hostHatGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) (x : Gm → ℂ) :
    hostActGen (K := K) M sort pc c *ᵥ (fun p => hostHatGen (K := K) M sort pc y p.1 * x p.2) = rM y *ᵥ (Pm *ᵥ x) := by
  have k : (fun p : Eh × Gm => hostHatGen (K := K) M sort pc y p.1 * x p.2) =
      (junctionAt K sort [true] [false] (T := padded []) rfl y ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
        fun p => hostUnitGen (K := K) M sort pc p.1 * x p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]; rfl
  rw [k, Matrix.mulVec_mulVec, hostAct_junctionGen (K := K) hc y hy, ← Matrix.mulVec_mulVec,
    hostAct_unitGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh]


/-- The product of the host lands in the host. -/
theorem host_hostMulGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (v : Eh × Eh → ℂ) :
    E *ᵥ (hostMulGen (K := K) M sort pc *ᵥ v) = hostMulGen (K := K) M sort pc *ᵥ v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  unfold hostMulGen
  simp only [← Matrix.mul_assoc]
  rw [host_idemGen (K := K) M sort pc hp]

/-- The product of the host does not see the cut by the host of its first factor. -/
theorem hostMul_cut_leftGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (a b : Eh → ℂ) :
    hostMulGen (K := K) M sort pc *ᵥ (fun p => (E *ᵥ a) p.1 * b p.2) = hostMulGen (K := K) M sort pc *ᵥ (fun p => a p.1 * b p.2) := by
  have hm : hostMulGen (K := K) M sort pc * (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) = hostMulGen (K := K) M sort pc := by
    unfold hostMulGen
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, host_idemGen (K := K) M sort pc hp, Matrix.mul_one]
  conv_rhs => rw [← hm]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec E (1 : Matrix Eh Eh ℂ) a b).trans (by rw [Matrix.one_mulVec])).symm

/-- Two vectors of the host that act alike are equal. -/
theorem host_eq_of_actGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (e₁ e₂ : Eh → ℂ) (h₁ : E *ᵥ e₁ = e₁) (h₂ : E *ᵥ e₂ = e₂)
    (h : ∀ x : Gm → ℂ, hostActGen (K := K) M sort pc c *ᵥ (fun p => e₁ p.1 * x p.2) = hostActGen (K := K) M sort pc c *ᵥ (fun p => e₂ p.1 * x p.2)) :
    e₁ = e₂ := by
  refine sub_eq_zero.mp (hostAct_faithfulGen (K := K) (L := L) hc hp hQi (e₁ - e₂) (by rw [Matrix.mulVec_sub, h₁, h₂]) fun x => ?_)
  rw [prodVec_sub_left, Matrix.mulVec_sub, h, sub_self]

/-- **`y ↦ ŷ` is an isomorphism of the centres** (Lemma 15.43, (L3)), from the laws of the action of the host. -/
theorem hostHat_centres_of_lawsGen (L : LegPlaceLaws K sort pc) (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) : hostHat_centresGen (K := K) M sort pc := by
  have hPv : ∀ z : Gm → ℂ, Pm *ᵥ (Pm *ᵥ z) = Pm *ᵥ z := fun z => by rw [Matrix.mulVec_mulVec, hPi]
  have hPr : ∀ (k : Gs → ℂ) (z : Gm → ℂ), Pm *ᵥ (rM k *ᵥ z) = rM k *ᵥ (Pm *ᵥ z) := fun k z => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adjLeft_adjRight_comm]
  refine ⟨fun y hy => ⟨host_hostHatGen (K := K) hp y hy, fun h' hh' => ?_⟩, fun y y' hy hy' => ?_, fun h hh => ?_⟩
  · -- `ŷ` is central
    refine host_eq_of_actGen (K := K) (L := L) hc hp hQi _ _ (host_hostMulGen (K := K) hp _) (host_hostMulGen (K := K) hp _) fun x => ?_
    rw [hostAct_mulGen (K := K) (L := L) hc hp hQi hPi, hostAct_mulGen (K := K) (L := L) hc hp hQi hPi, hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh y hy,
      hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh y hy, legM_hostAct_vecGen (K := K) hPi, hostAct_right_vecGen (K := K) (L := L),
      hostAct_cutP_vecGen (K := K) hc hQi hPi]
  · -- multiplicativity
    have hyy : ∀ η, (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort y y') η =
        (shoreFamily M).frameProd sort η ((shoreFamily M).frameProd sort y y') := by
      intro η
      rw [frameProd_assoc', hy', ← frameProd_assoc', hy, frameProd_assoc']
    refine host_eq_of_actGen (K := K) (L := L) hc hp hQi _ _ (host_hostHatGen (K := K) hp _ hyy) (host_hostMulGen (K := K) hp _) fun x => ?_
    rw [hostAct_mulGen (K := K) (L := L) hc hp hQi hPi, hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh _ hyy,
      hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh y' hy', hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh y hy,
      hPr, hPv, Matrix.mulVec_mulVec (Pm *ᵥ x) (rM y) (rM y'), ← adjRight_mul, hy' y]
  · -- the inverse map
    obtain ⟨hhE, hcen⟩ := hh
    set ins : Matrix (Eh × Gm) Gm ℂ := Matrix.of fun p m => h p.1 * if p.2 = m then 1 else 0 with hins
    have hinsv : ∀ x : Gm → ℂ, ins *ᵥ x = fun p => h p.1 * x p.2 := by
      intro x; funext p
      simp only [hins, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    set Th := hostActGen (K := K) M sort pc c * ins with hTh
    have hThv : ∀ x, Th *ᵥ x = hostActGen (K := K) M sort pc c *ᵥ (fun p => h p.1 * x p.2) := fun x => by
      rw [hTh, ← Matrix.mulVec_mulVec, hinsv]
    clear_value Th
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    -- the commutation with the action on product vectors
    have hcomm : ∀ (z : Gm → ℂ), Pm *ᵥ z = z → ∀ w : Gh × Gm → ℂ,
        rM (lcap *ᵥ (((1 : Matrix Gh Gh ℂ) ⊗ₖ Th) *ᵥ w)) *ᵥ z = Th *ᵥ (rM (lcap *ᵥ w) *ᵥ z) := by
      intro z hz w
      have hprod : ∀ (y₁ : Gh → ℂ) (x₁ : Gm → ℂ),
          rM (lcap *ᵥ fun u => y₁ u.1 * (Th *ᵥ x₁) u.2) *ᵥ z = Th *ᵥ (rM (lcap *ᵥ fun u => y₁ u.1 * x₁ u.2) *ᵥ z) := by
        intro y₁ x₁
        have e1 := hostAct_concatGen (K := K) (M := M) (sort := sort) (pc := pc) hc z (Th *ᵥ x₁) y₁
        have e2 := hostAct_concatGen (K := K) (M := M) (sort := sort) (pc := pc) hc z x₁ y₁
        rw [hz] at e1 e2
        rw [← e1, ← e2, hThv, ← hostAct_mulGen (K := K) (L := L) hc hp hQi hPi, ← hostMul_cut_leftGen (K := K) hp,
          ← hcen _ (by rw [Matrix.mulVec_mulVec, host_idemGen (K := K) M sort pc hp]), hostAct_mulGen (K := K) (L := L) hc hp hQi hPi,
          hostAct_cutE_vecGen (K := K) hQi hPi hQh hPh hEh, hThv]
      have hsingle : ∀ r : Gh × Gm, (Pi.single r (1 : ℂ) : Gh × Gm → ℂ) =
          fun u => (Pi.single r.1 (1 : ℂ) : Gh → ℂ) u.1 * (Pi.single r.2 (1 : ℂ) : Gm → ℂ) u.2 := by
        intro r; funext u
        obtain ⟨a, b⟩ := u
        obtain ⟨a', b'⟩ := r
        by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [Pi.single_apply, h1, h2]
      rw [Matrix.mulVec_mulVec, rM_mulVec_linearGen (K := K), rM_mulVec_linearGen (K := K), Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hsingle,
        show ((1 : Matrix Gh Gh ℂ) ⊗ₖ Th) *ᵥ (fun u => (Pi.single r.1 (1 : ℂ) : Gh → ℂ) u.1 *
          (Pi.single r.2 (1 : ℂ) : Gm → ℂ) u.2) = fun u => (Pi.single r.1 (1 : ℂ) : Gh → ℂ) u.1 *
            (Th *ᵥ (Pi.single r.2 (1 : ℂ) : Gm → ℂ)) u.2 by rw [kron_mulVec_prodVec, Matrix.one_mulVec], hprod]
    set y : Gs → ℂ := (c : ℂ)⁻¹ • (lcap *ᵥ (((1 : Matrix Gh Gh ℂ) ⊗ₖ Th) *ᵥ
      (lcapᴴ *ᵥ (shoreFamily M).frameUnit sort))) with hydef
    have hyz : ∀ z : Gm → ℂ, Pm *ᵥ z = z → rM y *ᵥ z = Th *ᵥ z := by
      intro z hz
      have hu : lcap *ᵥ (lcapᴴ *ᵥ (shoreFamily M).frameUnit sort) = (c : ℂ) • (shoreFamily M).frameUnit sort := by
        rw [Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hydef, adjRight_smul_vec, Matrix.smul_mulVec, hcomm z hz, hu, adjRight_smul_vec, adjRight_unit,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hThP : ∀ x, Th *ᵥ (Pm *ᵥ x) = Th *ᵥ x := fun x => by rw [hThv, hThv, hostAct_cutP_vecGen (K := K) hc hQi hPi]
    have hyP : ∀ x, rM y *ᵥ (Pm *ᵥ x) = Th *ᵥ x := fun x => by rw [hyz _ (hPv x), hThP]
    have hThr : ∀ (ζ : Gs → ℂ) x, Th *ᵥ (rM ζ *ᵥ x) = rM ζ *ᵥ (Th *ᵥ x) := fun ζ x => by
      rw [hThv, hThv, hostAct_right_vecGen (K := K) (L := L)]
    have hycen : ListCentral M sort y := by
      intro ζ
      have hz : rM ((shoreFamily M).frameProd sort y ζ - (shoreFamily M).frameProd sort ζ y) * Pm = 0 := by
        refine matrix_eq_zero_of_mulVec _ fun x => ?_
        rw [← Matrix.mulVec_mulVec, rM_subGen (K := K), Matrix.sub_mulVec, adjRight_mul, adjRight_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hyP, ← hPr, hyP, hThr, sub_self]
      exact sub_eq_zero.mp (rightAct_faithfulGen (K := K) (L := L) hc hgram hQi hPi _ hz)
    have hyh : hostHatGen (K := K) M sort pc y = h := by
      refine host_eq_of_actGen (K := K) (L := L) hc hp hQi _ _ (host_hostHatGen (K := K) hp y hycen) hhE fun x => ?_
      rw [hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh y hycen, hyP, hThv]
    refine ⟨y, ⟨hycen, hyh⟩, fun y₁ ⟨hy₁, hy₁h⟩ => ?_⟩
    have hz : rM (y₁ - y) * Pm = 0 := by
      refine matrix_eq_zero_of_mulVec _ fun x => ?_
      rw [← Matrix.mulVec_mulVec, rM_subGen (K := K), Matrix.sub_mulVec, hyP,
        ← hostAct_hostHatGen (K := K) (L := L) hc hgram hp hQi hPi hQh hPh hEh y₁ hy₁, hy₁h, hThv, sub_self]
    exact sub_eq_zero.mp (rightAct_faithfulGen (K := K) (L := L) hc hgram hQi hPi _ hz)

end Act

/-- **`y ↦ ŷ` is an isomorphism of the centres** (Lemma 15.43, (L3)): at a place of the distinguished classes,
`ŷ = r₁(y) u_E` carries the central elements of the list algebra to central elements of the host,
multiplicatively, and is a bijection of the two centres. -/
theorem hostHat_centres_shoreGen {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) : hostHat_centresGen (K := K) M sort pc := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legsGen (K := K) (L := L) hpc
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hEh : (returning K sort pc (padded []))ᴴ = returning K sort pc (padded []) := by
    unfold returning returnProj
    rw [conjTranspose_mul, (hl _).2, (hr _ _).2, adjLeft_adjRight_comm]
  obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc
  obtain ⟨hgram, hpos⟩ := legCap_gram_shoreGen (K := K) (L := L) M sort lnum rnum hsl hsr a b ha hb
  have hp := frameProd_place_self sort (shore_flipsL M hsl ha) (shore_flipsR M hsr hb)
  exact hostHat_centres_of_lawsGen (K := K) (L := L) hpos hgram hp hQ hP (hr _ _).2 (hl _).2 hEh

end SymPlGH.Paper.Section15Steps
