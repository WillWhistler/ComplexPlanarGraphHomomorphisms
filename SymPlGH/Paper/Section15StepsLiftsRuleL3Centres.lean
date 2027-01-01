module

public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobenius
public import SymPlGH.Paper.Section15StepsLiftsHostCoords
public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyCoords
public import SymPlGH.Paper.Section15StepsLiftsCap
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass
public import SymPlGH.Paper.Section15StepsListStar
public import SymPlGH.Paper.Section15StepsLiftsMoritaClause
public import SymPlGH.Paper.Section15StepsLiftsRealisableProjections
public import SymPlGH.Paper.Section15StepsLiftsOfMaps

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

section Generic

variable {R S T U : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

/-- Two maps that agree after a coisometry on the first factor agree. -/
theorem eq_of_mul_coiso_left (Cm : Matrix S T ℂ) (hC : Cm * Cmᴴ = 1) (X Y : Matrix R (S × U) ℂ)
    (h : X * (Cm ⊗ₖ (1 : Matrix U U ℂ)) = Y * (Cm ⊗ₖ (1 : Matrix U U ℂ))) : X = Y := by
  have e : (Cm ⊗ₖ (1 : Matrix U U ℂ)) * (Cmᴴ ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hC, Matrix.one_mul, Matrix.one_kronecker_one]
  calc X = X * ((Cm ⊗ₖ (1 : Matrix U U ℂ)) * (Cmᴴ ⊗ₖ (1 : Matrix U U ℂ))) := by rw [e, Matrix.mul_one]
    _ = Y * ((Cm ⊗ₖ (1 : Matrix U U ℂ)) * (Cmᴴ ⊗ₖ (1 : Matrix U U ℂ))) := by
        rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = Y := by rw [e, Matrix.mul_one]

/-- Two maps that agree after a coisometry on the second factor agree. -/
theorem eq_of_mul_coiso_right (Cm : Matrix S T ℂ) (hC : Cm * Cmᴴ = 1) (X Y : Matrix R (U × S) ℂ)
    (h : X * ((1 : Matrix U U ℂ) ⊗ₖ Cm) = Y * ((1 : Matrix U U ℂ) ⊗ₖ Cm)) : X = Y := by
  have e : ((1 : Matrix U U ℂ) ⊗ₖ Cm) * ((1 : Matrix U U ℂ) ⊗ₖ Cmᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hC, Matrix.one_mul, Matrix.one_kronecker_one]
  calc X = X * (((1 : Matrix U U ℂ) ⊗ₖ Cm) * ((1 : Matrix U U ℂ) ⊗ₖ Cmᴴ)) := by rw [e, Matrix.mul_one]
    _ = Y * (((1 : Matrix U U ℂ) ⊗ₖ Cm) * ((1 : Matrix U U ℂ) ⊗ₖ Cmᴴ)) := by
        rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = Y := by rw [e, Matrix.mul_one]

/-- A matrix on a product is determined by its values on product vectors. -/
theorem matrix_ext_prodVec {X Y : Matrix R (S × T) ℂ}
    (h : ∀ (x : S → ℂ) (y : T → ℂ), X *ᵥ (fun p => x p.1 * y p.2) = Y *ᵥ (fun p => x p.1 * y p.2)) : X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1 1) (Pi.single j.2 1)) r
  have hs : (fun p : S × T => (Pi.single j.1 (1 : ℂ) : S → ℂ) p.1 * (Pi.single j.2 (1 : ℂ) : T → ℂ) p.2) =
      Pi.single j 1 := by
    funext p
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := j
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [Pi.single_apply, h1, h2]
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

/-- A map that kills `e ⊗ x` for every `x` kills `e ⊗ v` beside a further factor. -/
theorem kron_assoc_mulVec_zero {A B Cc Dd : Type} [Fintype A] [Fintype B] [Fintype Cc] [DecidableEq Cc] [Fintype Dd]
    [DecidableEq Dd] (H : Matrix B (A × Cc) ℂ) (e : A → ℂ) (h : ∀ x : Cc → ℂ, H *ᵥ (fun p => e p.1 * x p.2) = 0)
    (v : Cc × Dd → ℂ) :
    (H ⊗ₖ (1 : Matrix Dd Dd ℂ)).submatrix id (Equiv.prodAssoc A Cc Dd).symm *ᵥ (fun p => e p.1 * v p.2) = 0 := by
  funext r
  obtain ⟨m, hh⟩ := r
  have e1 : ∀ m' : Cc, ∑ a : A, H m (a, m') * e a = 0 := by
    intro m'
    have k := congrFun (h (Pi.single m' 1)) m
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] at k
    rw [← k]
    first | done | exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Pi.zero_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc ∑ x : A, ∑ y : Cc, H m (x, y) * (e x * v (y, hh)) = ∑ y : Cc, (∑ x : A, H m (x, y) * e x) * v (y, hh) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by simp only [e1, zero_mul, Finset.sum_const_zero]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

section Act

variable (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "aN" => normCapN M sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "ιN" => cupIns M sort pc c
local notation "lcap" => legCap (shoreKindCharts M) sort pc

/-- **The action of the host on the leg `M`**: `e ⊗ x ↦ c^{1/2} P ι^*(e ⊗ x)`. -/
def hostAct : Matrix Gm (Eh × Gm) ℂ := ((Real.sqrt c : ℝ) : ℂ) • (Pm * (cupIns M sort pc c)ᴴ)

variable {M sort pc c}

/-- **The action of a vector `ε(x₁ ⊗ y)` of the host**: `x ↦ (P x₁) ev(y ⊗ x)`. -/
theorem hostAct_concat (hc : 0 < c) (x₁ x : Gm → ℂ) (y : Gh → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * x p.2) =
      rM (lcap *ᵥ fun u => y u.1 * x u.2) *ᵥ (Pm *ᵥ x₁) := by
  have hlam : (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x r.2) (nilPt M sort g)) =
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (lcap *ᵥ fun u => y u.1 * x u.2) := by
    funext g
    simp only [normCapN, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum, mul_assoc]
  have hs : ((Real.sqrt c : ℝ) : ℂ) * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one]
  unfold hostAct
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, cupIns_adj_mulVec, hlam, adjRight_smul_vec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, hs, one_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adjLeft_adjRight_comm]

/-- The right action is additive in the list. -/
theorem rM_sub (η η' : Gs → ℂ) : rM (η - η') = rM η - rM η' := by
  ext p p'
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

theorem rM_add (η η' : Gs → ℂ) : rM (η + η') = rM η + rM η' := by
  ext p p'
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

theorem rM_zero : rM (0 : Gs → ℂ) = 0 := by
  have h := rM_sub (M := M) (sort := sort) (0 : Gs → ℂ) 0
  rw [sub_self, sub_self] at h
  exact h

theorem rM_sum {ι : Type} (s : Finset ι) (f : ι → Gs → ℂ) : rM (∑ i ∈ s, f i) = ∑ i ∈ s, rM (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, rM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rM_add, ih]

/-- **The right action of the list obtained by a matrix, applied to a vector, is linear in the argument.** -/
theorem rM_mulVec_linear {Xt : Type} [Fintype Xt] [DecidableEq Xt] (A : Matrix Gs Xt ℂ) (v : Xt → ℂ) (z : Gm → ℂ) :
    rM (A *ᵥ v) *ᵥ z = ∑ r, v r • (rM (A *ᵥ (Pi.single r (1 : ℂ) : Xt → ℂ)) *ᵥ z) := by
  have hv : v = ∑ r, v r • (Pi.single r (1 : ℂ) : Xt → ℂ) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [hv]
  rw [Matrix.mulVec_sum, rM_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_smul, adjRight_smul_vec, Matrix.smul_mulVec]

/-- The product of the list algebra is associative. -/
theorem frameProd_assoc' (a b d : Gs → ℂ) :
    (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort a b) d =
      (shoreFamily M).frameProd sort a ((shoreFamily M).frameProd sort b d) := by
  rw [← listRight_mulVec_frameProd, ← listRight_mulVec_frameProd, Matrix.mulVec_mulVec, ← listRight_mul,
    listRight_mulVec_frameProd]

/-- The unit of the list algebra is a left unit. -/
theorem frameProd_unit_left' (η : Gs → ℂ) :
    (shoreFamily M).frameProd sort ((shoreFamily M).frameUnit sort) η = η := by
  funext z
  simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, (shoreFamily M).frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The right action of the list algebra on `M` cancels**: a vector killed by the right action of every
`ev(y ⊗ x)` is zero. -/
theorem rightAct_cancel (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (z : Gm → ℂ)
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
  have e := rM_mulVec_linear lcap (lcapᴴ *ᵥ (shoreFamily M).frameUnit sort) z
  simp only [hN, smul_zero, Finset.sum_const_zero] at e
  rw [hu, adjRight_smul_vec, adjRight_unit, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  exact (smul_eq_zero.mp e).resolve_left hc0

/-- `ev (1 ⊗ P) = ev`. -/
theorem legCap_cutP_mat (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
  conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]

theorem legCap_cutP (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (y : Gh → ℂ) (x : Gm → ℂ) :
    lcap *ᵥ (fun u : Gh × Gm => y u.1 * (Pm *ᵥ x) u.2) = lcap *ᵥ fun u => y u.1 * x u.2 := by
  have k : (fun u : Gh × Gm => y u.1 * (Pm *ᵥ x) u.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun u => y u.1 * x u.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [k, Matrix.mulVec_mulVec, legCap_cutP_mat hQi hPi]

/-- **The right action of the list algebra on `M` is faithful** (15.listfull). -/
theorem rightAct_faithful (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (k : Gs → ℂ) (h : rM k * Pm = 0) : k = 0 := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 : listRight (shoreFamily M) sort k * lcap = 0 := by
    rw [← legCap_right M sort pc k, ← legCap_cutP_mat hQi hPi, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, adjLeft_adjRight_comm, h, Matrix.kronecker_zero, Matrix.mul_zero]
  have h2 : listRight (shoreFamily M) sort k = 0 := by
    have e : listRight (shoreFamily M) sort k * (lcap * lcapᴴ) = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
    rw [hgram, Matrix.mul_smul, Matrix.mul_one] at e
    exact (smul_eq_zero.mp e).resolve_left hc0
  have e := listRight_mulVec_frameProd M sort k ((shoreFamily M).frameUnit sort)
  rw [h2, Matrix.zero_mulVec, frameProd_unit_left'] at e
  exact e.symm

/-- The action lands in `M`. -/
theorem legM_hostAct (hPi : Pm * Pm = Pm) : Pm * hostAct M sort pc c = hostAct M sort pc c := by
  unfold hostAct
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPi]

theorem legM_hostAct_vec (hPi : Pm * Pm = Pm) (v : Eh × Gm → ℂ) :
    Pm *ᵥ (hostAct M sort pc c *ᵥ v) = hostAct M sort pc c *ᵥ v := by
  rw [Matrix.mulVec_mulVec, legM_hostAct hPi]

/-- **The action is cut by the host**: `act (E ⊗ 1) = act`. -/
theorem hostAct_cutE (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) :
    hostAct M sort pc c * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) = hostAct M sort pc c := by
  have h := cupIns_cut (M := M) (sort := sort) (pc := pc) (c := c) hQi hPi hQh hPh
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hEh, hPh] at h'
  unfold hostAct
  rw [Matrix.smul_mul, Matrix.mul_assoc, h', ← Matrix.mul_assoc, hPi]

theorem hostAct_cutE_vec (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E)
    (e : Eh → ℂ) (x : Gm → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => (E *ᵥ e) p.1 * x p.2) = hostAct M sort pc c *ᵥ (fun p => e p.1 * x p.2) := by
  conv_rhs => rw [← hostAct_cutE hQi hPi hQh hPh hEh]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec E (1 : Matrix Gm Gm ℂ) e x).trans (by rw [Matrix.one_mulVec])).symm

/-- `(ε ⊗ 1)` on a product vector. -/
theorem concat_kron_one_vec {W : Type} [Fintype W] [DecidableEq W] (x₁ : Gm → ℂ) (y : Gh → ℂ) (z : W → ℂ) :
    (εE ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ (fun p : (Gm × Gh) × W => (x₁ p.1.1 * y p.1.2) * z p.2) =
      fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * z p.2 :=
  (kron_mulVec_prodVec εE (1 : Matrix W W ℂ) (fun r : Gm × Gh => x₁ r.1 * y r.2) z).trans (by rw [Matrix.one_mulVec])

/-- **The action is cut by `P` on the acted vector**: `act (1 ⊗ P) = act`. -/
theorem hostAct_cutP (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    hostAct M sort pc c * ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) = hostAct M sort pc c := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  refine eq_of_mul_coiso_left εE hco _ _ ?_
  refine matrix_ext_prod3l fun x₁ y x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, concat_kron_one_vec]
  have k : ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * x p.2) =
      fun p => (εE *ᵥ fun r => x₁ r.1 * y r.2) p.1 * (Pm *ᵥ x) p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) Pm _ x).trans (by rw [Matrix.one_mulVec])
  rw [k, hostAct_concat hc, hostAct_concat hc, legCap_cutP hQi hPi]

theorem hostAct_cutP_vec (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (e : Eh → ℂ) (x : Gm → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => e p.1 * (Pm *ᵥ x) p.2) = hostAct M sort pc c *ᵥ (fun p => e p.1 * x p.2) := by
  conv_rhs => rw [← hostAct_cutP hc hQi hPi]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) Pm e x).trans (by rw [Matrix.one_mulVec])).symm

/-- **The product of the host, read through the action**, as matrices. -/
theorem hostMul_act_mat (hc : 0 < c) (hQi : Qh * Qh = Qh) :
    hostMul M sort pc * ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) =
      E * εE * ((hostAct M sort pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm) := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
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
  have hR : (hostAct M sort pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm *ᵥ
      (fun p : Eh × (Gm × Gh) => e₁ p.1 * (x p.2.1 * y p.2.2)) =
      fun r => (hostAct M sort pc c *ᵥ fun p => e₁ p.1 * x p.2) r.1 * y r.2 := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have hw : ((fun p : Eh × (Gm × Gh) => e₁ p.1 * (x p.2.1 * y p.2.2)) ∘
        ⇑(Equiv.prodAssoc Eh Gm Gh).symm.symm) = fun p : (Eh × Gm) × Gh => (e₁ p.1.1 * x p.1.2) * y p.2 := by
      funext p; simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply, mul_assoc]
    rw [hw]
    exact (kron_mulVec_prodVec (hostAct M sort pc c) (1 : Matrix Gh Gh ℂ) (fun p : Eh × Gm => e₁ p.1 * x p.2) y).trans
      (by rw [Matrix.one_mulVec])
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, hR,
    he₁, hostMul_concat, hostAct_concat hc, ← Matrix.mulVec_mulVec _ E εE, returning_host_concat_mulVec,
    returning_host_concat_mulVec, Matrix.mulVec_mulVec y Qh Qh, hQi]

/-- **The product of the host, read through the action**: `m_E (w ⊗ ε(x ⊗ y)) = E ε(act(w ⊗ x) ⊗ y)`. -/
theorem hostMul_act (hc : 0 < c) (hQi : Qh * Qh = Qh) (w : Eh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    hostMul M sort pc *ᵥ (fun p => w p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2) =
      E *ᵥ (εE *ᵥ fun r => (hostAct M sort pc c *ᵥ fun p => w p.1 * x p.2) r.1 * y r.2) := by
  have k := congrArg (fun A => A *ᵥ fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2))
    (hostMul_act_mat (M := M) (sort := sort) (pc := pc) (c := c) hc hQi)
  have hL : ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) *ᵥ (fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2)) =
      fun p => w p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) εE w (fun r => x r.1 * y r.2)).trans (by rw [Matrix.one_mulVec])
  have hR : (hostAct M sort pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm *ᵥ
      (fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2)) =
      fun r => (hostAct M sort pc c *ᵥ fun p => w p.1 * x p.2) r.1 * y r.2 := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have hw : ((fun p : Eh × (Gm × Gh) => w p.1 * (x p.2.1 * y p.2.2)) ∘
        ⇑(Equiv.prodAssoc Eh Gm Gh).symm.symm) = fun p : (Eh × Gm) × Gh => (w p.1.1 * x p.1.2) * y p.2 := by
      funext p; simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply, mul_assoc]
    rw [hw]
    exact (kron_mulVec_prodVec (hostAct M sort pc c) (1 : Matrix Gh Gh ℂ) (fun p : Eh × Gm => w p.1 * x p.2) y).trans
      (by rw [Matrix.one_mulVec])
  simp only at k
  rw [← Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR] at k
  exact k

theorem prodVec_smul_right {A B : Type} (a : A → ℂ) (s : ℂ) (b : B → ℂ) :
    (fun p : A × B => a p.1 * (s • b) p.2) = s • fun p => a p.1 * b p.2 := by
  funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem prodVec_smul_left {A B : Type} (a : A → ℂ) (s : ℂ) (b : B → ℂ) :
    (fun p : A × B => (s • a) p.1 * b p.2) = s • fun p => a p.1 * b p.2 := by
  funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem prodVec_sub_left {A B : Type} (a a' : A → ℂ) (b : B → ℂ) :
    (fun p : A × B => (a - a') p.1 * b p.2) = (fun p => a p.1 * b p.2) - fun p => a' p.1 * b p.2 := by
  funext p; simp only [Pi.sub_apply]; ring

/-- **The action is multiplicative**: `act(m_E(e₁ ⊗ e₂) ⊗ x) = act(e₁ ⊗ act(e₂ ⊗ x))`. -/
theorem hostAct_mul (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (e₁ e₂ : Eh → ℂ) (x : Gm → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => (hostMul M sort pc *ᵥ fun r => e₁ r.1 * e₂ r.2) p.1 * x p.2) =
      hostAct M sort pc c *ᵥ (fun p => e₁ p.1 * (hostAct M sort pc c *ᵥ fun r => e₂ r.1 * x r.2) p.2) := by
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hsinv : s * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [hs, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one]
  have k := congrArg (fun A => A *ᵥ fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2)
    (cupIns_coassoc (M := M) (sort := sort) (pc := pc) (c := c) hp hQi hPi)
  simp only at k
  have hL : ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
      (fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2) =
      fun p => (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMul M sort pc *ᵥ fun r => e₁ r.1 * e₂ r.2)) p.1 * x p.2 := by
    exact (kron_mulVec_prodVec _ (1 : Matrix Gm Gm ℂ) (fun r : Eh × Eh => e₁ r.1 * e₂ r.2) x).trans
      (by rw [Matrix.one_mulVec, Matrix.smul_mulVec])
  have hR : ((1 : Matrix Eh Eh ℂ) ⊗ₖ (cupIns M sort pc c)ᴴ).submatrix id (Equiv.prodAssoc Eh Eh Gm) *ᵥ
      (fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2) =
      fun p => e₁ p.1 * ((cupIns M sort pc c)ᴴ *ᵥ fun r => e₂ r.1 * x r.2) p.2 := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have hw : ((fun p : (Eh × Eh) × Gm => (e₁ p.1.1 * e₂ p.1.2) * x p.2) ∘ ⇑(Equiv.prodAssoc Eh Eh Gm).symm) =
        fun p : Eh × (Eh × Gm) => e₁ p.1 * (e₂ p.2.1 * x p.2.2) := by
      funext p; simp only [Function.comp, Equiv.prodAssoc_symm_apply, mul_assoc]
    rw [hw]
    exact (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) (cupIns M sort pc c)ᴴ e₁ (fun r : Eh × Gm => e₂ r.1 * x r.2)).trans
      (by rw [Matrix.one_mulVec])
  simp only [← Matrix.mulVec_mulVec] at k
  rw [hL, hR] at k
  -- the left side
  have hmul : hostMul M sort pc *ᵥ (fun r => e₁ r.1 * e₂ r.2) =
      s • ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMul M sort pc *ᵥ fun r => e₁ r.1 * e₂ r.2))) := by
    rw [smul_smul, hsinv, one_smul]
  have hact : ∀ v : Eh × Gm → ℂ, hostAct M sort pc c *ᵥ v = s • (Pm *ᵥ ((cupIns M sort pc c)ᴴ *ᵥ v)) := by
    intro v; unfold hostAct; rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hmul, prodVec_smul_left, Matrix.mulVec_smul, hact, k]
  -- the right side
  have hin : hostAct M sort pc c *ᵥ (fun r => e₂ r.1 * x r.2) =
      Pm *ᵥ (s • ((cupIns M sort pc c)ᴴ *ᵥ fun r => e₂ r.1 * x r.2)) := by
    rw [hact, Matrix.mulVec_smul]
  rw [hin, hostAct_cutP_vec hc hQi hPi, prodVec_smul_right, Matrix.mulVec_smul, hact]

/-- **The action is right linear**: `act(e ⊗ r(η) x) = r(η) act(e ⊗ x)`. -/
theorem hostAct_right (η : Gs → ℂ) :
    hostAct M sort pc c * ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM η) = rM η * hostAct M sort pc c := by
  obtain ⟨η₁, h₁⟩ := adjRight_star sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η
  have h := congrArg conjTranspose (cupIns_right M sort pc c η₁)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ← h₁,
    conjTranspose_conjTranspose] at h
  unfold hostAct
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, adjLeft_adjRight_comm,
    Matrix.mul_assoc]

theorem hostAct_right_vec (η : Gs → ℂ) (e : Eh → ℂ) (x : Gm → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => e p.1 * (rM η *ᵥ x) p.2) = rM η *ᵥ (hostAct M sort pc c *ᵥ fun p => e p.1 * x p.2) := by
  rw [Matrix.mulVec_mulVec, ← hostAct_right, ← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) (rM η) e x).trans (by rw [Matrix.one_mulVec])).symm

/-- **The action cancels on the host**: if `E ε(a ⊗ y) = E ε(b ⊗ y)` for every `y`, then `P a = P b`. -/
theorem hostAct_cancel (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (a b : Gm → ℂ)
    (h : ∀ y : Gh → ℂ, E *ᵥ (εE *ᵥ fun r => a r.1 * y r.2) = E *ᵥ (εE *ᵥ fun r => b r.1 * y r.2)) :
    Pm *ᵥ a = Pm *ᵥ b := by
  have key : ∀ (y : Gh → ℂ) (x : Gm → ℂ), rM (lcap *ᵥ fun u => y u.1 * x u.2) *ᵥ (Pm *ᵥ a - Pm *ᵥ b) = 0 := by
    intro y x
    have e : hostAct M sort pc c *ᵥ (fun p => (E *ᵥ (εE *ᵥ fun r => a r.1 * y r.2)) p.1 * x p.2) =
        hostAct M sort pc c *ᵥ (fun p => (E *ᵥ (εE *ᵥ fun r => b r.1 * y r.2)) p.1 * x p.2) := by rw [h y]
    rw [hostAct_cutE_vec hQi hPi hQh hPh hEh, hostAct_cutE_vec hQi hPi hQh hPh hEh, hostAct_concat hc,
      hostAct_concat hc] at e
    rw [Matrix.mulVec_sub, e, sub_self]
  exact sub_eq_zero.mp (rightAct_cancel hc hgram _ key)

/-- **The unit of the host acts by `P`.** -/
theorem hostAct_unit (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (x : Gm → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => hostUnit M sort pc p.1 * x p.2) = Pm *ᵥ x := by
  have h := hostAct_cancel hc hgram hQi hPi hQh hPh hEh (hostAct M sort pc c *ᵥ fun p => hostUnit M sort pc p.1 * x p.2) x
    (fun y => by
      rw [← hostMul_act hc hQi, hostMul_unit_left M sort pc hp])
  rwa [legM_hostAct_vec hPi] at h

/-- **The action is faithful on the host**: a vector of the host acting by zero is zero. -/
theorem hostAct_faithful (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (e : Eh → ℂ) (he : E *ᵥ e = e) (h : ∀ x : Gm → ℂ, hostAct M sort pc c *ᵥ (fun p => e p.1 * x p.2) = 0) :
    e = 0 := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  set v := εEᴴ *ᵥ hostUnit M sort pc
  have hu : εE *ᵥ v = hostUnit M sort pc := by rw [Matrix.mulVec_mulVec, hco, Matrix.one_mulVec]
  have hz := kron_assoc_mulVec_zero (hostAct M sort pc c) e h v
  have k := congrArg (fun A => A *ᵥ fun p : Eh × (Gm × Gh) => e p.1 * v p.2)
    (hostMul_act_mat (M := M) (sort := sort) (pc := pc) (c := c) hc hQi)
  simp only at k
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero,
    Matrix.mulVec_zero] at k
  have hk : ((1 : Matrix Eh Eh ℂ) ⊗ₖ εE) *ᵥ (fun p : Eh × (Gm × Gh) => e p.1 * v p.2) =
      fun p => e p.1 * hostUnit M sort pc p.2 :=
    (kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) εE e v).trans (by rw [Matrix.one_mulVec, hu])
  rw [hk, hostMul_unit_right M sort pc hp, he] at k
  exact k

/-- The junction action of a central element commutes with the projection onto a string returning to the place. -/
theorem junctionAt_returning_comm' (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    junctionAt (shoreKindCharts M) sort S S' h y * returning (shoreKindCharts M) sort pc T =
      returning (shoreKindCharts M) sort pc T * junctionAt (shoreKindCharts M) sort S S' h y := by
  subst h
  change junctionAction (shoreKindCharts M) sort S S' y *
      (adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc) =
    adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc *
      junctionAction (shoreKindCharts M) sort S S' y
  rw [← Matrix.mul_assoc, junctionAction_adjLeft_comm, Matrix.mul_assoc, junctionAction_adjRight_comm S S' y hy,
    Matrix.mul_assoc]

/-- **A central element acts through `ŷ` by its right action**: `act (J_y ⊗ 1) = r(y) act`. -/
theorem hostAct_junction (hc : 0 < c) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    hostAct M sort pc c * (junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y ⊗ₖ
      (1 : Matrix Gm Gm ℂ)) = rM y * hostAct M sort pc c := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hJ : junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y * εE = εE * (rM y ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    strConcat_junction (K := shoreKindCharts M) [true] [false] y hy
  refine eq_of_mul_coiso_left εE hco _ _ ?_
  refine matrix_ext_prod3l fun x₁ y₁ x => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [concat_kron_one_vec]
  have k : (junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
      (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * x p.2) =
      fun p => (εE *ᵥ fun r => (rM y *ᵥ x₁) r.1 * y₁ r.2) p.1 * x p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [k, hostAct_concat hc, hostAct_concat hc]
  have hm : ∀ kk : Gs → ℂ, rM kk * (Pm * rM y) = rM y * (rM kk * Pm) := by
    intro kk
    rw [adjLeft_adjRight_comm, ← Matrix.mul_assoc, ← adjRight_mul, hy, adjRight_mul, Matrix.mul_assoc]
  simp only [Matrix.mulVec_mulVec, hm]

/-- `ŷ` lies in the host, for a central element `y`. -/
theorem host_hostHat (hp : (shoreFamily M).frameProd sort pc pc = pc) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    E *ᵥ hostHat M sort pc y = hostHat M sort pc y := by
  unfold hostHat
  rw [Matrix.mulVec_mulVec, ← junctionAt_returning_comm' (T := padded []) [true] [false] rfl y hy, ← Matrix.mulVec_mulVec]
  congr 1
  rw [hostUnit, Matrix.mulVec_mulVec, host_idem M sort pc hp]

/-- **`ŷ` acts on `M` by the right action of `y`**, for a central element `y`. -/
theorem hostAct_hostHat (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y : Gs → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) (x : Gm → ℂ) :
    hostAct M sort pc c *ᵥ (fun p => hostHat M sort pc y p.1 * x p.2) = rM y *ᵥ (Pm *ᵥ x) := by
  have k : (fun p : Eh × Gm => hostHat M sort pc y p.1 * x p.2) =
      (junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
        fun p => hostUnit M sort pc p.1 * x p.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]; rfl
  rw [k, Matrix.mulVec_mulVec, hostAct_junction hc y hy, ← Matrix.mulVec_mulVec,
    hostAct_unit hc hgram hp hQi hPi hQh hPh hEh]


/-- The product of the host lands in the host. -/
theorem host_hostMul (hp : (shoreFamily M).frameProd sort pc pc = pc) (v : Eh × Eh → ℂ) :
    E *ᵥ (hostMul M sort pc *ᵥ v) = hostMul M sort pc *ᵥ v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  unfold hostMul
  simp only [← Matrix.mul_assoc]
  rw [host_idem M sort pc hp]

/-- The product of the host does not see the cut by the host of its first factor. -/
theorem hostMul_cut_left (hp : (shoreFamily M).frameProd sort pc pc = pc) (a b : Eh → ℂ) :
    hostMul M sort pc *ᵥ (fun p => (E *ᵥ a) p.1 * b p.2) = hostMul M sort pc *ᵥ (fun p => a p.1 * b p.2) := by
  have hm : hostMul M sort pc * (E ⊗ₖ (1 : Matrix Eh Eh ℂ)) = hostMul M sort pc := by
    unfold hostMul
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, host_idem M sort pc hp, Matrix.mul_one]
  conv_rhs => rw [← hm]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact ((kron_mulVec_prodVec E (1 : Matrix Eh Eh ℂ) a b).trans (by rw [Matrix.one_mulVec])).symm

/-- Two vectors of the host that act alike are equal. -/
theorem host_eq_of_act (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (e₁ e₂ : Eh → ℂ) (h₁ : E *ᵥ e₁ = e₁) (h₂ : E *ᵥ e₂ = e₂)
    (h : ∀ x : Gm → ℂ, hostAct M sort pc c *ᵥ (fun p => e₁ p.1 * x p.2) = hostAct M sort pc c *ᵥ (fun p => e₂ p.1 * x p.2)) :
    e₁ = e₂ := by
  refine sub_eq_zero.mp (hostAct_faithful hc hp hQi (e₁ - e₂) (by rw [Matrix.mulVec_sub, h₁, h₂]) fun x => ?_)
  rw [prodVec_sub_left, Matrix.mulVec_sub, h, sub_self]

/-- A matrix that kills every vector is zero. -/
theorem matrix_eq_zero_of_mulVec {A B : Type} [Fintype B] [DecidableEq B] (X : Matrix A B ℂ)
    (h : ∀ x : B → ℂ, X *ᵥ x = 0) : X = 0 := by
  ext i j
  have e := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at e
  exact e

/-- **`y ↦ ŷ` is an isomorphism of the centres** (Lemma 15.43, (L3)), from the laws of the action of the host. -/
theorem hostHat_centres_of_laws (hc : 0 < c) (hgram : lcap * lcapᴴ = (c : ℂ) • 1)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) : hostHat_centres M sort pc := by
  have hPv : ∀ z : Gm → ℂ, Pm *ᵥ (Pm *ᵥ z) = Pm *ᵥ z := fun z => by rw [Matrix.mulVec_mulVec, hPi]
  have hPr : ∀ (k : Gs → ℂ) (z : Gm → ℂ), Pm *ᵥ (rM k *ᵥ z) = rM k *ᵥ (Pm *ᵥ z) := fun k z => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adjLeft_adjRight_comm]
  refine ⟨fun y hy => ⟨host_hostHat hp y hy, fun h' hh' => ?_⟩, fun y y' hy hy' => ?_, fun h hh => ?_⟩
  · -- `ŷ` is central
    refine host_eq_of_act hc hp hQi _ _ (host_hostMul hp _) (host_hostMul hp _) fun x => ?_
    rw [hostAct_mul hc hp hQi hPi, hostAct_mul hc hp hQi hPi, hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y hy,
      hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y hy, legM_hostAct_vec hPi, hostAct_right_vec,
      hostAct_cutP_vec hc hQi hPi]
  · -- multiplicativity
    have hyy : ∀ η, (shoreFamily M).frameProd sort ((shoreFamily M).frameProd sort y y') η =
        (shoreFamily M).frameProd sort η ((shoreFamily M).frameProd sort y y') := by
      intro η
      rw [frameProd_assoc', hy', ← frameProd_assoc', hy, frameProd_assoc']
    refine host_eq_of_act hc hp hQi _ _ (host_hostHat hp _ hyy) (host_hostMul hp _) fun x => ?_
    rw [hostAct_mul hc hp hQi hPi, hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh _ hyy,
      hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y' hy', hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y hy,
      hPr, hPv, Matrix.mulVec_mulVec (Pm *ᵥ x) (rM y) (rM y'), ← adjRight_mul, hy' y]
  · -- the inverse map
    obtain ⟨hhE, hcen⟩ := hh
    set ins : Matrix (Eh × Gm) Gm ℂ := Matrix.of fun p m => h p.1 * if p.2 = m then 1 else 0 with hins
    have hinsv : ∀ x : Gm → ℂ, ins *ᵥ x = fun p => h p.1 * x p.2 := by
      intro x; funext p
      simp only [hins, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    set Th := hostAct M sort pc c * ins with hTh
    have hThv : ∀ x, Th *ᵥ x = hostAct M sort pc c *ᵥ (fun p => h p.1 * x p.2) := fun x => by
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
        have e1 := hostAct_concat (M := M) (sort := sort) (pc := pc) hc z (Th *ᵥ x₁) y₁
        have e2 := hostAct_concat (M := M) (sort := sort) (pc := pc) hc z x₁ y₁
        rw [hz] at e1 e2
        rw [← e1, ← e2, hThv, ← hostAct_mul hc hp hQi hPi, ← hostMul_cut_left hp,
          ← hcen _ (by rw [Matrix.mulVec_mulVec, host_idem M sort pc hp]), hostAct_mul hc hp hQi hPi,
          hostAct_cutE_vec hQi hPi hQh hPh hEh, hThv]
      have hsingle : ∀ r : Gh × Gm, (Pi.single r (1 : ℂ) : Gh × Gm → ℂ) =
          fun u => (Pi.single r.1 (1 : ℂ) : Gh → ℂ) u.1 * (Pi.single r.2 (1 : ℂ) : Gm → ℂ) u.2 := by
        intro r; funext u
        obtain ⟨a, b⟩ := u
        obtain ⟨a', b'⟩ := r
        by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [Pi.single_apply, h1, h2]
      rw [Matrix.mulVec_mulVec, rM_mulVec_linear, rM_mulVec_linear, Matrix.mulVec_sum]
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
    have hThP : ∀ x, Th *ᵥ (Pm *ᵥ x) = Th *ᵥ x := fun x => by rw [hThv, hThv, hostAct_cutP_vec hc hQi hPi]
    have hyP : ∀ x, rM y *ᵥ (Pm *ᵥ x) = Th *ᵥ x := fun x => by rw [hyz _ (hPv x), hThP]
    have hThr : ∀ (ζ : Gs → ℂ) x, Th *ᵥ (rM ζ *ᵥ x) = rM ζ *ᵥ (Th *ᵥ x) := fun ζ x => by
      rw [hThv, hThv, hostAct_right_vec]
    have hycen : ListCentral M sort y := by
      intro ζ
      have hz : rM ((shoreFamily M).frameProd sort y ζ - (shoreFamily M).frameProd sort ζ y) * Pm = 0 := by
        refine matrix_eq_zero_of_mulVec _ fun x => ?_
        rw [← Matrix.mulVec_mulVec, rM_sub, Matrix.sub_mulVec, adjRight_mul, adjRight_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hyP, ← hPr, hyP, hThr, sub_self]
      exact sub_eq_zero.mp (rightAct_faithful hc hgram hQi hPi _ hz)
    have hyh : hostHat M sort pc y = h := by
      refine host_eq_of_act hc hp hQi _ _ (host_hostHat hp y hycen) hhE fun x => ?_
      rw [hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y hycen, hyP, hThv]
    refine ⟨y, ⟨hycen, hyh⟩, fun y₁ ⟨hy₁, hy₁h⟩ => ?_⟩
    have hz : rM (y₁ - y) * Pm = 0 := by
      refine matrix_eq_zero_of_mulVec _ fun x => ?_
      rw [← Matrix.mulVec_mulVec, rM_sub, Matrix.sub_mulVec, hyP,
        ← hostAct_hostHat hc hgram hp hQi hPi hQh hPh hEh y₁ hy₁, hy₁h, hThv, sub_self]
    exact sub_eq_zero.mp (rightAct_faithful hc hgram hQi hPi _ hz)

end Act

/-- **`y ↦ ŷ` is an isomorphism of the centres** (Lemma 15.43, (L3)): at a place of the distinguished classes,
`ŷ = r₁(y) u_E` carries the central elements of the list algebra to central elements of the host,
multiplicatively, and is a bijection of the two centres. -/
theorem hostHat_centres_shore {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) : hostHat_centres M sort pc := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hEh : (returning (shoreKindCharts M) sort pc (padded []))ᴴ = returning (shoreKindCharts M) sort pc (padded []) := by
    unfold returning returnProj
    rw [conjTranspose_mul, (hl _).2, (hr _ _).2, adjLeft_adjRight_comm]
  obtain ⟨lnum, rnum, hsl, hsr, a, b, ha, hb, rfl⟩ := hpc
  obtain ⟨hgram, hpos⟩ := legCap_gram_shore M sort lnum rnum hsl hsr a b ha hb
  have hp := frameProd_place_self sort (shore_flipsL M hsl ha) (shore_flipsR M hsr hb)
  exact hostHat_centres_of_laws hpos hgram hp hQ hP (hr _ _).2 (hl _).2 hEh

end SymPlGH.Paper.Section15Steps
