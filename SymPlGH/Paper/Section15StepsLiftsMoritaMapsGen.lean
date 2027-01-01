module

public import SymPlGH.Paper.Section15StepsLiftsMoritaMaps
public import SymPlGH.Paper.Section15StepsLiftsHostCoordsGen

/-!
# Section 15.11, Lemma 15.43(iv): the maps of the Morita equivalence at a place, for charts with either leg

For charts `K` of the shore with the laws of the legs at the place (`LegPlaceLaws K sort pc`), with
`M = l(p_c)(𝒩 ⊗ V)`, `H = r(p_c)(𝒩 ⊗ Vᵛ)` and the normalised cap `a = m^{-1/2} ev : H ⊗_𝒩 M → 𝒩`:

* `normCapNGen`: `a`, on `𝒩 ⊗ ∅`, with `normCapN_coisoGen`, `normCapN_cutGen`, `normCapN_leftGen`,
  `normCapN_rightGen`, `normCapN_balanceGen`.
* `hostMulMHGen`, `hostMul_concat_matGen`: the product of the host in the coordinates `M ⊗ H`.

Paper: Lemma 15.43(iv); Lemma 15.17(a).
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
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

variable (L : LegPlaceLaws K sort pc)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc

/-- **The normalised cap** `a = c^{-1/2} ev : H ⊗_𝒩 M → 𝒩`, on `𝒩 ⊗ ∅`. -/
def normCapNGen : Matrix G0 (Gh × Gm) ℂ :=
  ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • legCap K sort pc).submatrix Prod.fst id

theorem normCapN_coisoGen (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1) :
    normCapNGen M K sort pc c * (normCapNGen M K sort pc c)ᴴ = 1 := by
  have e := SymPlGH.Paper.Section15Steps.normCap_coisoGen M K sort pc c hc h
  ext p p'
  have e' := congrFun (congrFun e p.1) p'.1
  simp only [normCapNGen, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id] at e' ⊢
  rw [e']
  have hp : p.2 = p'.2 := Subsingleton.elim (α := Unit) _ _
  simp only [Matrix.one_apply, Prod.ext_iff, hp, and_true]

theorem normCapN_cutGen (hQ : Qh * Qh = Qh) (hP : Pm * Pm = Pm) :
    normCapNGen M K sort pc c * (Qh ⊗ₖ Pm) = normCapNGen M K sort pc c := by
  unfold normCapNGen
  rw [submatrix_fst_mul_right, Matrix.smul_mul, legCap_cutGen M K sort pc hQ hP]

theorem normCapN_leftGen (η : Gs → ℂ) :
    normCapNGen M K sort pc c * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      adjLeft (Y := strType q []) (shoreFamily M) sort η * normCapNGen M K sort pc c := by
  unfold normCapNGen
  rw [submatrix_fst_mul_right, Matrix.smul_mul, legCap_leftGen M K sort pc η, ← Matrix.mul_smul,
    submatrix_fst_mul]

include L in
theorem normCapN_rightGen (η : Gs → ℂ) :
    normCapNGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [true]) η) =
      adjRight (shoreFamily M) sort (K.strCarrier []) η * normCapNGen M K sort pc c := by
  unfold normCapNGen
  rw [submatrix_fst_mul_right, Matrix.smul_mul, legCap_rightGen M K sort pc L η, ← Matrix.mul_smul,
    submatrix_fst_mul]
  rw [adjRight_nil K]

theorem normCapN_balanceGen (hy : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (η : Gs → ℂ) :
    normCapNGen M K sort pc c * (adjRight (shoreFamily M) sort (K.strCarrier [false]) η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      normCapNGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjLeft (Y := strType q [true]) (shoreFamily M) sort η) := by
  unfold normCapNGen
  rw [submatrix_fst_mul_right, submatrix_fst_mul_right, Matrix.smul_mul, Matrix.smul_mul,
    legCap_balanceGen M K sort pc hy η]

/-- The concatenation onto the empty second string is the right action. -/
theorem strConcat_nilRight_mulVecGen (A : Gm → ℂ) (lam : Gs → ℂ) :
    strConcatTo K sort [true] [] [true] rfl *ᵥ (fun r => A r.1 * lam r.2.1) =
      adjRight (shoreFamily M) sort (K.strCarrier [true]) lam *ᵥ A := by
  have hr := isRightActionOf_adjRight (Y := strType q [true]) (sort := sort) (K.strCarrier [true])
  funext p
  obtain ⟨g, t⟩ := p
  have h := strConcat_mulVec_apply K sort [true] [] (fun r => A r.1 * lam r.2.1) g t
  refine h.trans ?_
  have ht : (strAppendEquiv [true] [] t).1 = t := rfl
  rw [ht, hr.expand lam, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : (fun r : Gm => A r * lam a) = lam a • A := by
    funext r; rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The product of the host in the coordinates `M ⊗ H`**, as a map: `μ_{MH} = (ρ_M ⊗ 1)(P ⊗ ev ⊗ Q)`. -/
def hostMulMHGen : Matrix (Gm × Gh) ((Gm × Gh) × (Gm × Gh)) ℂ :=
  (strConcatTo K sort [true] [] [true] rfl ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
    (((Pm ⊗ₖ (legCap K sort pc).submatrix (Prod.fst : G0 → Gs) id) ⊗ₖ Qh).submatrix id
      (mhAssoc M sort))

theorem hostMulMH_mulVecGen (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) :
    hostMulMHGen M K sort pc *ᵥ (fun p => (x₁ p.1.1 * y₁ p.1.2) * (x₂ p.2.1 * y₂ p.2.2)) =
      fun r => (adjRight (shoreFamily M) sort (K.strCarrier [true])
          (legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) *ᵥ (Pm *ᵥ x₁)) r.1 * (Qh *ᵥ y₂) r.2 := by
  have hv : (fun p : (Gm × Gh) × (Gm × Gh) => (x₁ p.1.1 * y₁ p.1.2) * (x₂ p.2.1 * y₂ p.2.2)) ∘ (mhAssoc M sort).symm =
      fun r => (fun u : Gm × (Gh × Gm) => x₁ u.1 * (fun w : Gh × Gm => y₁ w.1 * x₂ w.2) u.2) r.1 * y₂ r.2 := by
    funext r
    obtain ⟨⟨m, ⟨h, m'⟩⟩, h'⟩ := r
    simp only [Function.comp, mhAssoc, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm,
      Equiv.refl_apply]
    ring
  have hl : (legCap K sort pc).submatrix (Prod.fst : G0 → Gs) id *ᵥ (fun w : Gh × Gm => y₁ w.1 * x₂ w.2) =
      fun g : G0 => (legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) g.1 := by
    funext g; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
  unfold hostMulMHGen
  rw [← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv, hv, Function.comp_id,
    kron_mulVec_prodVec (Pm ⊗ₖ (legCap K sort pc).submatrix (Prod.fst : G0 → Gs) id) Qh
      (fun u : Gm × (Gh × Gm) => x₁ u.1 * (fun w : Gh × Gm => y₁ w.1 * x₂ w.2) u.2) y₂,
    kron_mulVec_prodVec Pm ((legCap K sort pc).submatrix (Prod.fst : G0 → Gs) id) x₁
      (fun w : Gh × Gm => y₁ w.1 * x₂ w.2), hl, kron_mulVec_prodVec (strConcatTo K sort [true] [] [true] rfl)
    (1 : Matrix Gh Gh ℂ) (fun r : Gm × G0 => (Pm *ᵥ x₁) r.1 *
      (legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) r.2.1), Matrix.one_mulVec,
    strConcat_nilRight_mulVecGen]

local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl

include L in
/-- **The product of the host in the coordinates `M ⊗ H`**, as an identity of maps:
`m_E (ε ⊗ ε) = E ε μ_{MH}`. -/
theorem hostMul_concat_matGen : hostMulGen M K sort pc * (εE ⊗ₖ εE) = E * εE * hostMulMHGen M K sort pc := by
  refine matrix_ext_prod4 fun x₁ y₁ x₂ y₂ => ?_
  rw [← Matrix.mulVec_mulVec, kron_mulVec_prodVec εE εE (fun r => x₁ r.1 * y₁ r.2) (fun r => x₂ r.1 * y₂ r.2),
    hostMul_concatGen M K sort pc L, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hostMulMH_mulVecGen]

end Shores

end SymPlGH.Paper.Section15Steps
