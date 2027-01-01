module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Intertwining the two summands of the split chart action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker Classical

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {U H L Y Z : Type} [Fintype U] [DecidableEq U] [Fintype H]
  [Fintype Y] [DecidableEq Y] [Fintype Z]

private theorem chart_summand_action
    (B : H → Matrix Y Y ℂ) (B' : L → Matrix Y Y ℂ)
    (Q : Matrix U U ℂ) (T : Matrix H L ℂ) (E : Matrix Y Y ℂ)
    (hs : ∀ l, ∑ h, T h l • B h = E * B' l) :
    chartActBeside U (chartSliceArray B) * ((Q ⊗ₖ T) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Q ⊗ₖ E) * chartActBeside U (chartSliceArray B') := by
  ext ⟨i, v⟩ ⟨⟨j, l⟩, w⟩
  have h := congrArg (fun X : Matrix Y Y ℂ => Q i j * X v w) (hs l)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, chartActBeside_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    chartSliceArray, Matrix.of_apply]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

omit [Fintype H] in
/-- The columns of the split action are the products of the two families of slices. -/
theorem chart_summand_direct [Fintype L] (U : Type) [Fintype U] [DecidableEq U]
    (B : L → Matrix Y Y ℂ) (F G : H → Matrix Y Y ℂ) (V : Matrix (H × H) L ℂ)
    (hs : ∀ h k, ∑ l, Vᴴ l (h,k) • B l = F h * G k) :
    chartActBeside U (chartSliceArray B) *
      (((1 : Matrix U U ℂ) ⊗ₖ V)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
    chartActBeside U (chartSliceArray (fun p : H × H => F p.1 * G p.2)) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have he := chart_summand_action B (fun p : H × H => F p.1 * G p.2)
    (1 : Matrix U U ℂ) Vᴴ 1 (fun ⟨h,k⟩ => by rw [Matrix.one_mul]; exact hs h k)
  rwa [Matrix.one_kronecker_one, Matrix.one_mul] at he

private theorem chart_summand_contraction (B : H → Matrix Y Y ℂ)
    (z : Z → Matrix U U ℂ) (T : Z → Matrix H H ℂ) (E : Z → Matrix Y Y ℂ)
    (hs : ∀ a l, ∑ h, T a h l • B h = E a * B l) :
    chartActBeside U (chartSliceArray B) *
      ((∑ a, z a ⊗ₖ T a) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    (∑ a, z a ⊗ₖ E a) * chartActBeside U (chartSliceArray B) := by
  rw [sum_kronecker_place, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun a _ => chart_summand_action B B (z a) (T a) (E a) (hs a)

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀" => (Equiv.prodAssoc U H H).symm
local notation "Iₕ" => (1 : Matrix H H ℂ)
local notation "Iᵧ" => (1 : Matrix Y Y ℂ)

variable [DecidableEq H] (F G : H → Matrix Y Y ℂ) (z : Z → Matrix U U ℂ)
  (R : Z → Matrix H H ℂ) (E : Z → Matrix Y Y ℂ)

/-- The first numbered summand acts directly on the first leg. -/
theorem chart_summand_first (hs : ∀ a l, ∑ h, R a h l • F h = E a * F l) :
    chartActBeside U (chartSliceArray (fun p : H × H => F p.1 * G p.2)) *
      ((((∑ a, z a ⊗ₖ R a) ⊗ₖ Iₕ).submatrix s₀ s₀) ⊗ₖ Iᵧ) =
    (∑ a, z a ⊗ₖ E a) * chartActBeside U (chartSliceArray (fun p : H × H => F p.1 * G p.2)) := by
  have hf : ((∑ a, z a ⊗ₖ R a) ⊗ₖ Iₕ).submatrix s₀ s₀ =
      ∑ a, z a ⊗ₖ (R a ⊗ₖ Iₕ) := by
    rw [sum_kronecker_place]
    ext ⟨i, l, m⟩ ⟨j, l', m'⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_symm_apply, mul_assoc]
  rw [hf]
  refine chart_summand_contraction _ z (fun a => R a ⊗ₖ Iₕ) E ?_
  rintro a ⟨l,m⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Matrix.smul_mul, ← Matrix.sum_mul,
    hs, Matrix.mul_assoc]

omit [DecidableEq H] in
/-- Transporting the second numbered summand uses the mixed passage before its action. -/
theorem chart_summand_second (C : Matrix (H × Z) (Z × H) ℂ)
    (hs : ∀ a l, ∑ h, R a h l • G h = E a * G l)
    (hm : ∀ a l, E a * F l = ∑ k, ∑ b, C (b,k) (a,l) • (F b * E k)) :
    chartActBeside U (chartSliceArray (fun p : H × H => F p.1 * G p.2)) *
      (((∑ k, (∑ a, z a ⊗ₖ passageBlock C k a) ⊗ₖ R k).submatrix s₀ s₀) ⊗ₖ Iᵧ) =
    (∑ a, z a ⊗ₖ E a) * chartActBeside U (chartSliceArray (fun p : H × H => F p.1 * G p.2)) := by
  have hf : (∑ k, (∑ a, z a ⊗ₖ passageBlock C k a) ⊗ₖ R k).submatrix s₀ s₀ =
      ∑ a, z a ⊗ₖ (∑ k, passageBlock C k a ⊗ₖ R k) := by
    ext ⟨i, l, m⟩ ⟨j, l', m'⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_symm_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hf]
  refine chart_summand_contraction _ z (fun a => ∑ k, passageBlock C k a ⊗ₖ R k) E ?_
  rintro a ⟨l,m⟩
  simp only [Matrix.sum_apply, Finset.sum_smul, ← Matrix.mul_assoc, hm, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.kroneckerMap_apply, mul_smul, ← Matrix.mul_smul,
    ← Finset.smul_sum, ← Matrix.mul_sum, hs, Matrix.mul_assoc, passageBlock]
  rw [Matrix.mul_smul (E k), Matrix.smul_mul]

/-- Expansion of the second opened projection along the blocks of the passage. -/
theorem chart_summand_after {σ : Type} [Fintype σ] [DecidableEq σ] {D : FrobCodeFamily σ}
    {Cs : D.Coords} {k : ℕ} (R : Cs.FrameResolution k) (V : D.Carrier H)
    (s : σ) (act : Matrix H ((D.code s).H × H) ℂ) (x : Cs.X s) :
    afterCarrier (R.carrierPass V) (R.openedProj s act x) =
    ∑ b, (∑ a, (R.z s a x)ᴴ ⊗ₖ passageBlock (V.pass s) b a) ⊗ₖ placeSlice act b := by
  unfold FrobCodeFamily.Coords.FrameResolution.openedProj
  rw [afterCarrier_sum]
  simp only [afterCarrier_kron, carrierPass_conj_z]

end SymPlGH.Paper.Section15Steps
