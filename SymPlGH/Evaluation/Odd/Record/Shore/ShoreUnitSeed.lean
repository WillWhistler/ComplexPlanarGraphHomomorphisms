module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSeedMember

/-!
# The matrices of the left shore with the seed source at the flat field (Section 44)

Section 15 (the seed v : K → W is the opening of the state U w / |U w| of V), Lemma 15.16 (the seed
is the image of the conjugate of the flat field on that opposite leg; `f = κ w̄`).

The matrices of the left shore fix a seed source `w₀` with `f = κ w̄₀` for the flat field `f` of the fine palette. Taking
`κ = 1`, i.e. `w₀ = f̄`, changes the normalized seed `w` by the phase `κ̄ / |κ|` and nothing else
(`ShoreMatrices.unitSeed`). At `κ = 1` the seed is `(q |S|)^(-1/2) H f̄` (`unitSeed_w_eq`), a member of the exact bank at
the pin chart of `V` (`unitSeed_w_mem`): the scale is read by the square roots of `q` and `|S|` in the field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker ComplexConjugate

section Columns

variable {Y : Type} [Fintype Y]

/-- The squared norms of a column sum to `uᴴ u`. -/
theorem sum_normSq_col (u : Matrix Y Unit ℂ) :
    ((∑ b, Complex.normSq (u b ()) : ℝ) : ℂ) = (uᴴ * u) () () := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

/-- **Normalizing a nonzero multiple** multiplies the normalization by the phase of the scalar. -/
theorem normalizedColumn_smul (u : Matrix Y Unit ℂ) {c : ℂ} (_hc : c ≠ 0) :
    normalizedColumn (c • u) = (((‖c‖⁻¹ : ℝ) : ℂ) * c) • normalizedColumn u := by
  unfold normalizedColumn
  have hs : ∑ b, Complex.normSq ((c • u) b ()) = Complex.normSq c * ∑ b, Complex.normSq (u b ()) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul]
  rw [hs, Real.sqrt_mul (Complex.normSq_nonneg c), ← Complex.norm_def, mul_inv, smul_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  push_cast
  ring

end Columns

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The seed source at the flat field: `w₀ = f̄`. -/
abbrev flatSource : Fin q → ℂ := fun j => star (M.X.presentation.field.complexEmbedding (M.X.fieldR j))

/-- The flat source is the conjugate of `κ` times `w₀`. -/
theorem flatSource_eq (j : Fin q) : flatSource M j = star M.κ * M.w₀ j := by
  unfold flatSource
  rw [M.field j, star_mul', star_star]

/-- The flat source is the conjugate of `κ` times `w₀`, as vectors. -/
theorem flatSource_eq_smul : flatSource M = star M.κ • M.w₀ := by
  funext j
  rw [flatSource_eq]
  rfl

/-- The column of the source of the seed at the flat field. -/
abbrev flatColumn : Matrix (Fin q) Unit ℂ :=
  Matrix.of fun b _ => (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ flatSource M) b

/-- The column of the source of the seed at the source of the matrices. -/
abbrev sourceColumn : Matrix (Fin q) Unit ℂ :=
  Matrix.of fun b _ => (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ M.w₀) b

/-- The flat column is the conjugate of `κ` times the source column. -/
theorem flatColumn_eq_smul : flatColumn M = star M.κ • sourceColumn M := by
  ext b u
  simp only [flatColumn, sourceColumn, Matrix.of_apply, Matrix.smul_apply, flatSource_eq_smul, Matrix.mulVec_smul,
    Pi.smul_apply]

/-- The source column is nonzero. -/
theorem sourceColumn_ne : sourceColumn M ≠ 0 := by
  intro h
  have hn := M.w_norm
  rw [M.w_eq] at hn
  change ((normalizedColumn (sourceColumn M))ᴴ * normalizedColumn (sourceColumn M)) () () = 1 at hn
  rw [h] at hn
  simp [normalizedColumn] at hn

/-- The normalized flat column is the unit-phase multiple of `w`. -/
theorem unitSeed_w_eq_phase :
    normalizedColumn (flatColumn M) = (((‖star M.κ‖⁻¹ : ℝ) : ℂ) * star M.κ) • M.w := by
  rw [flatColumn_eq_smul, normalizedColumn_smul _ (star_ne_zero.mpr M.κ_ne), M.w_eq]

/-- **The matrices of the left shore with the seed source at the flat field** (`κ = 1`, Lemma 15.16). -/
def ShoreMatrices.unitSeed : pair.ShoreMatrices C finite charts :=
  { M with
    w₀ := flatSource M
    w₀_ne := by
      intro h
      apply M.w₀_ne
      funext j
      have := congrFun h j
      rw [flatSource_eq] at this
      exact (mul_eq_zero.mp this).resolve_left (star_ne_zero.mpr M.κ_ne)
    w₀_support := fun a => by
      rw [flatSource_eq]
      constructor
      · intro h
        exact (M.w₀_support a).mp (right_ne_zero_of_mul h)
      · intro h
        exact mul_ne_zero (star_ne_zero.mpr M.κ_ne) ((M.w₀_support a).mpr h)
    w₀_image := fun b => by
      rw [flatSource_eq_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      constructor
      · intro h
        exact (M.w₀_image b).mp (right_ne_zero_of_mul h)
      · intro h
        exact mul_ne_zero (star_ne_zero.mpr M.κ_ne) ((M.w₀_image b).mpr h)
    κ := 1
    κ_ne := one_ne_zero
    field := fun j => by
      rw [one_mul]
      unfold flatSource
      rw [star_star]
    w := normalizedColumn (flatColumn M)
    w_norm := by
      apply normalizedColumn_norm
      rw [flatColumn_eq_smul]
      exact smul_ne_zero (star_ne_zero.mpr M.κ_ne) (sourceColumn_ne M)
    w_literal := fun s x x' => by
      rw [unitSeed_w_eq_phase, Matrix.mul_smul, M.w_literal s x x']
      split_ifs <;> simp
    w_eq := rfl
    κL := M.κL * (star M.κ)⁻¹
    κL_ne := mul_ne_zero M.κL_ne (inv_ne_zero (star_ne_zero.mpr M.κ_ne))
    fieldL_seed := fun j => by
      rw [M.fieldL_seed j, flatSource_eq_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        inv_mul_cancel_left₀ (star_ne_zero.mpr M.κ_ne)] }

/-- The unit vector of the unit seed is the normalized flat column. -/
theorem unitSeed_w : (ShoreMatrices.unitSeed M).w = normalizedColumn (flatColumn M) := rfl

/-- The column of the conjugate flat field. -/
abbrev flatCol : Matrix (Fin q) Unit ℂ := Matrix.of fun j _ => flatSource M j

/-- The flat column is the Hadamard class scale times the core applied to the flat columns. -/
theorem flatColumn_eq : flatColumn M = hadamardClassScale (Fin q) • (core D.presentation * flatCol M) := by
  ext b u
  simp only [flatColumn, flatCol, Matrix.of_apply, MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Gram entry of the flat columns is the size of the right support. -/
theorem flatCol_gram : ((flatCol M)ᴴ * flatCol M) () () = (pair.rightSupport.card : ℂ) := by
  rw [Matrix.mul_apply]
  have e : ∀ j : Fin q, (flatCol M)ᴴ () j * flatCol M j () = if j ∈ pair.rightSupport then 1 else 0 := by
    intro j
    simp only [flatCol, flatSource, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
    split_ifs with hj
    · rw [mul_comm]
      exact M.X.unitR j hj
    · rw [M.X.offR j hj, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- The squared norm of the flat column is the size of the right support. -/
theorem flatColumn_normSq :
    ∑ b, Complex.normSq (flatColumn M b ()) = (pair.rightSupport.card : ℝ) := by
  apply Complex.ofReal_injective
  rw [sum_normSq_col, flatColumn_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (core D.presentation)ᴴ,
    M.hadamard.conjTranspose_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply,
    Matrix.smul_apply, flatCol_gram, hadamardClassScale_adjoint, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  unfold hadamardClassScale
  rw [Fintype.card_fin]
  have hq : (0 : ℝ) < q := by
    have : 0 < q := Fin.pos (Classical.arbitrary pair.rightSupport).val
    exact_mod_cast this
  have hs2 : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le, Complex.ofReal_natCast]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  rw [hs2]

/-- **The seed at the flat field** is `(q |S|)^(-1/2) H f̄` (Section 15 and Lemma 15.16). -/
theorem unitSeed_w_eq :
    (ShoreMatrices.unitSeed M).w = ((((Real.sqrt (pair.rightSupport.card : ℝ))⁻¹ : ℝ) : ℂ) *
      hadamardClassScale (Fin q)) • (core D.presentation * flatCol M) := by
  rw [unitSeed_w]
  unfold normalizedColumn
  rw [flatColumn_normSq, flatColumn_eq, smul_smul]

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

include xfer positive roots in
/-- **The seed at the flat field is a member** of the exact bank at the pin chart of `V` (Section 15 and Lemma 13.19):
the transferred source of the conjugate flat field, with the scale `(q |S|)^(-1/2)` read in the field. -/
theorem unitSeed_w_mem [NeZero period] :
    (ShoreMatrices.unitSeed M).w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)) := by
  have h := fineSeed_mem M.X
  rw [M.X.core] at h
  have h' := fineToLocal_currents xfer h
    (pr := currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (pr' := currents (leftWord D period 1)) (fun i => i.elim0) (fun i => by
      show reduceCurrent (FramedCyclicPresentation.localPalette D period) hl hr ((1, 0) : M.X.palette.PortCurrent) =
        baseCurrent D period false 1
      simp [reduceCurrent, baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, ZMod.cast_one hl])
  obtain ⟨tS, htS, rS⟩ := exists_root_sqrt roots (n := pair.rightSupport.card)
    (by have := Finset.card_le_univ pair.rightSupport; rwa [Fintype.card_fin] at this)
    (Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›))
  obtain ⟨tq, htq, rq⟩ := exists_root_sqrt roots (n := q) le_rfl positive
  have hsm := currentCodeMapBank_read_smul (inv_ne_zero (mul_ne_zero htS htq)) h'
  have e : (((Real.sqrt (pair.rightSupport.card : ℝ))⁻¹ : ℝ) : ℂ) * hadamardClassScale (Fin q) =
      D.presentation.field.complexEmbedding (tS * tq)⁻¹ := by
    rw [map_inv₀, map_mul, rS, rq]
    unfold hadamardClassScale
    rw [Fintype.card_fin]
    push_cast
    ring
  rw [unitSeed_w_eq, e]
  convert hsm using 3
  congr 1
  all_goals (funext x; exact Fin.elim0 x)

end SymPlGH.Evaluation.Odd.Record
