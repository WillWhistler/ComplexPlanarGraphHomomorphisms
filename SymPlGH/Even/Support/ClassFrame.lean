module

public import SymPlGH.Even.Support.ClassUnit
public import SymPlGH.Even.Support.CodePower
public import SymPlGH.Even.Support.FactorCode
public import SymPlGH.Problem.Native.NativeOriginalThreeCodeBank
public import SymPlGH.Decision.Even.Bound.FrameDims

/-!
# The regular frame of the class carrier

See Theorem 42.2 with Theorem 13.16 and Lemma 14.24: each `D_s` has its single-code regular frame `K_s`,
and inserting the normalized frame unit embeds `D_s^a` into `K_s D_s^a`, a sum of copies of `K_s`
by successive merges; all these frames have dimension at most `k`.

The class carrier `D_R` (the carry of power zero) is the code of the fine regular bank factor of the record frame
(`exists_originalRightFineRegularBankFactor`), on the neutral class chart. Read as a placed code (`factorCode`), its
code wire is natively isometric to the carry of power zero (`classCodeWire_dominated`), so every power of `D_R` is
dominated by one regular frame, of dimension at most `q!` (`exists_classFrame_dims`, `exists_classFrame`). With one
class, `D_R` is a line and its powers are dominated by the unit object. There are at most `q` classes
(`card_fine_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker BigOperators

section Line

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **A line with a nonzero native state is dominated by the unit object.** -/
theorem dominated_unit_of_line {Y : NativeObject R} (Mi : MirrorData R) (line : Fintype.card Y.X = 1)
    (v : Matrix Y.X Unit ℂ) (hv : v ∈ (unitObj R).Hom Y) (live : v ≠ 0) :
    Dominated Y (fun _ : Unit => unitObj R) := by
  obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.1 line
  have entry : v x₀ () ≠ 0 := by
    intro h
    apply live
    ext x u
    cases u
    rw [hx₀ x]
    exact h
  let s : ℝ := ‖v x₀ ()‖
  have spos : 0 < s := norm_pos_iff.2 entry
  have sne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr spos.ne'
  refine Dominated.of_isometry () ((s : ℂ)⁻¹ • vᴴ) (Submodule.smul_mem _ _ (adjoint_mem Mi hv)) ?_
  ext x y
  rw [hx₀ x, hx₀ y, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq]
  have real : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by simp
  rw [real, smul_eq_mul, smul_eq_mul, Fintype.sum_unique]
  simp only [Matrix.conjTranspose_apply]
  have hv2 : v x₀ default * star (v x₀ default) = (s : ℂ) ^ 2 := by
    rw [show star (v x₀ default) = (starRingEnd ℂ) (v x₀ default) from rfl, Complex.mul_conj']
  rw [hv2]
  field_simp

/-- **Powers of a line are dominated by the unit object.** -/
theorem linePower_dominated (Mi : MirrorData R) {Y : NativeObject R} (hY : Dominated Y (fun _ : Unit => unitObj R)) :
    ∀ m : ℕ, Dominated (wordObj (fun _ : Unit => Y) (List.replicate m ())) (fun _ : Unit => unitObj R)
  | 0 => Dominated.single () rfl
  | m + 1 => by
    have t := (hY.tensor (linePower_dominated Mi hY m)).reindex
      (C := fun _ : Unit => (unitObj R).tensor (unitObj R)) (fun _ => ()) (fun _ => rfl)
    refine t.trans fun _ => ?_
    refine Dominated.of_isometry () (lunit (unitObj R))ᴴ (adjoint_mem Mi (lunit_mem _)) ?_
    rw [Matrix.conjTranspose_conjTranspose]
    exact lunit_coiso _

end Line

/-- Domination of one object by another passes to powers. -/
theorem power_dominated {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {Y Z : NativeObject R}
    (h : Dominated Y (fun _ : Unit => Z)) : ∀ m : ℕ,
    Dominated (wordObj (fun _ : Unit => Y) (List.replicate m ())) (fun _ : Unit => wordObj (fun _ : Unit => Z)
      (List.replicate m ()))
  | 0 => Dominated.single () rfl
  | m + 1 => (h.tensor (power_dominated h m)).reindex (fun _ => ()) (fun _ => rfl)

section Frame

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "TC" => FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard
  C.fine C.fine

/-- The chart of the carry of power zero is the neutral class chart. -/
theorem carryZero_chart : (C.cut (degreePower C divides twoPower 0)).chart =
    physicalPinChart (singleHostNumbering (rightCarryColour q q)) * NativeCarryChart.neutralChart TC := by
  rw [C.cut_chart, degreePower_zero]
  simp only [pow_zero]
  rfl

/-- **There are at most `q` classes**: the classes are the rays of the reader columns of the `q` colours. -/
theorem card_fine_le : Fintype.card Fine ≤ q := by
  have h := Decision.Even.Bound.card_fieldReaderClass_le
    (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
  rwa [Fintype.card_fin] at h

variable (DL) in
include DL in
/-- **Every power of the class carrier is dominated by one object of dimension at most `q!`** (Theorem 42.2):
its regular frame `K_R`, or the unit object when there is one class. The field contains `√t` (`dRead`) and
the rays are finite (finite type). -/
theorem exists_classFrame_dims (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale (TC).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    ∃ K : NativeObject D.residuePalette, Fintype.card K.X ≤ q.factorial ∧ ∀ m : ℕ,
      Dominated (wordObj (fun _ : Unit => carryObj C (degreePower C divides twoPower 0)) (List.replicate m ()))
        (fun _ : Unit => K) := by
  by_cases one : Fintype.card Fine = 1
  · refine ⟨unitObj _, ?_, linePower_dominated (MirrorData.ofControl DR.control)
      (dominated_unit_of_line (MirrorData.ofControl DR.control) one (classUnit C divides twoPower)
        (classUnit_mem C divides twoPower) (classUnit_ne_zero C divides twoPower))⟩
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  · have pos : 0 < Fintype.card Fine := Fintype.card_pos
    have full : Fintype.card Fine = (Fintype.card Fine - 2) + 2 := by omega
    obtain ⟨g, -, point⟩ := D.exists_originalBankRightFineOwnPassage DL DR C
    obtain ⟨⟨width, shore, seed, placement, probes, exchange, exchangeRead, square, braid, adjoint, fixed, copyRead,
      natural, finiteF⟩, hw, hs, hc, hu⟩ := D.exists_originalRightFineRegularBankFactor TC DR.control
        (fun _ : NativeSourceUnit period phasePeriod => g) name point DR.typed dRoot dRead finite
    change width = 1 at hw
    change shore = true at hs
    subst hw hs
    let E : NativeRegularBankFactor D true (rightCarryColour q q) (NativeSourceUnit period phasePeriod) Fine :=
      ⟨1, true, seed, placement, probes, exchange, exchangeRead, square, braid, adjoint, fixed, copyRead, natural,
        finiteF⟩
    let Q := factorCode E DR.control name hu finite (Fintype.card Fine - 2) full
    refine ⟨Q.regularFrame, ?_, fun m => ?_⟩
    · refine (Decision.Even.Bound.card_regularFrame_le Q).trans (Nat.factorial_le ?_)
      have h : Fintype.card Fine ≤ q := card_fine_le
      change Fintype.card Fine - 2 + 2 ≤ q
      omega
    have wire : Dominated (carryObj C (degreePower C divides twoPower 0)) (fun _ : Unit => Q.codeObj 1) := by
      have hc' := eq_of_heq hc
      refine Dominated.of_isometry () ((1 : Matrix Fine Fine ℂ).submatrix (oneCodeIndex Fine) id) ?_ ?_
      · refine mem_hom_iff.2 (mem_nativeSpan_transfer (carryObj C (degreePower C divides twoPower 0)).proj ?_ rfl rfl
          rfl (carryCurrent_zero C divides twoPower))
        change (C.cut (degreePower C divides twoPower 0)).chart * (C.cut (degreePower C divides twoPower 0)).chartᴴ =
          placement.inclusion 1 * (1 : Matrix Fine Fine ℂ).submatrix (oneCodeIndex Fine) id *
            (C.cut (degreePower C divides twoPower 0)).chartᴴ
        rw [Matrix.mul_submatrix_one, Function.comp_id, hc', carryZero_chart]
      · have iso : ((1 : Matrix Fine Fine ℂ).submatrix (oneCodeIndex Fine) id)ᴴ *
            (1 : Matrix Fine Fine ℂ).submatrix (oneCodeIndex Fine) id = (1 : Matrix Fine Fine ℂ) := by
          rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv, Matrix.one_mul,
            Matrix.submatrix_id_id]
        exact iso
    exact (power_dominated wire m).trans fun _ => Q.codePower_dominated m

variable (DL) in
include DL in
/-- **Every power of the class carrier is dominated by one object** (Theorem 42.2): its regular frame `K_R`, or the
unit object when there is one class. The field contains `√t` (`dRead`) and the rays are finite (finite type). -/
theorem exists_classFrame (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale (TC).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    ∃ K : NativeObject D.residuePalette, ∀ m : ℕ,
      Dominated (wordObj (fun _ : Unit => carryObj C (degreePower C divides twoPower 0)) (List.replicate m ()))
        (fun _ : Unit => K) :=
  (exists_classFrame_dims DL C divides twoPower name dRoot dRead finite).imp fun _ h => h.2

end Frame

end SymPlGH.Even.Support
