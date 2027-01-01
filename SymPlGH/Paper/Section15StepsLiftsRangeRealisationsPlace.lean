module

public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsUnit

/-!
# Section 15.11, Lemma 15.46 for the range of a projection on a string: the facts at a place

At a place, for the passages `FPc` of Lemma 15.39 read on the padded strings (`FinePasses39`):

* `cutStringThrough_host_rowSum`: the passage of a string of fine classes through the host fixes `𝟙`, read on
  `M ⊗ H`: `∑_w D((a, w'), (w, b)) = (ε^* E ε)(a, b)` (the vector `𝟙` passes every padded string);
* `liftedString_ones_range`: so `𝟙 ⊗ Ω` lies in the range of the encoding of every lift of a string;
* `capRow_ones`, `placeReadout_ones`: the readouts of the strings at the place carry `𝟙 ⊗ Ω` to `U 𝟙`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Passages

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The passage of a string through the host fixes `𝟙`**, read on `M ⊗ H`. -/
theorem cutStringThrough_host_rowSum (h39 : FinePasses39 M d sort pc FPc) (L : List FineLetter)
    (a : Gm × Gh) (w' : stringWire d L) (b : Gm × Gh) :
    ∑ w, liftHostPass (M := M) (sort := sort)
        (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T L)
        (a, w') (w, b) = hostCut M sort pc a b := by
  set Cc := strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl with hCc
  set c := cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [] L with hc
  set e : Gm × Gh → ℂ := Pi.single b 1 with he
  have h1 : ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Cc) *ᵥ
      (fun p : stringWire d L × (Gm × Gh) => e p.2) = fun p => (Cc *ᵥ e) p.2 := by
    funext ⟨w, y⟩
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : c *ᵥ (fun p : stringWire d L × (G × strType q (padded [])) => (Cc *ᵥ e) p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded []) *ᵥ (Cc *ᵥ e)) r.1 :=
    cutStringThrough_ones h39 L [] (Cc *ᵥ e)
  have h3 : ((Cc)ᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ
      (fun r : (G × strType q (padded [])) × stringWire d L =>
        (returning (shoreKindCharts M) sort pc (padded []) *ᵥ (Cc *ᵥ e)) r.1) =
      fun r => ((Cc)ᴴ *ᵥ (returning (shoreKindCharts M) sort pc (padded []) *ᵥ (Cc *ᵥ e))) r.1 := by
    funext ⟨x, w⟩
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have key : liftHostPass (M := M) (sort := sort)
      (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T L) *ᵥ
        (fun p : stringWire d L × (Gm × Gh) => e p.2) = fun r => (hostCut M sort pc *ᵥ e) r.1 := by
    rw [liftHostPass, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hCc, ← hc, h1, h2, h3]
    funext r
    simp only [hostCut, ← hCc, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have k := congrFun key (a, w')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, he, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at k
  exact k

/-- **`𝟙 ⊗ Ω` lies in the range of the encoding of every lift of a string**, at a place. -/
theorem liftedString_ones_range (hpc : IsPlace M sort pc) (h39 : FinePasses39 M d sort pc FPc) {L : List FineLetter}
    (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L) :
    ∃ x : Yw.Λ.L → ℂ, liftEncoding Yw *ᵥ x = fun a => capVec M sort pc (a.1, a.2.2) :=
  liftEncoding_ones_range hpc (fun T => FPc (padded T)) Yw (cutStringThrough_host_rowSum h39 L)

/-- **The readout of the empty string carries `𝟙 ⊗ Ω` to `𝟙`**, at the scale `λ₀` of the Gram of the cap. -/
theorem capRow_ones (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1) :
    capRow M d sort pc lam *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)) =
      realUnitPow M sort pc (wordLen ([] : List FineLetter)) *ᵥ (shoreFamily M).frameUnit sort := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  funext z
  have e := congrFun (congrArg (fun A => A *ᵥ (shoreFamily M).frameUnit sort) hgram) z.1
  simp only [← Matrix.mulVec_mulVec] at e
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at e
  simp only [Pi.smul_apply, smul_eq_mul, CodeFamily.frameUnit, mul_one] at e
  have r : (realUnitPow M sort pc (wordLen ([] : List FineLetter)) *ᵥ (shoreFamily M).frameUnit sort) z = 1 := by
    simp [realUnitPow, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, Finset.sum_ite_eq]
  rw [r]
  have l : (capRow M d sort pc lam *ᵥ (fun p => capVec M sort pc (p.1, p.2.2))) z =
      lam⁻¹ * (legCap (shoreKindCharts M) sort pc *ᵥ capVec M sort pc) z.1 := by
    simp only [capRow, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Finset.mul_sum, mul_assoc]
  rw [l, show capVec M sort pc = (legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort from rfl, e,
    inv_mul_cancel₀ hlam]

end Passages

section Charged

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}

/-- **The readouts of the strings at a place carry `𝟙 ⊗ Ω` to `U 𝟙`.** -/
theorem placeReadout_ones (hpc : IsPlace M sort pc) (positive : 0 < q) (L : List FineLetter) :
    placeReadout M d sort pc FPc L *ᵥ (fun p => capVec M sort pc (p.1, p.2.2)) =
      realUnitPow M sort pc (wordLen L) *ᵥ (shoreFamily M).frameUnit sort := by
  cases L with
  | nil =>
    obtain ⟨hgram, hlam0⟩ := place_legCap_gram hpc
    exact capRow_ones _ (by exact_mod_cast hlam0.ne') hgram
  | cons l L => exact stringJ_ones hpc M.hadamard positive _ L l

end Charged

end SymPlGH.Paper.Section15Steps
