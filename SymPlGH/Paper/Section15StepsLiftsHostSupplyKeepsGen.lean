module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps

/-!
# (15.keeps) at the padded strings: the passages keep the part of grade zero over a variable `K`

The declarations of `Section15StepsLiftsHostSupplyKeeps` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

attribute [local simp] Function.swap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

variable (M K sort) in
/-- The chart of the padded string with the list adjoined. -/
abbrev paddedChartGen (T : List Bool) :
    WordChart (FramedCyclicPresentation.localPalette D period) (G × strType q (padded T)) :=
  (K.listChart sort).tensor (K.legString (padded T))

theorem finePassOf_onRangeGen {T : List Bool}
    (W : FinePasses K sort (shoreFineWires M d) pc T) (b : Bool) :
    PassageOnRange (returning K sort pc T) (finePassOfGen W b) := by
  cases b
  · exact W.onRangeL
  · exact W.onRangeR

theorem paddedFinePass_memGen (Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period))
    {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc (padded T)) (b : Bool) :
    finePassOfGen W b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (paddedChartGen M K sort T).side)
      (Fin.append (paddedChartGen M K sort T).side (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 (paddedChartGen M K sort T).current) (Fin.append (paddedChartGen M K sort T).current 0)
      (orderedProductChart (d.F.chart b) (paddedChartGen M K sort T).chart)
      (orderedProductChart (paddedChartGen M K sort T).chart (d.F.chart b)) := by
  cases b
  · have h := Ad.adjoint_mem W.realL
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordL,
      WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h
    exact h
  · have h := Ad.adjoint_mem W.realR
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordR,
      WordChart.tensor_chart _ (shoreFineWires M d).wordR] at h
    exact h

/-- **The projection of a padded string is realisable** in the chart of the string: close the last fine wire
of `c cᴴ = Q ⊗ 1` and rescale. -/
theorem returning_memGen (Ad : BankAdjointData (FramedCyclicPresentation.localPalette D period))
    {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc (padded T)) :
    returning K sort pc (padded T) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (paddedChartGen M K sort T).side (paddedChartGen M K sort T).side (paddedChartGen M K sort T).current
      (paddedChartGen M K sort T).current (paddedChartGen M K sort T).chart (paddedChartGen M K sort T).chart := by
  have hc := finePassOf_onRangeGen W false
  have hmem := paddedFinePass_memGen Ad W false
  have hadj := Ad.adjoint_mem hmem
  have hser := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.F.isometry false) (paddedChartGen M K sort T).iso) hadj hmem
  rw [hc.2.1] at hser
  have htr := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_traceLastCharged
    (d.F.isometry false) hser
  have e : (Matrix.of fun y x => ∑ k, (returning K sort pc (padded T) ⊗ₖ
      (1 : Matrix (fineWire d false) (fineWire d false) ℂ)) (y, k) (x, k)) =
      ((Fintype.card (fineWire d false) : ℕ) : ℂ) • returning K sort pc (padded T) := by
    ext y x
    simp only [Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  rw [e] at htr
  haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_invNatSmul htr
    (Fintype.card_ne_zero (α := fineWire d false))
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := fineWire d false))), one_smul] at hs

end Shore

section Final

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

theorem finePassOf_seedGen {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc T)
    (b : Bool) : Transparent (finePassOfGen W b) W.seed := by
  cases b
  · exact W.seed_transparentL
  · exact W.seed_transparentR

/-- **(15.keeps) at a padded string**: the passage of a string of fine classes through `T⁺`, cut to `T⁺`,
commutes with the part of grade zero of the string. -/
theorem keeps_paddedGradeZeroGen (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses K sort (shoreFineWires M d) pc (padded T))
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ Pz.P) *
        (stringPass d (finePassOfGen W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning K sort pc (padded T))) =
      (stringPass d (finePassOfGen W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning K sort pc (padded T))) *
        (Pz.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange (returning K sort pc (padded T)) (finePassOfGen W b) :=
    finePassOf_onRangeGen W
  have hQ : (returning K sort pc (padded T))ᴴ = returning K sort pc (padded T) ∧
      returning K sort pc (padded T) * returning K sort pc (padded T) =
        returning K sort pc (padded T) := by
    haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat (returning K sort pc (padded T)) with hJdef
  refine keeps_cut_of_compressed d hJ (finePassOfGen W) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (finePassOfGen W b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := paddedChartGen M K sort T with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (by rw [hJ.2]; exact returning_memGen Ad W)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (paddedFinePass_memGen Ad W b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = finePassOfGen W b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          returning K sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning K sort pc (padded T) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * finePassOfGen W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (returning K sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
              finePassOfGen W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning K sort pc (padded T)) := by
            rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
        _ = finePassOfGen W b := by
            refine compress_passage_ext fun a a' => ?_
            rw [passageBlock_mul_cut, passageBlock_cut_mul, ((hc b).2.2.1 a a').2, ((hc b).2.2.1 a a').1]
    rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
      conjTranspose_one, ← core]
    simp only [Matrix.mul_assoc]
    rfl
  have hseed : ∀ b, Transparent (u b) (Jᴴ *ᵥ W.seed) := fun b =>
    compressPass_transparent hJ (hc b) W.seed_mem (finePassOf_seedGen W b)
  have ht0 : Jᴴ *ᵥ W.seed ≠ 0 := by
    intro h0
    apply W.seed_ne
    rw [← W.seed_mem, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hP1 : Pz.P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by rw [Pz.eq]; exact gradeZeroProj_ones d L
  exact keeps_of_transparent_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L)
    (stringPass_rowSum_of d u hh (fun b a => compressPass_rowSum hJ (hc b) a) L) ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    Pz.herm Pz.idem (SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer Pz.actual) hP1

/-- **The passages of every object of grade zero keep the object**, at every padded string. -/
theorem GradeZeroRangeGen.keepsAll (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRangeGen M K d sort pc FP) : X.KeepsAll := by
  rcases X.admitted with h | h
  · intro T
    rw [h]
    exact keeps_paddedGradeZeroGen xfer conj keep (FP T) X.word X.part
  · exact GradeZeroRangeGen.keepsAll_of_commutes X fun _ W => KeepsEveryWire.atListGen h.2.2 W

end Final

end SymPlGH.Paper.Section15Steps
