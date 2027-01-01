module

public import SymPlGH.Paper.Section15GradeZeroKeepsAll

/-!
# Section 15.10, (O2): (15.keeps) at every wire that the fine classes pass

For a wire `𝒯` that the fine classes pass (`PassageTest`: a charted wire cut by a projection `Q`, with realisable
passages of the fine classes through the range, the Yang–Baxter relation and a common nonzero transparent vector),
the passage of a string of fine classes through `𝒯` commutes with every realisable orthogonal projection on the
string that fixes `𝟙`. So such a projection, below the part of grade zero, is a projection of (O2):

* `PassageTest.pass_mem`, `PassageTest.Q_mem`: the passages and the projection `Q` in the local palette;
* `PassageTest.onRange`, `PassageTest.seed_transparent`: the passages of both sides on the range, the seed;
* `keeps_cut_of_fixed_test`, `keepsEveryWire_of_fixed`: (15.keeps) for a realisable orthogonal projection fixing
  `𝟙`, at every wire that the fine classes pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "LP" => FramedCyclicPresentation.localPalette D period

theorem PassageTest.onRange (W : PassageTest M d Y) (b : Bool) : PassageOnRange W.Q (W.pass M d b) := by
  cases b
  · exact W.onRangeL
  · exact W.onRangeR

theorem PassageTest.seed_transparent (W : PassageTest M d Y) (b : Bool) : Transparent (W.pass M d b) W.seed := by
  cases b
  · exact W.seed_transparentL
  · exact W.seed_transparentR

theorem PassageTest.blocks_herm (W : PassageTest M d Y) (b : Bool) (a a' : fineWire d b) :
    (passageBlock (W.pass M d b) a a')ᴴ = passageBlock (W.pass M d b) a a' := by
  cases b
  · exact W.blocks_hermL a a'
  · exact W.blocks_hermR a a'

/-- **The passages of the fine classes through a wire that they pass are realisable** in the local palette, from
the fine wire beside the wire to the wire beside the fine wire. -/
theorem PassageTest.pass_mem (Ad : BankAdjointData LP) (W : PassageTest M d Y) (b : Bool) :
    W.pass M d b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) W.A.side) (Fin.append W.A.side (fun _ : Fin 1 => d.F.shore b))
      (Fin.append 0 W.A.current) (Fin.append W.A.current 0)
      (orderedProductChart (d.F.chart b) W.A.chart) (orderedProductChart W.A.chart (d.F.chart b)) := by
  cases b
  · have h := Ad.adjoint_mem W.realL
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordL,
      WordChart.tensor_chart _ (shoreFineWires M d).wordL] at h
    exact h
  · have h := Ad.adjoint_mem W.realR
    rw [Matrix.conjTranspose_conjTranspose, WordChart.tensor_chart (shoreFineWires M d).wordR,
      WordChart.tensor_chart _ (shoreFineWires M d).wordR] at h
    exact h

/-- **The projection of a wire that the fine classes pass is realisable** in its chart: close the last fine wire
of `c cᴴ = Q ⊗ 1` and rescale. -/
theorem PassageTest.Q_mem (Ad : BankAdjointData LP) (W : PassageTest M d Y) :
    W.Q ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank W.A.side W.A.side W.A.current
      W.A.current W.A.chart W.A.chart := by
  have hc := W.onRange false
  have hmem := W.pass_mem Ad false
  have hadj := Ad.adjoint_mem hmem
  have hser := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (d.F.isometry false) W.A.iso) hadj hmem
  rw [hc.2.1] at hser
  have htr := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_traceLastCharged
    (d.F.isometry false) hser
  have e : (Matrix.of fun y x => ∑ k, (W.Q ⊗ₖ (1 : Matrix (fineWire d false) (fineWire d false) ℂ)) (y, k) (x, k)) =
      ((Fintype.card (fineWire d false) : ℕ) : ℂ) • W.Q := by
    ext y x
    simp [kroneckerMap_apply, Matrix.one_apply, Finset.sum_const, Finset.card_univ, mul_comm]
  rw [e] at htr
  have : Nonempty (fineWire d false) := FineCodeData.nonempty d false
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_invNatSmul htr
    (Fintype.card_ne_zero (α := fineWire d false))
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := fineWire d false))), one_smul] at hs

/-- **(15.keeps) on the cut space, at a wire that the fine classes pass**: the passage of a string of fine classes
through `𝒯`, cut to the range of `Q`, commutes with every realisable orthogonal projection on the string that
fixes `𝟙`. -/
theorem keeps_cut_of_fixed_test (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (W : PassageTest M d Y)
    (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pmᴴ = Pm) (hPi : Pm * Pm = Pm)
    (hPr : StringRealisable M d L L Pm) (hP1 : Pm *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Pm) *
        (stringPass d (W.pass M d) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ W.Q)) =
      (stringPass d (W.pass M d) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ W.Q)) *
        (Pm ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange W.Q (W.pass M d b) := W.onRange
  have hQ : W.Qᴴ = W.Q ∧ W.Q * W.Q = W.Q := by
    have : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat W.Q with hJdef
  refine keeps_cut_of_compressed d hJ (W.pass M d) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (W.pass M d b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := W.A with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side
      Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (by rw [hJ.2]; exact W.Q_mem Ad)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b)
        (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b)
        (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (W.pass_mem Ad b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = W.pass M d b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          W.Q ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) *
          ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.Q := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * W.pass M d b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (W.Q ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * W.pass M d b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ W.Q) := by
            rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
        _ = W.pass M d b := by
            refine compress_passage_ext fun a a' => ?_
            rw [passageBlock_mul_cut, passageBlock_cut_mul, ((hc b).2.2.1 a a').2, ((hc b).2.2.1 a a').1]
    rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
      conjTranspose_one, ← core]
    simp only [Matrix.mul_assoc]
    rfl
  have hseed : ∀ b, Transparent (u b) (Jᴴ *ᵥ W.seed) := fun b =>
    compressPass_transparent hJ (hc b) W.seed_mem (W.seed_transparent b)
  have ht0 : Jᴴ *ᵥ W.seed ≠ 0 := by
    intro h0
    apply W.seed_ne
    rw [← W.seed_mem, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  exact keeps_of_transparent_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L)
    (stringPass_rowSum_of d u hh (fun b a => compressPass_rowSum hJ (hc b) a) L) ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    hPh hPi hPr hP1

/-- **A realisable orthogonal projection on a string that fixes `𝟙` commutes with the passages of the letters
through every wire that the fine classes pass** (15.keeps; so, below the part of grade zero, it is a projection of
(O2)). -/
theorem keepsEveryWire_of_fixed (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (L : List FineLetter) {Pm : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pmᴴ = Pm) (hPi : Pm * Pm = Pm)
    (hPr : StringRealisable M d L L Pm) (hP1 : Pm *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    KeepsEveryWire M d L Pm := by
  intro Y _ _ W
  by_cases hL : L = []
  · subst hL
    have hP : Pm = 1 := by
      ext i j
      rw [Subsingleton.elim j i, Matrix.one_apply_eq]
      have h1 := congrFun hP1 i
      simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_unique] at h1
      rwa [Subsingleton.elim default i] at h1
    rw [hP, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  · have h := keeps_cut_of_fixed_test xfer conj keep W L hPh hPi hPr hP1
    rwa [stringPass_mul_returning d (W.pass M d) W.onRange hL] at h

end SymPlGH.Paper.Section15Steps
