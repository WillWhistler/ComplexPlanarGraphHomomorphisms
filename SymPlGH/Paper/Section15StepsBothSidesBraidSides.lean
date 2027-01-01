module

public import SymPlGH.Paper.Section15StepsStringPassagesProofBraid

/-!
# Section 15.11, Lemma 15.43 (Q1): the passages of the fine classes of any two sides through a string satisfy the
# Yang–Baxter relation with the passage of Lemma 15.26

The five-wire argument of `finePasses_braid` for the fine classes of any two sides `i`, `j` (possibly equal): realisable
passages on the range of a realisable projection with a common nonzero transparent vector satisfy the half-braid
relation with the passage `finePass d i j`.

* `fineWordSide`: the fine wire of a side on one terminal of its shore;
* `finePasses_braid_sides`: the half-braid of `finePass d i j`, `c_i`, `c_j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Decision.Spaces.Pair (isoMat isoMat_spec)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The fine wire of the side `b`**, on one terminal of its shore. -/
def fineWordSide (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) (b : Bool) :
    WordChart (FramedCyclicPresentation.localPalette D period) (fineWire d b) :=
  WordChart.mk 1 (fun _ => d.F.shore b) 0 (d.F.chart b) (d.F.isometry b)

theorem fineWordSide_false (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    fineWordSide M d false = (shoreFineWires M d).wordL := rfl

theorem fineWordSide_true (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left) :
    fineWordSide M d true = (shoreFineWires M d).wordR := rfl

include xfer conj keep in
/-- **The Yang–Baxter relation of the fine passages of any two sides through a string** (Lemma 13.5, (Q1)):
passages `c_b` of the fine classes of both sides through a wire `Y`, realisable, on the range of a realisable
orthogonal projection `Q`, with a common nonzero transparent vector `v = Q v`, satisfy the half-braid relation with
the passage of Lemma 15.26 of the fine classes of the side `i` through those of the side `j`. -/
theorem finePasses_braid_sides (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left)
    (i j : Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (H : WordChart (FramedCyclicPresentation.localPalette D period) Y)
    {Q : Matrix Y Y ℂ} (hQ : H.Realisable H Q) (Qh : Qᴴ = Q) (Qi : Q * Q = Q)
    (c : ∀ b : Bool, Matrix (Y × fineWire d b) (fineWire d b × Y) ℂ) (hc : ∀ b, PassageOnRange Q (c b))
    (real : ∀ b, (H.tensor (fineWordSide M d b)).Realisable ((fineWordSide M d b).tensor H) (c b)ᴴ)
    (v : Y → ℂ) (hv : Q *ᵥ v = v) (hv0 : v ≠ 0) (t : ∀ b, Transparent (c b) v) :
    ProbeHalfBraid (finePass d i j) (c i) (c j) := by
  have := M.nonemptyT
  obtain ⟨hJ1, hJ2⟩ := isoMat_spec Qh Qi
  set J := isoMat Q with hJdef
  have proj : J * Jᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank H.side H.side
      H.current H.current H.chart H.chart := by
    rw [hJ2]; exact hQ
  have hH : (H.chart * J)ᴴ * (H.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ H.chart, H.iso, Matrix.one_mul, hJ1]
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  have h_lq : PassageOnRange (J * Jᴴ) (c i) := by rw [hJ2]; exact hc i
  have h_rq : PassageOnRange (J * Jᴴ) (c j) := by rw [hJ2]; exact hc j
  have magU := restrict_magic_of_onRange hJ1 h_lq
  have magV := restrict_magic_of_onRange hJ1 h_rq
  have hseedQ : J *ᵥ (Jᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hJ2, hv]
  have live : Jᴴ *ᵥ v ≠ 0 := by
    intro h; apply hv0; rw [← hseedQ, h, Matrix.mulVec_zero]
  have pointU : ∀ k, passageBlock (restrictBetweenCurrentCharts J J (c i)) k k *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v := by
    intro k
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, t i k k]
    simp
  have pointV : ∀ k, passageBlock (restrictBetweenCurrentCharts J J (c j)) k k *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v := by
    intro k
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, t j k k]
    simp
  have mem : ∀ b, c b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (fineWordSide M d b).side H.side) (Fin.append H.side (fineWordSide M d b).side)
      (Fin.append (fineWordSide M d b).current H.current)
      (Fin.append H.current (fineWordSide M d b).current)
      (orderedProductChart (fineWordSide M d b).chart H.chart)
      (orderedProductChart H.chart (fineWordSide M d b).chart) := by
    intro b
    have h := WordChart.Realisable.adjoint C conj keep (real b)
    unfold WordChart.Realisable at h
    rw [Corner.wordChart_tensor_chart, Corner.wordChart_tensor_chart] at h
    rw [← Matrix.conjTranspose_conjTranspose (c b)]
    exact h
  have nativeC := (d.F.exchange i j).mem_currentCodeMapBank
  rw [SymPlGH.finAppend_zero_zero] at nativeC
  have nativeC' := fineToLocal_zero xfer nativeC
  rw [← append_zero_currents (R := FramedCyclicPresentation.localPalette D period) 1 1] at nativeC'
  have copyA := fineToLocal_zero xfer (by
    have h := d.F.copy i
    rw [SymPlGH.finAppend_zero_zero] at h
    exact h)
  have copyB := fineToLocal_zero xfer (by
    have h := d.F.copy j
    rw [SymPlGH.finAppend_zero_zero] at h
    exact h)
  rw [← append_zero_currents (R := FramedCyclicPresentation.localPalette D period) 1 1] at copyA copyB
  have braid := (FramedCyclicPresentation.localPalette D period).probeHalfBraid_of_currentHost
    (d.F.isometry i) (d.F.isometry j) hH (d.F.exchange i j).exchange
    (restrictBetweenCurrentCharts J J (c i)) (restrictBetweenCurrentCharts J J (c j))
    (d.F.exchange i j).iso (d.F.exchange i j).coiso magU.unitary.2 magV.unitary.2
    (d.F.exchange i j).copyLeft (d.F.exchange i j).copyRight
    ((matrixPassNatural_copyProduct_iff _).mpr magU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr magV.rowProduct)
    (d.F.exchange i j).units (Jᴴ *ᵥ v) live pointU pointV nativeC'
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d.F.isometry i) H.iso J (c i) (fineToLocal_zero xfer (d.F.wire i)) proj (mem i))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d.F.isometry j) H.iso J (c j) (fineToLocal_zero xfer (d.F.wire j)) proj (mem j))
    copyA copyB (fineToLocal_zero xfer (d.F.wire i)) (fineToLocal_zero xfer (d.F.wire j))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire proj)
    Mi.placement Mi.edge Mi.left Mi.right conj keep (C.finite_markedRays_of_rawType finite _)
  exact ProbeHalfBraid.unrestrict hJ1
    (fun a b => ((h_lq.2.2.1 a b).1).trans ((h_lq.2.2.1 a b).2).symm) (fun a b => h_rq.2.2.1 a b) braid

end SymPlGH.Paper.Section15Steps
