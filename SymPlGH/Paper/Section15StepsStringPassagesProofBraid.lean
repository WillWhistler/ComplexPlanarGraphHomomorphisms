module

public import SymPlGH.Paper.Section15StepsStringPassagesProofCoarseHom

/-!
# Section 15.11, Lemma 15.39 (7h): the passages of the fine classes of rows and of columns through a string satisfy
# the Yang–Baxter relation with the passage of Step 1

Two realisable passages `c_L`, `c_R` of the fine wires of rows and of columns through a wire `Y`, passages on the range
of one realisable orthogonal projection `Q` with a common nonzero transparent vector in that range, satisfy the
Yang–Baxter relation with the passage `Fw.cross` of the fine classes of rows through those of columns (Lemma 13.5, the
five-wire lemma at the range of `Q`). This gives the field `braid` of a wire that the fine classes pass.

* `finePasses_braid`: the half-braid of `Fw.cross`, `c_L`, `c_R`.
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

include xfer conj keep in
/-- **Lemma 15.39 (7h), the Yang–Baxter relation of the two fine passages through a string** (Lemma 13.5): passages
`c_L`, `c_R` of the fine classes of rows and of columns through a wire `Y`, realisable, on the range of a realisable
orthogonal projection `Q`, with a common nonzero transparent vector `v = Q v`, satisfy the half-braid relation with
the passage of the fine classes of rows through those of columns. -/
theorem finePasses_braid (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X charts.right charts.left)
    {Y : Type} [Fintype Y] [DecidableEq Y] (H : WordChart (FramedCyclicPresentation.localPalette D period) Y)
    {Q : Matrix Y Y ℂ} (hQ : H.Realisable H Q) (Qh : Qᴴ = Q) (Qi : Q * Q = Q)
    {cL : Matrix (Y × (shoreFineWires M d).SL) ((shoreFineWires M d).SL × Y) ℂ}
    {cR : Matrix (Y × (shoreFineWires M d).SR) ((shoreFineWires M d).SR × Y) ℂ}
    (hL : PassageOnRange Q cL) (hR : PassageOnRange Q cR)
    (realL : (H.tensor (shoreFineWires M d).wordL).Realisable ((shoreFineWires M d).wordL.tensor H) cLᴴ)
    (realR : (H.tensor (shoreFineWires M d).wordR).Realisable ((shoreFineWires M d).wordR.tensor H) cRᴴ)
    (v : Y → ℂ) (hv : Q *ᵥ v = v) (hv0 : v ≠ 0) (tL : Transparent cL v) (tR : Transparent cR v) :
    ProbeHalfBraid (shoreFineWires M d).cross cL cR := by
  have := M.nonemptyT
  obtain ⟨hJ1, hJ2⟩ := isoMat_spec Qh Qi
  set J := isoMat Q with hJdef
  have proj : J * Jᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank H.side H.side
      H.current H.current H.chart H.chart := by
    rw [hJ2]; exact hQ
  have hH : (H.chart * J)ᴴ * (H.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ H.chart, H.iso, Matrix.one_mul, hJ1]
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  have h_lq : PassageOnRange (J * Jᴴ) cL := by rw [hJ2]; exact hL
  have h_rq : PassageOnRange (J * Jᴴ) cR := by rw [hJ2]; exact hR
  have magU := restrict_magic_of_onRange hJ1 h_lq
  have magV := restrict_magic_of_onRange hJ1 h_rq
  have hseedQ : J *ᵥ (Jᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hJ2, hv]
  have live : Jᴴ *ᵥ v ≠ 0 := by
    intro h; apply hv0; rw [← hseedQ, h, Matrix.mulVec_zero]
  have pointU : ∀ i, passageBlock (restrictBetweenCurrentCharts J J cL) i i *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v := by
    intro i
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, tL i i]
    simp
  have pointV : ∀ j, passageBlock (restrictBetweenCurrentCharts J J cR) j j *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v := by
    intro j
    rw [passageBlock_restrict, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hseedQ, tR j j]
    simp
  have memL : cL ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shoreFineWires M d).wordL.side H.side) (Fin.append H.side (shoreFineWires M d).wordL.side)
      (Fin.append (shoreFineWires M d).wordL.current H.current)
      (Fin.append H.current (shoreFineWires M d).wordL.current)
      (orderedProductChart (shoreFineWires M d).wordL.chart H.chart)
      (orderedProductChart H.chart (shoreFineWires M d).wordL.chart) := by
    have h := WordChart.Realisable.adjoint C conj keep realL
    unfold WordChart.Realisable at h
    rw [Corner.wordChart_tensor_chart, Corner.wordChart_tensor_chart] at h
    rw [← Matrix.conjTranspose_conjTranspose cL]
    exact h
  have mem_r : cR ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shoreFineWires M d).wordR.side H.side) (Fin.append H.side (shoreFineWires M d).wordR.side)
      (Fin.append (shoreFineWires M d).wordR.current H.current)
      (Fin.append H.current (shoreFineWires M d).wordR.current)
      (orderedProductChart (shoreFineWires M d).wordR.chart H.chart)
      (orderedProductChart H.chart (shoreFineWires M d).wordR.chart) := by
    have h := WordChart.Realisable.adjoint C conj keep realR
    unfold WordChart.Realisable at h
    rw [Corner.wordChart_tensor_chart, Corner.wordChart_tensor_chart] at h
    rw [← Matrix.conjTranspose_conjTranspose cR]
    exact h
  have nativeC := (d.F.exchange false true).mem_currentCodeMapBank
  rw [SymPlGH.finAppend_zero_zero] at nativeC
  have nativeC' := fineToLocal_zero xfer nativeC
  rw [← append_zero_currents (R := FramedCyclicPresentation.localPalette D period) 1 1] at nativeC'
  have copyA := fineToLocal_zero xfer (by
    have h := d.F.copy false
    rw [SymPlGH.finAppend_zero_zero] at h
    exact h)
  have copyB := fineToLocal_zero xfer (by
    have h := d.F.copy true
    rw [SymPlGH.finAppend_zero_zero] at h
    exact h)
  rw [← append_zero_currents (R := FramedCyclicPresentation.localPalette D period) 1 1] at copyA copyB
  have braid := (FramedCyclicPresentation.localPalette D period).probeHalfBraid_of_currentHost
    (d.F.isometry false) (d.F.isometry true) hH (d.F.exchange false true).exchange
    (restrictBetweenCurrentCharts J J cL) (restrictBetweenCurrentCharts J J cR)
    (d.F.exchange false true).iso (d.F.exchange false true).coiso magU.unitary.2 magV.unitary.2
    (d.F.exchange false true).copyLeft (d.F.exchange false true).copyRight
    ((matrixPassNatural_copyProduct_iff _).mpr magU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr magV.rowProduct)
    (d.F.exchange false true).units (Jᴴ *ᵥ v) live pointU pointV nativeC'
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d.F.isometry false) H.iso J cL (fineToLocal_zero xfer (d.F.wire false)) proj memL)
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_restrictCarrier
      (d.F.isometry true) H.iso J cR (fineToLocal_zero xfer (d.F.wire true)) proj mem_r)
    copyA copyB (fineToLocal_zero xfer (d.F.wire false)) (fineToLocal_zero xfer (d.F.wire true))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire proj)
    Mi.placement Mi.edge Mi.left Mi.right conj keep (C.finite_markedRays_of_rawType finite _)
  exact ProbeHalfBraid.unrestrict hJ1
    (fun a b => ((h_lq.2.2.1 a b).1).trans ((h_lq.2.2.1 a b).2).symm) (fun a b => h_rq.2.2.1 a b) braid

end SymPlGH.Paper.Section15Steps
