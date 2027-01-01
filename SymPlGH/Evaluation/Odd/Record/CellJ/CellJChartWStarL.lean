module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegAdjL
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Chains.PtReadChartStarMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The planar adjoint law of the left leg of the chart of the host letters (Lemma 15.17)

Lemma 15.17 (the cup is symmetric), Lemma 15.17.

The chart `χ` of the host letters on the wire twin `X` of the probes is cut by the position on the left
(`jHostChartW_lact`), so it reads as zero off the copied point pair `t₀` (`jHostChartW_offPin`). Its mirror `*`-law
`Ω (χ† ▷ W Wᵛ) = ĉ_X (X ◁ χ)` (`jHostChartW_cup_mirror`), read at `t₀`, has the chart on the second leg of the cup
read after the passage `Q = passCut X t₀ t₀` of `t₀` through `X`:

* `jHostChartW_star_mirror`: **`conj χ((x, x') | b) = Σ_b' (Q ĉ)(b, b') χ((x', x) | b')`**, `ĉ` the cup `ĉ_X` read at
  `t₀` (`cellJCupWRead`);
* `cellMidL_jHostChartW_adjoint`: **`L_bᴴ = Σ_b' (Q ĉ)(b, b') L_b'`** for the left leg `L` of `χ` at `t₀`, the planar
  orientation of the adjoint law (the adjoint index on the first leg of the cup).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2
  Notation.YB Notation.CBaseY Notation.posY Notation.EDagY Notation.URealY_2 Notation.LiftsY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.sY Notation.dB Notation.AWY Notation.CrossEY
  Notation.MuCY Notation.UReal Notation.inclTF SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters
  Notation.XW Notation.U₀Y Notation.AlphY

/-- **The cup of the host letters on the wire twin read at the copied point pair**: `ĉ(b, b')`. -/
abbrev cellJCupWRead (b b' : Fine.wordTy (YB) ((CBaseY) (XW))) : ℂ :=
  pairReadAll Y Y.cellJCupW (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b b') (cellPairPt S, ())

/-- The realization of the two probes in their wire twin is actual. -/
theorem probeRealW_actual : Y.probeRealW.hom ∈ (EActY).actual :=
  Detectors.Alpha.actual_tensorHom (EActY) ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual

set_option maxHeartbeats 1600000 in
/-- **The cup of the host letters is actual.** -/
theorem cellJCupL_actual : Y.cellJCupL.hom ∈ (EActY).actual := by
  have hu := cellJHostUnit_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hm := cellJHostMul_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  exact (EActY).comp_mem hu ((EActY).adjoint_mem hm)

/-- **The cup of the host letters on the wire twin is actual.** -/
theorem cellJCupW_actual : Y.cellJCupW.hom ∈ (EActY).actual :=
  (EActY).comp_mem (Y.cellJCupL_actual) (actual_tensorHom_cell Y (Y.probeRealW_actual) (Y.probeRealW_actual))

/-- **The chart of the host letters on the wire twin reads as zero off the copied point pair.** -/
theorem jHostChartW_offPin (s : oneSlotPt S) (hs : s ≠ cellPairPt S)
    (y : Fine.wordTy (YB) ((CBaseY) (cellW Y ⊗ cellWv Y))) (h : Fine.wordTy (YB) ((CBaseY) (XW))) :
    pairReadAll Y Y.jHostChartW (s, y) (s, h) = 0 :=
  cellPtRead_cut Y (jHostChartW_actual Y) (realize_jHostChartW_lact Y) s hs y h

set_option maxHeartbeats 1600000 in
/-- **The mirror `*`-law of the chart of the host letters on the wire twin read at the copied point pair**
(Lemma 15.17): `conj χ((x, x') | b) = Σ_b' (Q ĉ)(b, b') χ((x', x) | b')`, `Q = passCut X t₀ t₀`. -/
theorem jHostChartW_star_mirror (x x' : Fin q × Unit) (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    star (pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x x')
      (cellPairPt S, b)) =
      ∑ b', (∑ b₁, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b b₁ * Y.cellJCupWRead b₁ b') *
        pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' x) (cellPairPt S, b') := by
  have hχ := jHostChartW_actual Y
  have hadj : ∀ u w, pairReadAll Y ((AWY).adjoint Y.jHostChartW) u w =
      star (pairReadAll Y Y.jHostChartW w u) := fun u w => by
    rw [pairReadAll_adjoint Y hχ, Matrix.conjTranspose_apply]
  have h := (cellPtRead Y).rd_chart_star_of_cup_mirror (A := cellW Y ⊗ cellWv Y) (H := XW)
    (χ := Y.jHostChartW) (χ' := (AWY).adjoint Y.jHostChartW) (Ω := cellNestAW Y) (Ω₀ := Y.cellJCupW)
    (jRealWord_pair_wire Y) ((cellPtRead Y).wire_tensor
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl)) hχ
    ((EActY).adjoint_mem hχ) hadj (cellNestAW_actual Y) (Y.cellJCupW_actual) (Y.jHostChartW_cup_mirror)
    (cellPairPt S) () 1 ((cellPtRead Y).swapPt Y.wwvE) ((cellPtRead Y).swapPt_eq_iff Y.wwvE)
    (fun Y₁ Y₂ => Y.cellNestAW_read (cellPairPt S) Y₁ Y₂) (fun s hs y h => Y.jHostChartW_offPin s hs y h) b
    ((cellPtRead Y).pt (cellW Y) (cellWv Y) x' x)
  simp only [PtRead.swapPt, PtRead.tens_pt, wwvE, Equiv.refl_apply, Equiv.refl_symm, one_mul] at h
  refine h.trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h' _ => by rw [Finset.sum_mul]; rfl

set_option maxHeartbeats 1600000 in
/-- **The planar adjoint law of the left leg of the chart of the host letters** (Lemma 15.17):
`L_bᴴ = Σ_b' (Q ĉ)(b, b') L_b'`, `Q = passCut X t₀ t₀`, `ĉ` the cup of the host letters read at `t₀`. -/
theorem cellMidL_jHostChartW_adjoint (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    (cellMidL Y (cellLegL Y Y.jHostChartW) b)ᴴ =
      ∑ b', (∑ b₁, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b b₁ * Y.cellJCupWRead b₁ b') •
        cellMidL Y (cellLegL Y Y.jHostChartW) b' :=
  cellMidL_legL_adjoint Y (jHostChartW_actual Y)
    (fun b b' => ∑ b₁, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b b₁ * Y.cellJCupWRead b₁ b')
    (fun x x' b => Y.jHostChartW_star_mirror x x' b) b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
