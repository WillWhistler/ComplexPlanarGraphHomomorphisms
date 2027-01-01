module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnClosureRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnEndCutPass
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedHeadLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWStarL
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The channel of the passed centre on the legs of the wire twin is the end cut on the wire (Section 15)

Section 15 (the closure of the passed centre), Lemma 15.17 (frame coordinates for the trace).

The slices `A_z` of the scaled turned centre on the first head letter, `A_z = Σ_w emb(w, z) A_w` with `A_w` the turned
action of the coordinates at `centreKappa` and the centre projection of the word code, carry every leg `X_a` of the
chart on the wire twin to the leg of `M ≫ χ` at `a`, `M = I† ≫ cellEndCutPass ≫ I` the end cut transported through
the realization `I` of the probes (`centreHead_channel_endOnWire`). This is the pin reading of
`turn_cellEndCutPass` through `channel_legR_of_turnClosure`, with the range law of the code of the centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors
open ResolvedChargedData
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.endW

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH Notation.KZ

/-- **The channel of the slices of the scaled turned centre on the legs of the wire twin**
(Section 15): `Σ_z A_z X_a A_zᴴ` is the leg of `(I† ≫ cellEndCutPass ≫ I) ≫ χ` at `a`, `χ` the chart on the wire
twin. -/
theorem centreHead_channel_endOnWire (L : CrossLaws (DtS)) (a : Y.strandIdx) :
    EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)
        (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) ≫ Y.jHostChartW) a := by
  have hM : ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem (probeRealW_actual Y))
      ((EActY).comp_mem (cellEndCutPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem
        Y.gradeVe_pos) (probeRealW_actual Y))
  exact Y.channel_legR_of_turnClosure (zWordCode Y).he (centreKappa Y) (DtS RNatSort.centre).emb
    (centreHeadAct_sortsD_range0 Y hper Hg Hz comp kc Dd) _ hM (Y.turn_cellEndCutPass) a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
