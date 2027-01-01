module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentAssembly
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWStarL
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The total moment of the passed centre from the end cut transported to the wire twin (Section 15)

Lemma 15.17 (the controlled cup and the end cut).

The end cut of the host letter through the passage of the vacuum, transported to the wire twin through the
realization of the probes, `M = I† ≫ cellEndCutPass ≫ I`, is actual (`endOnWireMap_actual`). So the reading of the
closure of the scaled turned centre at the pins gives `Σ_z |tr A_z|² = tr (U₀ᴴ D_W U₀)` with `D_W` the reading of `M`
at the copied point pair (`endMoment_corner_endOnWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (U₀ : Matrix Y.strandIdx Lab ℂ)

open scoped Notation.EActY Notation.LObjY Notation.EDagY Notation.AWY Notation.endW

/-- **The end cut transported to the wire twin is actual.** -/
theorem endOnWireMap_actual : ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).adjoint_mem (probeRealW_actual Y))
    ((EActY).comp_mem (cellEndCutPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)
      (probeRealW_actual Y))

/-- **The total moment of the passed centre from the end cut on the wire twin**: the pin slide,
`U₀ᴴ U₀ = 1`, `E U₀ = U₀` and the reading at the pins of `turn_cellEndCutPass` give
`Σ_z |tr A_z|² = tr (U₀ᴴ D_W U₀)`, `D_W` the reading of `I† ≫ cellEndCutPass ≫ I` at the copied point pair. -/
theorem endMoment_corner_endOnWire (hU : U₀ᴴ * U₀ = 1) (hE : Y.strandGram * U₀ = U₀)
    (hcard : (Fintype.card Lab : ℂ) = (pair.rightSupport.card : ℂ) * pair.leftSupport.card)
    {Z : Type} [Fintype Z] (A : Z → Matrix (Fin q) (Fin q) ℂ)
    (Le : oneSlotPt S → Matrix Z Z ℂ) (hLe : ∀ s, (Le s)ᴴ = Le s)
    (hm : ∀ s z, Y.wvPin s * A z = ∑ w, Le s w z • A w)
    (hL : ∀ a, EndMoment.channel A (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) ≫ Y.jHostChartW) a) :
    ∑ z, star (A z).trace * (A z).trace =
      (U₀ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) * U₀).trace :=
  Y.endMoment_corner_of_closure U₀ hU hE hcard A Le hLe hm _ (Y.endOnWireMap_actual) hL

end RNatCell

end SymPlGH.Evaluation.Odd.Record
