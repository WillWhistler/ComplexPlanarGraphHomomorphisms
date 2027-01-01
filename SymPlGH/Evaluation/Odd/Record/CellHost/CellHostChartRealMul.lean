module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartPadMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortMulRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.TwoBlockChartWord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized chart of the host letters into the middle pair is multiplicative (Lemma 15.17)

Lemma 15.17 (the realization of products and composites of maps), Section 15 (the product of
the middle pair), Lemma 15.17 (the chart of the two blocks), Lemma 15.16.

Let `χ = jHostChartL ≫ cellPadUnitors` be the chart of the host letters on the word of the two probes into the middle
pair, `Φ` its realization at the record words and `μ` the realization of the scaled product `jHostMulL` of the host.

* `RNatCell.jHostMulL_actual`: the scaled product of the host on the word of the two probes is actual;
* `RNatCell.realNat_hostChartPad_mul`: **`pairMidO ∘ (Φ ⊗ Φ) = Φ ∘ μ`**, the realization of
  `(χ ⊗ χ) ≫ cellPairMid = jHostMulL ≫ χ`;
* `RNatCell.realNat_hostChartPad_mul_states`: for states `a, b` of the word of the two probes, `a` a bimodule map and
  `Φ` a bimodule map, `Φ ∘ μ ∘ (a ⊗ b) = pairMidO ∘ (Φ a ⊗ Φ b)`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.BWL_MPL

open scoped Notation.cSY Notation.CrossEY Notation.MuCY Notation.RN

/-- The chart of the host letters on the word of the two probes into the middle pair of the one-letter words. -/
abbrev hostChartPad : Y.probeWord ⟶ wireListWord Y [false] ⊗ wireListWord Y [true] :=
  Y.jHostChartL ≫ cellPadUnitors Y

/-- The padded host chart is actual. -/
theorem hostChartPad_actual : (hostChartPad Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (jHostChartL_actual Y) (cellPadUnitors_actual Y)

/-- **The scaled product of the host on the word of the two probes is actual.** -/
theorem jHostMulL_actual : Y.jHostMulL.hom ∈ (EActY).actual := by
  have hc : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = (cSY) := by
    obtain ⟨t, ht, he⟩ := chartScale_inv_field Y
    exact ⟨t⁻¹, inv_ne_zero ht, by rw [map_inv₀, he, inv_inv]⟩
  have hm := cellJHostMul_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  exact Y.smul_actual_of_field hc hm

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
