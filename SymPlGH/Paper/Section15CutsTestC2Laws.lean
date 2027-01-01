module

public import SymPlGH.Paper.Section15CutsTestCutStrandCarried
public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Paper.Section15CutsTwoLetterTestsCell
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Util.KernelRefl

/-!
# Section 15.12, clause (T0) at the cell: the copy laws of the test of a side

Lemmas 15.16 and 15.17, clause (T0) of Theorem 15.20.

The strand of the test of a side carried to the position pair of the cell is the passage of the range of `P_DD`
conjugated by its inclusion into the carried square of the probe, so it is a partial isometry with `p p^* = P_DD ⊗ 1`
and `p^* p = 1 ⊗ P_DD`, and it absorbs `P_DD` at its input. With the carried total-zero pair as the cut of the
carried word and the adjoints of the carried passages:

* `testCutStrand_copyAdjLaws`: **the laws of the test of a side as a cut strand at the position pair of the cell**
  (`StrandCopyAdjLaws`): the carried pair is idempotent, carries `P_DD`, and is absorbed by the passages; the passages
  are partial isometries on its range; the frame passage of the carried square reads as that of the square;
* `testCutStrand_copyPass_unit`: the carried passage through the empty word is the carried pair between the unitors;
* `testCutStrand_cellNaturalN`, `testCutStrand_cellNatural`: **the realization of the cut of the test is natural for
  the passages of the extra words**, for tests natural for them (`TestNaturals`) and for new codes with their bridges.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FRngY Notation.LiftF Notation.c0Y Notation.FmY Notation.ActF Notation.FAlphY
  Notation.jFY_FDagY_etc Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.LObjY

/-- **The adjoints of the carried strand of the test of a side**, through every word of all the shores. -/
def copyTestAdj (b : Bool) : CopyAdjPasses Y (Y.testCutStrand b) :=
  fun U => (Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint (Y.copyTestPass b U)

/-- **The transport of the adjoint of the carried strand of the test is the adjoint of its transport.** -/
theorem copyTransport_copyTestAdj (b : Bool) (U : CopyWords Y) :
    copyTransport Y (Y.copyTestAdj b U) = (copyTransport Y (Y.copyTestPass b U))ᴴ := by
  have e := (Detectors.Alpha.Realized.realize_adjoint (FAlphY) (Y.copyTestPass b U).hom).symm
  show copyTransportE Y ((FAlphY).realize (Y.copyTestAdj b U).hom) =
    (copyTransportE Y ((FAlphY).realize (Y.copyTestPass b U).hom))ᴴ
  exact (congrArg (copyTransportE Y) e).trans (copyTransportE_adjoint Y _)

/-- **The carried total-zero pair carries `P_DD`**: its transport, read through the coordinates of the base word of the
square of the probe, is the transport of `P_DD` (Lemma 15.17). -/
theorem testCutStrand_copyCutReads (b : Bool) : CopyCutReads Y (Y.testCutStrand b) (Y.copyTestCut b) := by
  kernel_exact (carriedAt_pair₀_iff Y (Y.twoLetterPartHom b) (Y.copyTestCut b)).mp (Y.carriedAt_testCut b)

/-- **The carried strand of the test absorbs the carried total-zero pair at its input.** -/
theorem testCutStrand_copyCutAbsorbs (b : Bool) : CopyCutAbsorbs Y (Y.testCutStrand b) (Y.copyTestCut b) :=
  fun U => Y.copyTestPass_cutIn b U

/-- **The frame passage through the base word of the carried square of the probe reads as that of the square.** -/
theorem testCutStrand_copyFrame (b : Bool) : CopyFrameReads Y (Y.testCutStrand b) := by
  kernel_exact compPass_copyBase Y (cellPair₀ Y) (Y.twoLetterWord b)

/-- **The laws of the test of a side as a cut strand at the position pair of the cell** (Lemmas 15.16 and 15.17):
the carried total-zero pair `P_DD` as the cut of the carried square of the probe, with the adjoints of the carried
strand of the test. -/
theorem testCutStrand_copyAdjLaws (b : Bool) :
    StrandCopyAdjLaws Y (Y.testCutStrand b) (Y.copyTestCut b) (Y.copyTestAdj b) := by
  refine ⟨?_, Y.testCutStrand_copyCutReads b, Y.testCutStrand_copyCutAbsorbs b, ?_, ?_, ?_,
    Y.testCutStrand_copyFrame b⟩
  · exact InducedCategory.hom_ext (Y.copyTestLift b).proj_idem
  · intro U
    kernel_exact Y.copyTransport_copyTestAdj b U
  · intro U
    kernel_exact Y.copyTestPass_adjoint_comp b U
  · intro U
    kernel_exact Y.copyTestPass_comp_adjoint b U

/-- **The carried strand of the test through the empty word is the carried total-zero pair between the unitors.** -/
theorem testCutStrand_copyPass_unit (b : Bool) :
    (Y.testCutStrand b).copyPass (𝟙_ (Detectors.Alpha.AWords (FObjY))) =
      (ρ_ (Y.testCutStrand b).copyObj).hom ≫ Y.copyTestCut b ≫ (λ_ (Y.testCutStrand b).copyObj).inv :=
  Y.copyTestPass_unit b

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))

/-- **The realization of the cut of the test of a side is natural for the passages of the extra words**
(Lemma 15.17), for tests natural for those passages. -/
theorem testCutStrand_cellNaturalN (hbr : Y.TestNaturals Dt L R' X E) (b : Bool) :
    CellNatural Y (openedNewCodes Dt L) R' X E (Y.testCutStrand b).cut :=
  hbr.part b

/-- **The realization of the cut of the test of a side is natural for the passages of the extra words**
(Lemma 15.17), by the projection rule, for new codes with their bridges. -/
theorem testCutStrand_cellNatural (hbr : ∀ t, RealizedBridge Y (Xr t)) (b : Bool) :
    CellNatural Y (openedNewCodes Dt L) R' X E (Y.testCutStrand b).cut :=
  Y.testCutStrand_cellNaturalN Dt L R' X E (TestNaturals.ofBridges Y Dt L R' X E Xr hbr) b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
