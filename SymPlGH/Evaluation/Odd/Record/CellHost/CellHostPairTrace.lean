module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTrace
public import SymPlGH.Evaluation.Odd.Codes.BundleCodeTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The trace law of a code at the cell read at the last two slots (Section 15)

Lemma 15.17
(the contractions are ordinary positive traces), Lemma 15.17 (the reading at the cell).

The passage of the reads of a code on a word over the alphabet of the cell is magic (`cellPointT_magic`). So for a
code whose scaled unit has squared norm the rank of the reading of its projection, the scaled readings at the cell
of its unscaled product and unit satisfy the trace law at the last two slots along the coordinates of the record word
of the host (`cellHost_pairTraceLaw`, from `Codes.BundleCodeReads.traceLaw_of_unitNorm`); this is the hypothesis of
`cellHost_traceLaw`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.CRY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

set_option maxHeartbeats 1000000 in
/-- **The trace law of a code at the last two slots** (Section 15): for a code on a word over the alphabet
of the cell whose scaled unit has squared norm the rank of the reading of its projection, the scaled readings
at the cell of the unscaled product and unit satisfy the trace law along the coordinates of the record word of the
host. -/
theorem cellHost_pairTraceLaw (hn : ((K.b • K.reads.η₀)ᴴ * (K.b • K.reads.η₀)) () () = K.reads.E.trace) :
    Fine.TraceLawAt (K.a • (CRY) mu) (K.b • (CRY) u)
      (cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY))) ())
      (fun y => cellWordEquiv Y N R' X E U y)
      (fun x' y => cellHostPairEquiv Y N R' X E U ((appendEquiv (Rn).letterDim (cellHostWord Y N R' X E U)
        (cellHostWord Y N R' X E U)).symm ((cellWordEquiv Y N R' X E U).symm x', y))) := by
  intro x i j
  have hT : CheckerboardBlockProjections K.reads.T :=
    cellPointT_magic Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw _
  have h := Codes.BundleCodeReads.traceLaw_of_unitNorm hT K.hab K.hs hn i j x
  rw [← (cellWordEquiv Y N R' X E U).sum_comp] at h
  have hM : ∀ y, K.reads.M (i, cellWordEquiv Y N R' X E U y) (j, (x, cellWordEquiv Y N R' X E U y)) =
      (CRY) mu (i, cellWordEquiv Y N R' X E U y) (j, cellHostPairEquiv Y N R' X E U ((appendEquiv (Rn).letterDim
        (cellHostWord Y N R' X E U) (cellHostWord Y N R' X E U)).symm ((cellWordEquiv Y N R' X E U).symm x, y))) := by
    intro y
    rw [CellWordCode.reads_M, mul_one_kron_apply]
    simp only [OrderedCoordinateMatrix.ofEquiv_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    congr 2
    simp only [cellHostPairEquiv, Equiv.trans_apply, RecordDatum.appendIdx, Equiv.prodCongr_apply,
      Equiv.apply_symm_apply, Prod.map]
    rfl
  have hw : cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY))) () = () := rfl
  simp only [Matrix.smul_apply, smul_eq_mul, hw]
  refine Eq.trans ?_ (h.trans rfl)
  exact Finset.sum_congr rfl fun y _ => by rw [hM]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
