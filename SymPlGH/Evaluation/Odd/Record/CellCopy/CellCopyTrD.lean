module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitNorm
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The bend trace of a copy cut at the cell (Section 15)

Lemma 15.17 (with
standard bends the contractions are ordinary positive traces).

* `cellCopy_trD`: **the bend trace of the copy cut of a bimodule state `c` on the host of the cell is `b s`** whenever
  `unit^* c = b s` (`CopyCutData.c_norm`), at the bent datum with the wire: the trace law of the realized uncut host
  (`wholeHostCode_hostTraceLaw`) with the snake identities and standard bends of the bent datum
  (`fusedBend_snake`, `fusedBend_standardBends`, `adjoinWire_snake`, `adjoinWire_standardBends`), through
  `RecordDatum.trD_of_traceLaw`. This is the field `CopyCutData.trD` of the cell.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.ExtY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.HostLY

without_info_trees
open scoped Notation.Mul₀Y_3

without_info_trees
open scoped Notation.Unit₀Y_3

without_info_trees
open scoped Notation.Rb_3

without_info_trees
open scoped Notation.lawsb_3

without_info_trees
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




set_option maxHeartbeats 2200000

/-- **The copy cut of a bimodule state on the host of the cell has bend trace `b s`** (Lemma 15.17,
`CopyCutData.trD`): at the bent datum with the wire, given `unit^* c = b s`. -/
theorem cellCopy_trD (hNm : CellNatural Y N R' X E (Mul₀Y)) (hNu : CellNatural Y N R' X E (Unit₀Y))
    {c : (Rb).OMap [] (cellHostWord Y N R' X E (HostY).obj)} (hc : (Rb).OBimod (lawsb) c) {b : ℕ}
    {s : (Rb).Reg → X.L.K}
    (hnorm : RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) (cellHostUnit Y N R' X E hK hO (wholeHostCode Y))) c =
      (b : X.L.K) • RecordDatum.ocut (Rb) s (RecordDatum.oid (lawsb) [])) :
    RecordDatum.bendTrace (lawsb) (cellHostWord Y N R' X E (HostY).obj)
        (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO (wholeHostCode Y)) c) =
      (b : X.L.K) • RecordDatum.ocut (Rb) s (RecordDatum.oid (lawsb) []) := by
  have hW := X.fusedWire_lawsSys E.srt E.rs E.readerL false
  have hs₀ := RecordDatum.adjoinWire_snake (X.fused_snakeSys E.srt E.rs E.readerL) hW
  have hb₀ := RecordDatum.adjoinWire_standardBends (X.fused_standardBendsSys E.srt E.rs E.readerL) hW
  have hs : (Rb).Snake := ⟨hs₀.snake_left, hs₀.snake_right⟩
  have hb : (Rb).StandardBends := fun a y x => hb₀ a y x
  have hm : (Rb).OBimod (lawsb) (cellHostMul Y N R' X E hK hO (wholeHostCode Y)) :=
    obimod_cellHostMul Y N R' X E hK hO (wholeHostCode Y) hNm
  have hu : (Rb).OBimod (lawsb) (cellHostUnit Y N R' X E hK hO (wholeHostCode Y)) :=
    obimod_cellHostUnit Y N R' X E hK hO (wholeHostCode Y) hNu
  exact RecordDatum.trD_of_traceLaw hs hb hm hu hc (wholeHostCode_hostTraceLaw Y N R' X E hK hO) hnorm

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
