module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base cable of the whole host is natural for the slot twists of the charts of its blocks (Lemma 15.17)

Lemmas 15.16, 15.17 and 15.18.

The lifts carry the slot conjugates of the realization of the chart `F_b` of a block (B2 at the chart,
`RNatCell.conjLift_cellChart`). With the bridge of the host cable of the whole host to the lifts and the old slot
moves, the base cable at the datum with the wire is natural for every slot twist of the realized chart
`cellChartRec b` (`RNatCell.natW_otwist_cellChartRec`).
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

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.AlphY Notation.FullCY Notation.RY Notation.HostY
  Notation.KW Notation.PW

variable (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.p₀_NatW

variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y (PW) b)) (hper : 1 < period)
  {Uc : Matrix (Fin q) (Fin q) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j) (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KW)))

set_option maxHeartbeats 300000 in
include hN hper h₁ h₂ hUL hNe in
/-- **The base cable at the datum with the wire is natural for the slot twists of the realized chart of a block**
(Lemmas 15.17 and 15.18), when the chart is natural for the passages of the extra words. -/
theorem natW_otwist_cellChartRec (b : Bool) (hNC : CellNatural Y N R' X E (cellChart Y b)) (k : (Rn).Perms) :
    NatW (RecordDatum.otwist (RLaws) k (cellChartRec Y N R' X E hK hO b)) :=
  (exists_oldSlotMove Y N R' X E k).elim fun g₀ hg₀ =>
    (Y.exists_conj_treeSquare (PW) (wholeHostCab_bridge Y) (cellChart_actual Y b) g₀
      ((conjLift_cellChart Y b).2.1 g₀)).elim fun ψ hψ =>
      baseNat_otwist_realNatAt Y N R' X E hK hO (KW) (PW) (p₀)
        (fun b => cellWirePass₀_cellWireLetter Y N R' X E hK hO (KW) (PW) UL b)
        (obimod_cellHostE Y N R' X E hK hO (KW) hNe)
        (fun d => X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL d))
        k g₀ hg₀ (cellChart_actual Y b) (cellWordEquiv Y N R' X E _) (cellWordEquiv Y N R' X E _)
        (cellWord_wireListWord_rword Y N R' X E _) (cellWord_wireListWord_rword Y N R' X E _)
        (cellWordEquiv_wireListWord_rword Y N R' X E _) (cellWordEquiv_wireListWord_rword Y N R' X E _)
        (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC) ψ hψ.1 hψ.2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
