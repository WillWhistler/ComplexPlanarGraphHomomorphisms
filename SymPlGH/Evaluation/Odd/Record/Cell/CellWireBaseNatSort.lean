module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCrossLawsWire
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostConjSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base naturality of the host cable of a sort code for the slot twists (Section 15)

Lemmas 15.16 and 15.17.

For a sort code of the cell whose host cable is bridged to the lifts, every slot twist of the record moves the old
slots by a slot permutation of the opening (`exists_oldSlotMove`), and the slot conjugates of the realizations of the
projection, the product and the cut passages through the letters of the wire form squares with the host cables
(`exists_conj_hostSquare_idem`, `exists_conj_hostSquare`): for the projection by the projection rule, for the product
and the passages when the lifts carry the slot conjugates of their realizations. Hence the base cable at the datum
with the wire is natural for the slot twists of the projection, the product and the passages through the wire letters
(`cellWire_hbE_sort`, `cellWire_hbM_sort`, `cellWire_hbW_sort`), the naturality hypotheses of
`cellWireCell_crossLaws_of_wire`.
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

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.AlphY Notation.FullCY Notation.RY

variable (c : Y.CellSortCode) (UL : Matrix (Fin q) (Fin q) X.L.K)

set_option hygiene false in
local notation "hW" => cellHostWord Y N R' X E c.U

set_option hygiene false in
local notation "NatW " f:max => RecordDatum.CabNat (laws := RLaws) (h := (⟨hW⟩ : RecordDatum.WordCat (RLaws)))
    (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO c.K))
    (fun d => RecordDatum.wordRd (RLaws) (cellWirePass₀ Y N R' X E hK hO c.K c.Pw UL d)) (RecordDatum.wordRd (RLaws) f)

variable (hbr : Y.HostCabBridge c) (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y c.Pw b)) (hper : 1 < period)
  {Uc : Matrix (Fin q) (Fin q) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j) (hNe : CellNatural Y N R' X E c.e)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
