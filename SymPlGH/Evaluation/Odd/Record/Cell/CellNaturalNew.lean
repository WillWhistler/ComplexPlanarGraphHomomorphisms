module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalGen
public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the actions of the new places (Lemma 15.16)

Lemmas 13.19, 15.16 and 15.17.

The right action of an element of the new places on the range of the chain is the sum, over the columns of the new
word, of the element of the new places at the column after the chain, after the action of the new places on the old
opening (`FrameChain.openedRight_newElt_chain`, `FrameChain.newPlaceAct`). So the realized transport of a map over the
alphabet of the cell is natural for the passages of the extra words (`CellNatural`) as soon as the transport commutes
with these actions of the new places on the openings of the base words (`cellNatural_of_newPlaceAct`). The action
passes the new letter through the old tuples by the passages of the old codes through the new codes, so an old point
moved by such a passage keeps its transport.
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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.cw Notation.PcY

/-- The carrier of the regular frame of the extra word of a list of letters of the cell, on the coordinates of its
base word. -/
abbrev cellExtraCarrier (l : List Bool) :=
  (X.adjoinWireWordCarrier R' E false (l.map (cw))).ofEquiv (wireEquiv Y N R' X E l).symm

/-- **The realized transport is natural for the passages of the extra words as soon as the transport commutes with the
actions of the new places** (Lemma 15.16). -/
theorem cellNatural_of_newPlaceAct {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hN : ∀ (n : Matrix ((S.outer.toFrob.sum N.G N.mixed).word (FrameChain.newWord S.outer N.G N.mixed Cd)) Unit ℂ)
      β, (CTY) g * FrameChain.newPlaceAct S.outer N.G N.mixed Y.O
        (cellExtraCarrier Y N R' X E ((AlphY).rword U)) n β =
      FrameChain.newPlaceAct S.outer N.G N.mixed Y.O (cellExtraCarrier Y N R' X E ((AlphY).rword W)) n β * (CTY) g) :
    CellNatural Y N R' X E g :=
  cellNatural_of_newElts Y N R' X E hg fun n =>
    FrameChain.realizeMat_newElt_chain S.outer N.G N.mixed Cd Y.O R'
      (FrameChain.newWord_disjoint S.outer N.G N.mixed Cd Y.O) (FrameChain.newWord_regular S.outer N.G N.mixed Cd)
      (cellExtraCarrier Y N R' X E ((AlphY).rword U)) (cellExtraCarrier Y N R' X E ((AlphY).rword W)) n
      (realNat_leftLin Y hg) (hN n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
