module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalNew
public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the lift to the appended word (Lemma 15.16)

Lemmas 13.19 and 15.16.

The realized transport of a map over the alphabet of the cell is natural for the passages of the extra words
(`CellNatural`) as soon as the lift of the transport to the word of the new places followed by the old word
(`FrameChain.liftNew`) commutes with the full right actions of the elements of the new places through the cables of the
carriers of the extra words over the appended word, on the range of the regular unit of the new places
(`cellNatural_of_newLift`, by `FrameChain.comm_newPlaceAct_of_lift` and `cellNatural_of_newPlaceAct`).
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

/-- **The realized transport is natural for the passages of the extra words as soon as its lift to the appended word
commutes with the full right actions of the new places through the cables** (Lemma 15.16). -/
theorem cellNatural_of_newLift {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (h : ∀ n : Matrix ((S.outer.toFrob.sum N.G N.mixed).word (FrameChain.newWord S.outer N.G N.mixed Cd)) Unit ℂ,
      FrameChain.newCable S.outer N.G N.mixed Y.O (cellExtraCarrier Y N R' X E ((AlphY).rword W)) n *
          FrameChain.liftNew S.outer N.G N.mixed Y.O (FrameChain.newWord S.outer N.G N.mixed Cd) ((CTY) g) *
          ((FrameChain.headPartMat S.outer N.G N.mixed Y.O (FrameChain.newWord S.outer N.G N.mixed Cd) * Y.O.res.ι) ⊗ₖ
            (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
        FrameChain.liftNew S.outer N.G N.mixed Y.O (FrameChain.newWord S.outer N.G N.mixed Cd) ((CTY) g) *
          FrameChain.newCable S.outer N.G N.mixed Y.O (cellExtraCarrier Y N R' X E ((AlphY).rword U)) n *
          ((FrameChain.headPartMat S.outer N.G N.mixed Y.O (FrameChain.newWord S.outer N.G N.mixed Cd) * Y.O.res.ι) ⊗ₖ
            (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ))) :
    CellNatural Y N R' X E g :=
  cellNatural_of_newPlaceAct Y N R' X E hg fun n β =>
    FrameChain.comm_newPlaceAct_of_lift S.outer N.G N.mixed Y.O _ _ _ n _ (h n) β

end RNatCell

end SymPlGH.Evaluation.Odd.Record
