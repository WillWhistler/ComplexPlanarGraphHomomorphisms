module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalLift
public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewRegroup
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the passages of the new letters (Lemma 15.16)

Lemmas 13.19 and 15.16 (`I ⊗ f` a bimodule map exactly when
`c_V (I ⊗ f) = (f ⊗ I) c_Y`).

The realized transport of a map over the alphabet of the cell is natural for the passages of the extra words
(`CellNatural`) as soon as the decompressed transport is natural, for each letter of the new places, for its passage
through the old word and then through the carrier of the extra word (`cellNatural_of_newLetterPass`, by
`FrameChain.newCable_liftNew_head` and `cellNatural_of_newLift`).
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

/-- **The realized transport is natural for the passages of the extra words as soon as the decompressed transport is
natural for the passages of the letters of the new places through the old word and then the carrier of the extra
word** (Lemma 15.16). -/
theorem cellNatural_of_newLetterPass {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    (hf : ∀ s ∈ FrameChain.newWord S.outer N.G N.mixed Cd, ∀ a c,
      passageBlock ((((S.outer.toFrob.sum N.G N.mixed).codeWordCarrier (CopyFrame.oldWord _ Y.O.sort)).tensor
          (cellExtraCarrier Y N R' X E ((AlphY).rword W))).pass s) a c *
          ((FrameChain.tupIota S.outer N.G N.mixed Y.O ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
            ((FrameChain.tupIota S.outer N.G N.mixed Y.O)ᴴ ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ))) =
        ((FrameChain.tupIota S.outer N.G N.mixed Y.O ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
            ((FrameChain.tupIota S.outer N.G N.mixed Y.O)ᴴ ⊗ₖ
              (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ))) *
          passageBlock ((((S.outer.toFrob.sum N.G N.mixed).codeWordCarrier (CopyFrame.oldWord _ Y.O.sort)).tensor
            (cellExtraCarrier Y N R' X E ((AlphY).rword U))).pass s) a c) :
    CellNatural Y N R' X E g :=
  cellNatural_of_newLift Y N R' X E hg fun n =>
    FrameChain.newCable_liftNew_head S.outer N.G N.mixed Y.O _ _ _ n _ hf

end RNatCell

end SymPlGH.Evaluation.Odd.Record
