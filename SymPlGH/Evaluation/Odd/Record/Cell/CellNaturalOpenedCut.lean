module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobPassCompressCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the opened-word naturality on the code ranges

Lemmas 13.19, 15.16 and 15.17.

The passages of the new letters are compressions along the isometries of the codes into their opened words, so the
opened-word naturality of the decompressed transport is needed only after the cut by the range of the code on the
incoming opened word (`cellNatural_of_openedNat_cut`, by `Carrier.tensor_block_comm_of_compress_cut`).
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
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc_3 Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.cw Notation.PcY

/-- **The realized transport is natural for the passages of the extra words, for the new codes realized in opened
words**, as soon as the decompressed transport is natural on the ranges of the codes for the successive passages of
their opened words through the old word and then the carrier of the extra word (Lemma 15.16). -/
theorem cellNatural_of_openedNat_cut {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    (hN : ∀ s ∈ FrameChain.newWord S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd,
      successiveCarrierPassage (openedOldQ Y Dt L s) (openedWireQ Y Dt L R' X E ((AlphY).rword W) s) *
          ((1 : Matrix (openedOmega Dt L s) (openedOmega Dt L s) ℂ) ⊗ₖ
            ((FrameChain.tupIota S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Y.O ⊗ₖ
                (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
              ((FrameChain.tupIota S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Y.O)ᴴ ⊗ₖ
                (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)))) *
          ((openedEmb Dt L s * (openedEmb Dt L s)ᴴ) ⊗ₖ
            (1 : Matrix ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
              Fine.wordTy (YB) ((CBaseY) U)) ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
              Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
        (((FrameChain.tupIota S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Y.O ⊗ₖ
                (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * (CTY) g *
              ((FrameChain.tupIota S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Y.O)ᴴ ⊗ₖ
                (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ))) ⊗ₖ
            (1 : Matrix (openedOmega Dt L s) (openedOmega Dt L s) ℂ)) *
          successiveCarrierPassage (openedOldQ Y Dt L s) (openedWireQ Y Dt L R' X E ((AlphY).rword U) s) *
          ((openedEmb Dt L s * (openedEmb Dt L s)ᴴ) ⊗ₖ
            (1 : Matrix ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
              Fine.wordTy (YB) ((CBaseY) U)) ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) ×
              Fine.wordTy (YB) ((CBaseY) U)) ℂ))) :
    CellNatural Y (openedNewCodes Dt L) R' X E g :=
  cellNatural_of_newLetterPass Y (openedNewCodes Dt L) R' X E hg fun s hs =>
    FrobCodeFamily.Carrier.tensor_block_comm_of_compress_cut _ _ _ s (openedEmb Dt L s) (openedEmb_iso Dt L s hs)
      (openedOld_pass Y Dt L s hs) (openedWire_pass_mem Y Dt L R' X E _ s hs)
      (openedWire_pass_mem Y Dt L R' X E _ s hs) (openedWire_range_mem Y Dt L R' X E _ s hs)
      (openedWire_range_mem Y Dt L R' X E _ s hs) _ (hN s hs)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
