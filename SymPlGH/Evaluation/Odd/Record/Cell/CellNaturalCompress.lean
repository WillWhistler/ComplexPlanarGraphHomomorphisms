module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalRegroup
public import SymPlGH.Evaluation.Odd.Codes.FrobPassCompress
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePassCompress
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the passages of larger bases (Lemma 15.16)

Lemmas 15.16 and 15.17 (the structural maps lift naturally for the passages through `W` and
`Wᵛ`), Lemma 13.19.

When every letter of the new places passes the old word and the carriers of the extra words by compressions of
passages of a larger base keeping its range (for the new codes realized in opened words: the opened word of the code,
`openedNew_oldLetter_pass`, `openedNew_chargedLetter_pass`), the realized transport is natural for the passages of
the extra words (`CellNatural`) as soon as the decompressed transport is natural for the successive passages of the
larger bases through the old word and the carrier of the extra word (`cellNatural_of_compressedPass`).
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

/-- **The carrier of an extra word passes a code by a compression** when the charged letters of the letters of the
wire do, by passages keeping the range. -/
theorem cellExtraCarrier_pass_compress (l : List Bool) (c : Bool ⊕ N.τ) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (e : Matrix Ω (N.family.code c).H ℂ) (hiso : eᴴ * e = 1)
    (Q : Fin (Charged.dLetters period) → Matrix (Fin q × Ω) (Ω × Fin q) ℂ)
    (h : ∀ a ∈ l.map (cw), ∀ b ∈ X.adjoinWirePairOf E false a,
      (chargedSel period N.V' N.W' (Charged.chargeOf period b)).pass c = compressBase e (Q b) ∧
        MatrixPassNatural (Q b) (Q b) (e * eᴴ)) :
    (cellExtraCarrier Y N R' X E l).pass c = compressBase e (reindexCarrierPassage (wireEquiv Y N R' X E l).symm
        (X.adjoinWireWordPassOf R' E false Q (l.map (cw)))) ∧
      MatrixPassNatural (reindexCarrierPassage (wireEquiv Y N R' X E l).symm
          (X.adjoinWireWordPassOf R' E false Q (l.map (cw))))
        (reindexCarrierPassage (wireEquiv Y N R' X E l).symm
          (X.adjoinWireWordPassOf R' E false Q (l.map (cw)))) (e * eᴴ) := by
  obtain ⟨h1, r1⟩ := X.adjoinWireWordCarrier_pass_compress R' E false c e hiso Q (l.map (cw)) h
  exact FrobCodeFamily.Carrier.ofEquiv_pass_compress _ _ c e h1 r1

end RNatCell

end SymPlGH.Evaluation.Odd.Record
