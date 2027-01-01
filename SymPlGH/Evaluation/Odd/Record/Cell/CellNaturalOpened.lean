module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalCompress
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedNewPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell for the new codes realized in opened words (Lemma 15.16)

Lemmas 13.19, 15.16 and 15.17.

For the new codes realized in opened words (`openedNewCodes Dt L`), every letter of the new places passes the old
word by the compression of the successive inverse passages of the old codes through its opened word
(`openedOldQ`), and the carrier of an extra word by the compression of the successive half-passages of its opened
word at the charged letters of the wire (`openedWireQ`). So the realized transport is natural for the passages of the
extra words (`CellNatural`) as soon as the decompressed transport is natural for these successive passages of the
opened words through the old word and then the wire (`cellNatural_of_openedNat`).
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

/-- The opened word of a letter of the family (a point at the old letters). -/
def openedOmega : Bool ⊕ (openedNewCodes Dt L).τ → Type
  | Sum.inl _ => PUnit
  | Sum.inr t => openedIdx S (Dt t).word

/-- The opened letters are finite. -/
instance openedOmega_fintype : ∀ s, Fintype (openedOmega Dt L s)
  | Sum.inl _ => inferInstanceAs (Fintype PUnit)
  | Sum.inr t => inferInstanceAs (Fintype (openedIdx S (Dt t).word))

/-- The opened letters have decidable equality. -/
instance openedOmega_decEq : ∀ s, DecidableEq (openedOmega Dt L s)
  | Sum.inl _ => inferInstanceAs (DecidableEq PUnit)
  | Sum.inr t => inferInstanceAs (DecidableEq (openedIdx S (Dt t).word))

/-- The isometry of a new code into its opened word (zero at the old letters). -/
def openedEmb : ∀ s : Bool ⊕ (openedNewCodes Dt L).τ,
    Matrix (openedOmega Dt L s) ((openedNewCodes Dt L).family.code s).H ℂ
  | Sum.inl _ => 0
  | Sum.inr t => (Dt t).emb

/-- The successive inverse passages of the old codes through the opened word of a new code, over the old word. -/
def openedOldQ : ∀ s : Bool ⊕ (openedNewCodes Dt L).τ,
    Matrix ((openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort) × openedOmega Dt L s)
      (openedOmega Dt L s × (openedNewCodes Dt L).family.word (CopyFrame.oldWord _ Y.O.sort)) ℂ
  | Sum.inl _ => 0
  | Sum.inr t => FrobCodeFamily.wordPassOf
      (oldLetterPassOf (openedNewCodes Dt L) (fun o => (oldCable S o (Dt t).word)ᴴ)) (CopyFrame.oldWord _ Y.O.sort)

/-- The half-passages of the opened word of a new code at the charged letters (zero at the letters not of charge
`±1`). -/
def openedPassA (t : τ) (a : Fin (Charged.dLetters period)) :
    Matrix (Fin q × openedIdx S (Dt t).word) (openedIdx S (Dt t).word × Fin q) ℂ :=
  if ha : Charged.IsKeptD period a then (Dt t).passA a ha else 0

/-- The successive half-passages of the opened word of a new code through the carrier of an extra word. -/
def openedWireQ (l : List Bool) : ∀ s : Bool ⊕ (openedNewCodes Dt L).τ,
    Matrix (Fine.wordTy (YB) (wireBase Y l) × openedOmega Dt L s)
      (openedOmega Dt L s × Fine.wordTy (YB) (wireBase Y l)) ℂ
  | Sum.inl _ => 0
  | Sum.inr t => reindexCarrierPassage (wireEquiv Y (openedNewCodes Dt L) R' X E l).symm
      (X.adjoinWireWordPassOf R' E false (openedPassA Dt t) (l.map (cw)))

/-- A new code in the new word. -/
theorem mem_newWord_inr {s : Bool ⊕ (openedNewCodes Dt L).τ}
    (hs : s ∈ FrameChain.newWord S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd) :
    ∃ t : τ, s = Sum.inr t := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  exact ⟨_, rfl⟩

/-- The charged letters of the letters of a wire have charge `±1`. -/
theorem wirePair_kept (l : List Bool) :
    ∀ a ∈ l.map (cw), ∀ b ∈ X.adjoinWirePairOf E false a, Charged.IsKeptD period b := by
  intro a ha b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
  rw [X.adjoinWirePairOf_cellWireLetter R' E c] at hb
  have hb' := List.mem_singleton.mp hb
  subst hb'
  cases c
  · simp only [Bool.cond_false, Degree.neg_negOne_eq]
    exact Charged.isKeptD_one period false
  · exact Charged.isKeptD_negOne period false

/-- **The carrier of an extra word passes a new code by the compression of the successive half-passages of its opened
word**, keeping the range. -/
theorem openedWire_pass (l : List Bool) (t : τ) :
    (cellExtraCarrier Y (openedNewCodes Dt L) R' X E l).pass (Sum.inr t) =
        compressBase (openedEmb Dt L (Sum.inr t)) (openedWireQ Y Dt L R' X E l (Sum.inr t)) ∧
      MatrixPassNatural (openedWireQ Y Dt L R' X E l (Sum.inr t)) (openedWireQ Y Dt L R' X E l (Sum.inr t))
        (openedEmb Dt L (Sum.inr t) * (openedEmb Dt L (Sum.inr t))ᴴ) :=
  cellExtraCarrier_pass_compress Y (openedNewCodes Dt L) R' X E l (Sum.inr t) (Dt t).emb (Dt t).embIso
    (openedPassA Dt t) fun a ha b hb => by
      have hk := wirePair_kept (Dt := Dt) (L := L) (R' := R') (X := X) (E := E) l a ha b hb
      have e : openedPassA Dt t b = (Dt t).passA b hk := by
        unfold openedPassA
        simp [hk]
      refine ⟨?_, ?_⟩
      · rw [e]
        exact openedNew_chargedLetter_pass Dt L t b hk
      · rw [e]
        exact openedNew_passA_keepsRange Dt t b hk

/-- The opened embeddings of the new codes are isometries. -/
theorem openedEmb_iso : ∀ s ∈ FrameChain.newWord S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd,
    (openedEmb Dt L s)ᴴ * openedEmb Dt L s = 1 := by
  intro s hs
  obtain ⟨t, rfl⟩ := mem_newWord_inr Dt L hs
  exact (Dt t).embIso

/-- The old passages of the opened new codes. -/
theorem openedOld_pass : ∀ s ∈ FrameChain.newWord S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd,
    ((openedNewCodes Dt L).family.codeWordCarrier (CopyFrame.oldWord _ Y.O.sort)).pass s =
      compressBase (openedEmb Dt L s) (openedOldQ Y Dt L s) := by
  intro s hs
  obtain ⟨t, rfl⟩ := mem_newWord_inr Dt L hs
  exact (newCode_oldWord_pass (openedNewCodes Dt L) t (Dt t).emb (Dt t).embIso _
    (openedNew_oldLetter_pass Dt L t) (openedNew_oldCable_keepsRange Dt t) Y.O.sort).1

/-- For each sort `s` of the new word, the passage at `s` of the extra carrier is the compression
    by the opened embedding at `s` of the opened wire passage. -/
theorem openedWire_pass_mem (l : List Bool) :
    ∀ s ∈ FrameChain.newWord S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd,
      (cellExtraCarrier Y (openedNewCodes Dt L) R' X E l).pass s =
        compressBase (openedEmb Dt L s) (openedWireQ Y Dt L R' X E l s) := by
  intro s hs
  obtain ⟨t, rfl⟩ := mem_newWord_inr Dt L hs
  exact (openedWire_pass Y Dt L R' X E l t).1

/-- For each sort `s` of the new word, the range projection of the opened embedding at `s` is
    natural for the opened wire passage at `s`. -/
theorem openedWire_range_mem (l : List Bool) :
    ∀ s ∈ FrameChain.newWord S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd,
      MatrixPassNatural (openedWireQ Y Dt L R' X E l s) (openedWireQ Y Dt L R' X E l s)
        (openedEmb Dt L s * (openedEmb Dt L s)ᴴ) := by
  intro s hs
  obtain ⟨t, rfl⟩ := mem_newWord_inr Dt L hs
  exact (openedWire_pass Y Dt L R' X E l t).2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
