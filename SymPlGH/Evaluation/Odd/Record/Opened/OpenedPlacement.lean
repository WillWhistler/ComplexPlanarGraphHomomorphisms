module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMembers
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The new codes realized in opened words as new codes of Lemma 13.28, and their placement

Lemmas 13.19, 13.28 and 15.17, and Section 15.

A family of codes realized in opened words (`OpenedCode`) with the cross laws (`CrossLaws`) is a family of new
codes of the verification component as codes of Lemma 13.28 (`openedNewCodes`): the codes with their crossings
(`newFamily`), the passages of the outer codes through them (`newMixed`), their half-passages through the carriers of
the kept grades (`keptV`, `keptW`) with the half-braids with the outer passages, the naturality of the readers of the
letters of charge
`±1`, the mates at dual grades and algebraic entries, all read off the codes. They are placed by ranges at their opened
words (`openedRanges`): the crossings are the compressions of the passages of the opened words through one another, the
half-passages those of the members at the letters. With the passages of the outer codes through the opened words and
the source identification of the codes, this is a placement of the new codes (`openedPlacement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-- The carrier selected at a kept letter passes a code by the passages selected at the letter. -/
theorem Charged.keptSel_pass {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] (V W : Charged.KeptGrade period → F.Carrier Y) (x : Fin (2 * period))
    (h : Charged.IsKept period x) (s : σ) :
    (Charged.keptSel period V W x h).pass s =
      Charged.keptSel period (fun m => (V m).pass s) (fun m => (W m).pass s) x h := by
  unfold Charged.keptSel
  split <;> rfl

section NewCodes

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- **The new codes realized in opened words as new codes of Lemma 13.28** (Lemma 15.17):
the codes with their crossings, the passages of the outer codes through them, their half-passages through the
carriers of the kept grades, with the half-braids of the outer passages (the old naturality and its inverse), the
naturality of the readers, the mates and algebraic entries of the codes. -/
def openedNewCodes : FrobNewCodes S where
  τ := τ
  G := newFamily Dt L
  mixed := newMixed Dt L
  passV := keptV Dt L
  passW := keptW Dt L
  braidV_on m s t := (Dt t).braidV m s
  braidV_no m s t := ((Dt t).braidV m s).reversed ((Dt t).oldMix_unitary s).1 ((Dt t).oldMix_unitary s).2
  braidW_on m s t := (Dt t).braidW m s
  braidW_no m s t := ((Dt t).braidW m s).reversed ((Dt t).oldMix_unitary s).1 ((Dt t).oldMix_unitary s).2
  readerNew a ha t b d x := by
    rw [Charged.keptSel_pass]
    exact (Dt t).readerNew a ha b d x
  mateV m t := (Dt t).mateV m
  mateW m t := (Dt t).mateW m
  algebraic := newFamily_algebraic Dt L
  mix_algebraic := newMixed_algebraic Dt L
  passV_algebraic m t := (Dt t).passV_algebraic m
  passW_algebraic m t := (Dt t).passW_algebraic m

/-- The mixed passages of the opened new codes are the old mixed passages of the codes. -/
theorem openedNewCodes_mix (s : Bool) (t : τ) :
    (openedNewCodes Dt L).mixed.mix s t = oldMix S (Dt t).code (Dt t).word (Dt t).emb s := rfl

/-- At a letter of charge `±1` the carriers of the new codes pass a code by its half-passage at the letter. -/
theorem openedNewCodes_passSel (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (t : (openedNewCodes Dt L).τ) :
    (chargedSel period (openedNewCodes Dt L).passV' (openedNewCodes Dt L).passW' (Charged.chargeOf period a)).pass t =
      Charged.keptSel period (Dt t).passV (Dt t).passW (Charged.chargeOf period a) ha := by
  have e : chargedSel period (openedNewCodes Dt L).passV' (openedNewCodes Dt L).passW' (Charged.chargeOf period a) =
      Charged.keptSel period (fun m => (openedNewCodes Dt L).passV' m.1) (fun m => (openedNewCodes Dt L).passW' m.1)
        (Charged.chargeOf period a) ha :=
    Charged.chargedSel_eq_keptSel period _ _ _ ha
  rw [e, Charged.keptSel_pass]
  congr 1
  · funext m
    rw [FrobNewCodes.passV'_kept]
    rfl
  · funext m
    rw [FrobNewCodes.passW'_kept]
    rfl

/-- **The source identification of the new codes** (Lemma 15.17): that of every code at the kept grade one, and any
matrix at the literal carriers when the grade one is not kept. -/
theorem openedNewCodes_source :
    FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).passV' 1) ((openedNewCodes Dt L).passW' 1)
      (core D.presentation) := by
  by_cases h : Charged.IsKeptGrade period 1
  · have e : (⟨1, h⟩ : Charged.KeptGrade period) = Charged.KeptGrade.one period := by
      apply Subtype.ext
      show 1 = 1 % period
      rcases h with h | h
      · exact h
      · have h2 : period = 2 := by omega
        simp [h2]
    rw [FrobNewCodes.passV'_kept _ ⟨1, h⟩, FrobNewCodes.passW'_kept _ ⟨1, h⟩, e]
    intro t b b'
    exact (Dt t).source b b'
  · unfold FrobNewCodes.passV' FrobNewCodes.passW'
    rw [dite_eq_right h, dite_eq_right h]
    exact FrobCodeFamily.Carrier.literalC_hom _

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The new codes placed by ranges at their opened words** (for Lemma 15.17): every
code at the opened word of its letters by its isometry, with the members of its range, unit and product; the crossings
as the compressions of the passages of the opened words through one another; the half-passages as those of the
members at the letters. -/
def openedRanges : CodeRanges D period (openedNewCodes Dt L).G (openedNewCodes Dt L).passV'
    (openedNewCodes Dt L).passW' where
  amb t := openedKeptWord D period (Dt t).word
  I t := openedIdx S (Dt t).word
  ambChart t := openedKeptChart S (Dt t).word
  ambIso t := openedKeptChart_iso S (Dt t).word
  ambTyped t := openedKeptChart_typed S (Dt t).word
  ambAlgebraic t := openedKeptChart_algebraic S (Dt t).word
  ambWire t := opened_wire (S := S) xfer (chargedWordChart_wire C positive (Dt t).word)
  emb t := (Dt t).emb
  embIso t := (Dt t).embIso
  embAlgebraic t := (Dt t).embAlgebraic
  proj t := (Dt t).proj
  unitW t := (Dt t).unitW
  unitMem t := (Dt t).unitMem
  unitEq t := (Dt t).unitEq
  mulW t := (Dt t).mulW
  mulMem t := (Dt t).mulMem
  mulEq t := (Dt t).mulEq
  crossW s t := (Dt s).ambCable (Dt t).word
  crossMem s t := (Dt s).ambCable_mem xfer C positive conj keep (Dt t).word (Dt t).kept
  crossEq s t := crossW_eq (Dt s) (Dt t)
  passW a ha t := (Dt t).passA a ha
  passMem a ha t := (Dt t).passMem a ha
  passEq a ha t := ((Dt t).passEq a ha).trans (openedNewCodes_passSel Dt L a ha t).symm

/-- **The placement of the new codes realized in opened words** (for Lemma 15.17): the placement
by ranges at the opened words, the identities of the ranges, the passages of the outer codes as the compressions of
their passages through the opened words, and the source identification of the codes. -/
def openedPlacement : (openedNewCodes Dt L).Placement :=
  FrobNewCodes.Placement.ofRanges (openedRanges Dt L xfer C positive conj keep) (fun t => (Dt t).full) xfer
    (fun s t => oldCable S s (Dt t).word) (fun s t => oldCable_mem S xfer C positive s (Dt t).word)
    (fun _ _ => rfl) (openedNewCodes_source Dt L)

end NewCodes

end SymPlGH.Evaluation.Odd.Record
