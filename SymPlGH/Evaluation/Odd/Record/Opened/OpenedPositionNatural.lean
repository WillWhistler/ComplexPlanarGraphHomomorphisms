module

public import SymPlGH.Evaluation.Odd.Record.PairPassLetterScalar
public import SymPlGH.Evaluation.Odd.Codes.CopyPositionMap

/-!
# Maps between new codes natural for their letters are natural for the pair carriers and the crossings (Lemma 13.19)

Lemma 13.19 (successive passages through a word; maps of codes natural for the carriers),
Lemma 15.17 (the passages of the new codes through the letters of charge `±1`, the crossings the passages through the
opened words), Lemma 15.17 (the position map is a code map natural for the carriers).

For new codes realized in opened words (`OpenedCode`) and a matrix `M` from the coordinates of a code `s` to those of
a code `t`, natural for their half-passages through the carriers of the kept grades and for the inverse passages of
the outer codes through them:

* `letterPass_natural`, `wordCable_natural`, `openedCable_natural`, `newCross_natural`: it is natural for the passages
  through every degree letter, every word, every opened word and the crossings with every new code;
* `openedNewCodes_T_natural`: **it is natural for the crossings of `s` and `t` with every code of the family**;
* `openedNewCodes_pair_natural`: **it is natural for the passages through the carrier of the pair of each fused
  letter**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Opened

variable {Os Ot : OpenedCode S} {M : Matrix Ot.code.H Os.code.H ℂ}
  (hV : ∀ m, MatrixPassNatural (Os.passV m) (Ot.passV m) M)
  (hW : ∀ m, MatrixPassNatural (Os.passW m) (Ot.passW m) M)

include hV hW in
/-- **A map natural for the half-passages is natural for the passage through every degree letter.** -/
theorem letterPass_natural (a : Fin (Charged.dLetters period)) :
    MatrixPassNatural (Os.letterPass a) (Ot.letterPass a) M := by
  unfold OpenedCode.letterPass chargedSel
  split
  · unfold OpenedCode.passV'
    split
    · exact hV _
    · exact literal_natural M
  · unfold OpenedCode.passW'
    split
    · exact hW _
    · exact literal_natural M

/-- **A map natural for the passages through the letters is natural for the passage through every word.** -/
theorem listCable_natural {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {f : Fin (Charged.dLetters period) → Matrix (Fin q × A) (A × Fin q) ℂ}
    {g : Fin (Charged.dLetters period) → Matrix (Fin q × B) (B × Fin q) ℂ} {N : Matrix B A ℂ}
    (h : ∀ a, MatrixPassNatural (f a) (g a) N) :
    ∀ w : List (Fin (Charged.dLetters period)), MatrixPassNatural (listCable f w) (listCable g w) N
  | [] => literal_natural N
  | a :: w => (h a).successiveCarrier (listCable_natural h w)

include hV hW in
/-- A map natural for the letter passages of two new codes is natural for their word cables. -/
theorem wordCable_natural (w : List (Fin (Charged.dLetters period))) :
    MatrixPassNatural (Os.wordCable w) (Ot.wordCable w) M :=
  listCable_natural (letterPass_natural hV hW) w

variable (hO : ∀ o, MatrixPassNatural (oldMix S Os.code Os.word Os.emb o)ᴴ (oldMix S Ot.code Ot.word Ot.emb o)ᴴ M)

include hV hW hO in
/-- **A map natural for the half-passages and the inverse outer passages is natural for the passage through every
opened word.** -/
theorem openedCable_natural (w : List (Fin (Charged.dLetters period))) :
    MatrixPassNatural (Os.cable w) (Ot.cable w) M :=
  ((hO false).successiveCarrier (hO true)).successiveCarrier (wordCable_natural hV hW w)

include hV hW hO in
/-- **A map natural for the half-passages and the inverse outer passages is natural for the crossings with every new
code.** -/
theorem newCross_natural (Ou : OpenedCode S) : MatrixPassNatural (newCross Os Ou) (newCross Ot Ou) M :=
  (openedCable_natural hV hW hO Ou.word).restrictProbe Ou.emb

end Opened

section NewCodes

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt) {s t : τ}
  {M : Matrix (Dt t).code.H (Dt s).code.H ℂ}
  (hV : ∀ m, MatrixPassNatural ((Dt s).passV m) ((Dt t).passV m) M)
  (hW : ∀ m, MatrixPassNatural ((Dt s).passW m) ((Dt t).passW m) M)
  (hO : ∀ o, MatrixPassNatural (oldMix S (Dt s).code (Dt s).word (Dt s).emb o)ᴴ
    (oldMix S (Dt t).code (Dt t).word (Dt t).emb o)ᴴ M)

include hV hW hO in
/-- **A map natural for the half-passages and the inverse outer passages is natural for the crossings with every
code of the family** (for Lemma 15.17). -/
theorem openedNewCodes_T_natural (u : Bool ⊕ τ) :
    MatrixPassNatural ((openedNewCodes Dt L).family.T (Sum.inr s) u) ((openedNewCodes Dt L).family.T (Sum.inr t) u)
      M := by
  rcases u with o | u
  · exact hO o
  · exact newCross_natural hV hW hO (Dt u)

include hV hW in
/-- **A map natural for the half-passages is natural for the passages through the carrier of the pair of each fused
letter.** -/
theorem openedNewCodes_pair_natural (j : Fin 2) :
    MatrixPassNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr s))
      ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t)) M := by
  have hk : ∀ (x : Fin (2 * period)) (hx : Charged.IsKept period x),
      MatrixPassNatural (Charged.keptSel period (Dt s).passV (Dt s).passW x hx)
        (Charged.keptSel period (Dt t).passV (Dt t).passW x hx) M := by
    intro x hx
    unfold Charged.keptSel
    split
    · exact hV _
    · exact hW _
  have h1 := Charged.isKeptD_pairDeg period (decide (j = 1))
  have h2 := Charged.isKeptD_pairDegV period (decide (j = 1))
  have e1 := openedNewCodes_chargedSel_pass_inr Dt L _ h1
  have e2 := openedNewCodes_chargedSel_pass_inr Dt L _ h2
  show MatrixPassNatural (successiveCarrierPassage _ (successiveCarrierPassage _ _))
    (successiveCarrierPassage _ (successiveCarrierPassage _ _)) M
  rw [e1 s, e1 t, e2 s, e2 t]
  exact (hk _ h1).successiveCarrier ((hk _ h2).successiveCarrier (literal_natural M))

end NewCodes

end SymPlGH.Evaluation.Odd.Record
