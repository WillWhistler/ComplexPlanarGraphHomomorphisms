module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base words of the words of a cell carried to a position pair (Lemmas 15.17 and 13.19)

Lemma 15.17 (the transported `X^c` over the same old regular frame), Lemma 13.19 (the
opening of a carrier).

The letters `W`, `Wᵛ` of all the shores are those of the cell, and every probe and every one-letter vacuum lift is
realized in the same words in `W`, `Wᵛ` as the probes and lifts of the cell. So a word of the cell carried to any
position pair has the realization word and the base word of the word:

* `copyAlph_word`, `copy_rword_atPair`: the realization words of the carried letters and words;
* `copy_wordObj_base`: the base words of the words in the wire agree;
* `copyBase_atPair`, `copyBaseEquiv`, `compPass_copyBase`: **the base word of a word of the cell carried to `c` is its
  base word at the cell**, with its coordinates and the passage of the old regular frame through its carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY

/-- The probes of all the shores are realized in `Wᵛ W Wᵛ W`. -/
theorem copyAlph_word_probe (k : Fin (Y.M.outerFamily.slotCount Y.O.sort true) ⊕
    Fin (Y.M.outerFamily.slotCount Y.O.sort false)) :
    (FAlphY).word (.inr (.inl k)) = [true, false, true, false] :=
  rfl

/-- The vacuum lifts of all the shores are realized in `Wᵛ W Wᵛ W`. -/
theorem copyAlph_word_lift (k : Fin (Y.M.outerFamily.slotCount Y.O.sort true) ⊕
    Fin (Y.M.outerFamily.slotCount Y.O.sort false)) :
    (FAlphY).word (.inr (.inr k)) = [true, false, true, false] ++ [] :=
  rfl

/-- The two probes of the cell are realized in `Wᵛ W Wᵛ W`. -/
theorem cellAlph_word_probe (b : Bool) : (AlphY).word (.inr (.inl b)) = [true, false, true, false] :=
  rfl

/-- The two vacuum lifts of the cell are realized in `Wᵛ W Wᵛ W`. -/
theorem cellAlph_word_lift (b : Bool) : (AlphY).word (.inr (.inr b)) = [true, false, true, false] ++ [] :=
  rfl

/-- **The carried letters are realized in the words of the letters of the cell.** -/
theorem copyAlph_word (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) :
    ∀ l, (FAlphY).word (cellLetterAtPair Y.M Y.O c l) = (AlphY).word l
  | .inl b => (rfl : (FAlphY).word (.inl b) = [b]).trans (rfl : (AlphY).word (.inl b) = [b]).symm
  | .inr (.inl b) => (copyAlph_word_probe Y _).trans (cellAlph_word_probe Y b).symm
  | .inr (.inr b) => (copyAlph_word_lift Y _).trans (cellAlph_word_lift Y b).symm

/-- **The realization word of a word of the cell carried to `c` is its realization word at the cell.** -/
theorem copy_rword_atPair (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    (FAlphY).rword (cellWordAtPair Y.M Y.O c U) = (AlphY).rword U :=
  Detectors.Alpha.rword_freeWordMap (AlphY) (FAlphY) _ (copyAlph_word Y c) U

/-- The base words of the letters `W`, `Wᵛ` of all the shores are the letters `V`, `Vᵛ`. -/
theorem copy_letter_base_false :
    ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) ((FExtY).letter false) =
      .letter (Sum.inl ShoreCharged.V) :=
  rfl

/-- The base word of the copied letter at `true` is the letter `Vd`. -/
theorem copy_letter_base_true :
    ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) ((FExtY).letter true) =
      .letter (Sum.inl ShoreCharged.Vd) :=
  rfl

/-- The base words of the letters `W`, `Wᵛ` of the cell are the letters `V`, `Vᵛ`. -/
theorem cell_letter_base_false :
    ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).letter false) =
      .letter (Sum.inl ShoreCharged.V) :=
  rfl

/-- The base word of the cell letter at `true` is the letter `Vd`. -/
theorem cell_letter_base_true :
    ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).letter true) =
      .letter (Sum.inl ShoreCharged.Vd) :=
  rfl

/-- The base word of a letter of the wire of all the shores is that of the letter of the cell. -/
theorem copy_letter_base (b : Bool) :
    ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) ((FExtY).letter b) =
      ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).letter b) := by
  cases b
  · exact (copy_letter_base_false Y).trans (cell_letter_base_false Y).symm
  · exact (copy_letter_base_true Y).trans (cell_letter_base_true Y).symm

/-- The base word of a word in the wire of all the shores, letter by letter. -/
theorem copy_wordObj_base_cons (b : Bool) (T : List Bool) :
    ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) ((FExtY).wordObj (b :: T)) =
      Word.tensor (ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base)
        ((FExtY).letter b))
        (ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) ((FExtY).wordObj T)) :=
  rfl

/-- The base word of a word in the wire of the cell, letter by letter. -/
theorem cell_wordObj_base_cons (b : Bool) (T : List Bool) :
    ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).wordObj (b :: T)) =
      Word.tensor (ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)
        ((ExtCY).letter b))
        (ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).wordObj T)) :=
  rfl

/-- **The base words of the words in the wire of all the shores are those of the cell.** -/
theorem copy_wordObj_base : ∀ T : List Bool,
    ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base) ((FExtY).wordObj T) =
      ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) ((ExtCY).wordObj T)
  | [] => rfl
  | b :: T =>
    (copy_wordObj_base_cons Y b T).trans ((congrArg₂ Word.tensor (copy_letter_base Y b) (copy_wordObj_base T)).trans
      (cell_wordObj_base_cons Y b T).symm)

/-- **The base word of a word of the cell carried to a position pair is its base word at the cell** (Lemma 15.17). -/
theorem copyBase_atPair (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    copyBase Y (cellWordAtPair Y.M Y.O c U) = (CBaseY) U := by
  unfold copyBase
  rw [copy_rword_atPair Y c U]
  exact copy_wordObj_base Y _

/-- **The coordinates of the base word of a carried word are those of the base word at the cell.** -/
def copyBaseEquiv (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    Fine.wordTy (YB) (copyBase Y (cellWordAtPair Y.M Y.O c U)) ≃ Fine.wordTy (YB) ((CBaseY) U) :=
  Equiv.cast (congrArg (Fine.wordTy (YB)) (copyBase_atPair Y c U))

/-- The passage of the old regular frame through the carriers of two equal words, read through the cast of the
coordinates. -/
theorem compPass_wordCar_cast {w w' : Word (ShoreCharged ⊕ Bool)} (h : w = w') :
    S.outer.compPass (Fine.wordCar (PcY) w) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Fine.wordCar (PcY) w') Y.O.sort Y.O.res.ι).submatrix
        ((Equiv.cast (congrArg (Fine.wordTy (YB)) h)).prodCongr (Equiv.refl _))
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (Fine.wordTy (YB)) h))) := by
  subst h
  rfl

/-- **The passage of the old regular frame through the carrier of a carried word is that of the word at the cell**,
read through `copyBaseEquiv`. -/
theorem compPass_copyBase (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (cellWordAtPair Y.M Y.O c U))) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι).submatrix
        ((copyBaseEquiv Y c U).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (copyBaseEquiv Y c U)) :=
  compPass_wordCar_cast Y (copyBase_atPair Y c U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
