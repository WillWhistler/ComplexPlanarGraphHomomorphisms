module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFlatCrossing
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLitClosure
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
/-!
# Words with flat transports and total move zero pass the ranges literally (Lemma 15.17)

Section 15 (on the corner the S-host is the opening of `U c U^*`, the same at every pin
of the corner), Section 15 (every chain passes every realized probe and every total-zero range on
it), Lemma 15.17 (the half-passage of an opened word through a letter) and Lemma 13.19 (the passage
through a word is the successive passage through its letters).

A passage `T` through a letter is **in block form on pin-wise ranges** `E t` (`BlockFormOn`) when on the range at the
pin `t` it is the block `P t′ t` on the letter times the transport `τ t′ t` on the word. The half-passage of a reading
in crossing form is in block form with the blocks of the passage of the pins past the letter
(`blockFormOn_letterMat`). If the transports keep the ranges and compose (`τ t″ t′ τ t′ t = τ t″ t` on `E t`, one
transport for all letters: the transports translate the positions with the pins), the successive passage through two
letters is in block form with the composite blocks (`blockFormOn_successiveCarrier`), and so is the passage through a
word of charged letters (`blockFormOn_listCable`). When the composite blocks of a word are literal (its letter moves
compose to the identity) and `τ t t = 1` on `E t`, every family of the ranges passes the word literally
(`passLitM_of_blockFormOn`, `passLitM_listCable_of_blockFormOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Finset SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Generic

variable {Tp W Kx : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] [Fintype Kx] [DecidableEq Kx]

variable {Y X : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

end Generic

section Words

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {Tp W Kx : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] [Fintype Kx]
  [DecidableEq Kx]

/-- **The composite blocks of a word of charged letters**: the successive composite of the blocks of its letters, the
literal block on the empty word. -/
def wordBlock (PW : Fin (Charged.dLetters period) → Tp → Tp → Matrix (Fin q) (Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)), Tp → Tp →
      Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ
  | [] => fun t' t => if t' = t then (1 : Matrix Unit Unit ℂ) else 0
  | a :: w => fun t' t => Matrix.of fun p p' => ∑ t₁, PW a t₁ t p.1 p'.1 * wordBlock PW w t' t₁ p.2 p'.2

end Words

end SymPlGH.Evaluation.Odd.Record
