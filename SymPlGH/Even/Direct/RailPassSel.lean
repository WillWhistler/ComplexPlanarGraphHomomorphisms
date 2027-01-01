module

public import SymPlGH.Even.Direct.TransportSel

/-!
# A rail passage keeps the selected positions of the rail and of the passed letter

Lemmas 14.24, 14.34 and 14.37, with Lemma 14.24 (for `Q_s` and a
fundamental carry, which passes the vacuum point literally, Lemma 14.13). The mirror of
`transports_swap`: the passage `ρ_(s,x)` of a rail `r` through a letter `x` goes from the word `r x` to
the word `x r`. The letter `x` moves from the second slot to the first and keeps its position; the rail
moves from the first slot to the second and keeps its position.

A map `U` from the opening of `b a` to that of `a c` carries the selection at `(j, i)` to the selection
at `(i, j)` (`transports_swapMirror`) when

* (`LetterSquareMirror`) it carries the reader of `a` at `i`, passed through `b`, on the input to the
  reader of `a` at `i` on the output, and
* (`CurrentSquareMirror`) it carries the reader of `b` at `j` on the input to the reader of `c` at `j`,
  passed through `a`, on the output.

The output selected word is `swapSelMirror` (`swapSelMirror_letters`, `posOf_swapSelMirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}
/-- **The reader square of the passed letter** (Lemma 14.34): the map carries the reader of `a` at `i`,
passed through `b`, on its input word `b a` to the reader of `a` at `i` on its output word `a c`. -/
def LetterSquareMirror (laws : R.Laws) {a b c : Fin R.letters}
    (U : Matrix (R.Reg × WordIdx R.letterDim [a, c]) (R.Reg × WordIdx R.letterDim [b, a]) L.K) : Prop :=
  ∀ i : ℕ, U * passOn (R.refPassage laws b) (firstOn (R.readerAt a i) Unit) =
    firstOn (R.readerAt a i) (WordIdx R.letterDim [c]) * U


/-- The selection at a two-letter word, in closed form. -/
theorem selAt_pair (laws : R.Laws) (a b : Fin R.letters) (p : ℕ → ℕ) :
    R.selAt laws [a, b] p = firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim [b]) *
      passOn (R.refPassage laws a) (firstOn (R.readerAt b (p 1)) Unit) := by
  change firstOn _ _ * passOn _ (R.selAt laws [b] fun k => p (k + 1)) = _
  rw [selAt_single]

/-- The two orders of the selections of a two-letter word agree. -/
theorem selAt_pair_comm (laws : R.Laws) (a b : Fin R.letters) (i j : ℕ) :
    firstOn (R.readerAt a i) (WordIdx R.letterDim [b]) *
      passOn (R.refPassage laws a) (firstOn (R.readerAt b j) Unit) =
    passOn (R.refPassage laws a) (firstOn (R.readerAt b j) Unit) *
      firstOn (R.readerAt a i) (WordIdx R.letterDim [b]) := by
  have hS := fun x => R.selAt_leftLinear laws [b] (fun _ => j) x
  simp only [selAt_single] at hS
  exact R.firstOn_passOn_comm _ (R.readerAt_rightLin laws a _) hS

/-- **The output selected word of a rail passage**: on a selected word of two letters, the passed
letter keeps its position and moves to the first slot, the rail position moves to the output letter
`c`; the empty word elsewhere. -/
def swapSelMirror (c : Fin R.letters) : SelWord R → SelWord R
  | [s₀, s₁] => if h : s₀.2.val < R.readerCount c then [s₁, ⟨c, ⟨s₀.2.val, h⟩⟩] else []
  | _ => []

/-- The letters of the mirrored swap selection are `a` and `c`. -/
theorem swapSelMirror_letters {a b c : Fin R.letters} (hcount : R.readerCount c = R.readerCount b)
    (su : SelWord R) (hsu : su.letters = [b, a]) : (swapSelMirror c su).letters = [a, c] := by
  match su, hsu with
  | [s₀, s₁], hsu =>
    simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
    have h : s₀.2.val < R.readerCount c := by
      rw [hcount, ← hsu.1]; exact s₀.2.isLt
    simp [swapSelMirror, h, hsu.2]

/-- The positions of the mirrored swap selection exchange the positions of the selection. -/
theorem posOf_swapSelMirror {a b c : Fin R.letters} (hcount : R.readerCount c = R.readerCount b)
    (su : SelWord R) (hsu : su.letters = [b, a]) :
    R.posOf (swapSelMirror c su) 0 = R.posOf su 1 ∧ R.posOf (swapSelMirror c su) 1 = R.posOf su 0 := by
  match su, hsu with
  | [s₀, s₁], hsu =>
    simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
    have h : s₀.2.val < R.readerCount c := by
      rw [hcount, ← hsu.1]; exact s₀.2.isLt
    simp [swapSelMirror, h, RecordDatum.posOf]

end SymPlGH.Record.Direct
