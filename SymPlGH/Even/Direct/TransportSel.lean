module

public import SymPlGH.Evaluation.Odd.Record.SelectedNodes

/-!
# A transport keeps the selected positions of its travelling letter and of its current

Lemma 14.24 (the reader squares hold at each travelling
argument, bent for the reverse orientation. The incoming slot and its transported slot at exit act by
the same projection on the gate; for `β_(W,M)` the right action of `Q_s` is carried to
the right action of `Q_s` through the code passage of `Q_s`) and Lemma 14.34, so the selection on the travelling
argument is unchanged through the transport, letter by letter.

A map `U` from the opening of a word `x M` to that of `N x` (for a natural coupon `β`, `U = I ⊗ β`)
carries the selection at the positions `(i, j)` of its input word to the selection at `(j, i)` of its
output word (`transports_swap`) when

* (the travelling letter, `LetterSquare`) `U` carries the reader of `x` at `i` on the input to the
  reader of `x` at `i` passed through `N` on the output, and
* (the current, `CurrentSquare`) `U` carries the reader of `M` at `j`, passed through `x`, to the
  reader of `N` at `j` on the output.

The two conditions are the two reader squares of Lemma 14.24. The output selected word is `swapSel`: the
travelling letter keeps its position, the current position passes from `M` to `N`
(`swapSel_letters`, `posOf_swapSel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The transported readers of a one-letter word are the reader at its position. -/
theorem selAt_single (laws : R.Laws) (a : Fin R.letters) (r : ℕ → ℕ) :
    R.selAt laws [a] r = firstOn (R.readerAt a (r 0)) Unit := by
  change firstOn _ _ * passOn _ (1 : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) = _
  rw [passOn_one, Matrix.mul_one]

/-- **The reader square of the travelling letter** (Lemma 14.24): the map carries the reader of `a` at
`i` on its input word `a b` to the reader of `a` at `i`, passed through `c`, on its output word `c a`. -/
def LetterSquare (laws : R.Laws) {a b c : Fin R.letters}
    (U : Matrix (R.Reg × WordIdx R.letterDim [c, a]) (R.Reg × WordIdx R.letterDim [a, b]) L.K) : Prop :=
  ∀ i : ℕ, U * firstOn (R.readerAt a i) (WordIdx R.letterDim [b]) =
    passOn (R.refPassage laws c) (firstOn (R.readerAt a i) Unit) * U

/-- **The output selected word of a transport**: on a selected word of two letters, the current
position moves to the output letter `c` and the travelling letter keeps its position; the empty word
elsewhere. -/
def swapSel (c : Fin R.letters) : SelWord R → SelWord R
  | [s₀, s₁] => if h : s₁.2.val < R.readerCount c then [⟨c, ⟨s₁.2.val, h⟩⟩, s₀] else []
  | _ => []

/-- The letters of the swapped selection of a selection with letters `a` and `b` are `c` and `a`. -/
theorem swapSel_letters {a b c : Fin R.letters} (hcount : R.readerCount c = R.readerCount b)
    (su : SelWord R) (hsu : su.letters = [a, b]) : (swapSel c su).letters = [c, a] := by
  match su, hsu with
  | [s₀, s₁], hsu =>
    simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
    have h : s₁.2.val < R.readerCount c := by
      rw [hcount, ← hsu.2]; exact s₁.2.isLt
    simp [swapSel, h, hsu.1]

/-- The positions of the swapped selection are the positions of the selection, swapped. -/
theorem posOf_swapSel {a b c : Fin R.letters} (hcount : R.readerCount c = R.readerCount b)
    (su : SelWord R) (hsu : su.letters = [a, b]) :
    R.posOf (swapSel c su) 0 = R.posOf su 1 ∧ R.posOf (swapSel c su) 1 = R.posOf su 0 := by
  match su, hsu with
  | [s₀, s₁], hsu =>
    simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
    have h : s₁.2.val < R.readerCount c := by
      rw [hcount, ← hsu.2]; exact s₁.2.isLt
    simp [swapSel, h, RecordDatum.posOf]

end SymPlGH.Record.Direct
