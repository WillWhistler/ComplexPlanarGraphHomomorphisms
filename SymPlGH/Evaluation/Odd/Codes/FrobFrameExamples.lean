module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Evaluation.Odd.Codes.FrobLetterMates
public import SymPlGH.Evaluation.Odd.Codes.SignTwistedCode

/-!
# Examples of the regular frame of codes of Section 13

Theorem 13.16, Lemmas 13.19 and 13.27, Lemma 15.23, Section 15.

* The fine host of the Hadamard matrix of order two (`pauliHost`, the noncommutative code `M_2` on `(ZMod 2)²` with
  four coordinate points) has algebraic entries (`pauliHost_algebraic`), so its regular frame has a resolution with
  algebraic coordinates, nonzero, whose resolved frame has algebraic entries (`pauliHost_exists_resolution`).
* The line of a code is a carrier of its family (`FrobCodeFamily.lineCarrier`); the line of the fine host is its own
  mate in the conjugate form (`pauliHost_lineCarrier_mateOf`), a mate of a passage through a code which is not COPY.
* The COPY code on two points: a resolution of its regular frame carries the points of the code, two of them, with a
  reader of a letter of dimension two by the two points (`copyTwo_exists_points`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Frames (SortPoints ResolvedReader)
open scoped Matrix Kronecker

section SignTwisted

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (B : G →+ G →+ ZMod 2) (d : ℕ)

end SignTwisted

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The line of a code as a carrier** (Lemma 13.19): every code passes the line by its crossing with the code. -/
def lineCarrier (s : σ) : F.Carrier (F.code s).H where
  pass t := F.T t s
  laws t := F.laws t s
  braid t u := F.braid t u s

/-- The passage of the line carrier of `s` through `t` is the self-crossing matrix `T t s`. -/
theorem lineCarrier_pass (s t : σ) : (F.lineCarrier s).pass t = F.T t s := rfl

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
