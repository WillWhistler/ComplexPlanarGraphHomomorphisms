module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepTests
public import SymPlGH.Evaluation.Odd.Record.EntriesProgram

/-!
# The program of the cap test in the fibre

See Section 15.

The cap test in the fibre (`KeepFibre`) is decided by one program on the step, the token word and the kinds of the
record expression and the legs (`keepCore`, `keepCore_iff`): the number of caps and the length of the prefix of the
next depth from the token word (`keepPre`), the codes of the labels of the test from the legs, the root label and the
node of the cap, the pair of the tree state and the caps printed from the token word and the codes, the cap of the
step on the pieces of its inputs, and the zero test of the partial overlap of the tree state against the first caps.
At the member of the entry calculation the densities of the trees at the block indices and the fit of the keyed cap
blocks make every printed pair valid, the zero test reads the coordinates of the blocks of the printed pair, decided at
the legs where those blocks lie in a set of diagram blocks whenever the root and the node of the cap carry the label
`1` and the cap does not vanish on its pieces (`TestBlocksIn`; Theorem 15.20 and Lemma 15.23: the blocks are read as
marginals of the nonzero densities), and the program reads the step and the context of the compiled expression
(`exists_keepFibreProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators
open RecordDatum

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TLP" => prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (listBitEncoding natBitEncoding)

/-- **The length of the prefix of the next depth** from the token word and the number of labels: the labels less the
six labels of each cap after the step. -/
def keepPre (toks : List ExprToken) (n j : ℕ) : ℕ := n - 6 * (capStepsTokProgram.run toks - (j + 1))

/-- The prefix of the cap test. -/
theorem keepPre_eq {L : ExactFieldPresentation} (R : RecordDatum L) {w : List (Fin R.letters)}
    (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c) {j : ℕ} (hj : j < R.capCount c) :
    keepPre (Expr.comp m c).tokens (Expr.arity (Expr.comp m c)) j = R.capPre (Expr.comp m c) (j + 1) := by
  rw [keepPre, capStepsTokProgram_run R m hc, R.capPre_eq m hc (show j + 1 ≤ R.capCount c by omega)]

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

local notation "KF" => finBitEncoding (R.letters + 1)
local notation "KB" => listBitEncoding (finBitEncoding (R.letters + 1))
local notation "RowQ" => listBitEncoding (finBitEncoding q)
local notation "RowD" => listBitEncoding (finBitEncoding d)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "BLB" => listBitEncoding (prodBitEncoding (finBitEncoding V.blockCount) (listBitEncoding natBitEncoding))
local notation "RBP" => prodBitEncoding (listBitEncoding (finBitEncoding V.pieces)) (prodBitEncoding BLB BLB)

variable {V code CL}

/-- **The member code reached along a word is the code of the member reached**, and the code `M` outside the members
where the transport is not defined. -/
theorem memFold_trm (Fam : VerFamily V.toLetters) (hstep : Fam.Stepwise) {M : ℕ} (eι : Fam.ι ≃ Fin M) :
    ∀ (i : Fam.ι) (W : List (Fin V.pieces)),
      memFold Fam eι (eι i).val (W.map Fin.val) = ((Fam.trm i W).map fun j => (eι j).val).getD M
  | i, [] => by
      obtain ⟨step, h⟩ := hstep
      rw [(h i).1]
      rfl
  | i, a :: W => by
      have hout : ∀ w : List ℕ, memFold Fam eι M w = M := by
        intro w
        induction w with
        | nil => rfl
        | cons b w ih =>
          rw [memFold_cons]
          have hM : stepCode Fam eι M b = M := by
            unfold stepCode
            exact dite_eq_right fun h => absurd h.1 (lt_irrefl M)
          rw [hM]
          exact ih
      rw [List.map_cons, memFold_cons, stepCode_code, show a :: W = [a] ++ W from rfl,
        VerFamily.trm_append hstep i [a] W]
      cases Fam.trm i [a] with
      | none => exact hout _
      | some k => exact memFold_trm Fam hstep eι k W

end VerificationData

local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "KEB" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding (optionBitEncoding natBitEncoding)))

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
  {d : ℕ} {code : R.Perms ↪ Fin d}

end VerificationData

/-! ### The cap test at the member of the entry calculation -/

section Programs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

end Programs

end SymPlGH.Evaluation.Odd.Record
