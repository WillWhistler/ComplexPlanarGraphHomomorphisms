module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripProbeP

/-!
# The keyed handles of the local maps as programs

Lemma 14.37 (the transition tables: for every node of kind F, the value of its local multilinear map).

At a closure or local coupon the keyed handle of the probe evaluator (`localHK`) is a function of the label and the port
words of the coupon, the turn tuple of its oracle value and the twist (`localKey`, `localHK_table`). The turn tuple is
read off its first `KT + 1` slots when the reader slots of the listed entries are at most `KT` (`localKey_take`). On a
finite list of listed entries with port words of at most `KW` letters, the keys of bounded size are finitely many and
the handle is a fixed finite table read at the key of the frame (`locHPK`, `locHPK_run_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram Word DecoProgram portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The entry of a local map at its key -/

section Key

variable {d : ℕ} (ML : MultLines M hsize) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (X : CompressedExpansion R.signature) (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ)

/-- The entry of least weight among all entries: the entry at the keys without a listed entry. -/
def localNone : P.LEntry := choiceEntryW (P.plw wt) fun _ => True

variable {ML code hr X P wt}

variable (ws : WordProgram) (wp : CExpr R.signature → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel)

end Key

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run portBW)

/-! ## The program -/

section Program

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (PT : ProbeTables M hsize Λ val) (ML : MultLines M hsize) (code : R.Perms ↪ Fin d)
  (X : CompressedExpansion R.signature) (wt : Λ → ℕ) (KLE : List (ℕ × Word × Word)) (KT KW : ℕ)

local notation "XB" => linBits T LB Gl d
local notation "I" => LIn T Gl d

variable (d) in
/-- The encoding of the key of a local map. -/
abbrev locKeyBits : BitEncoding (ℕ × Word × Word × List (Fin d) × R.Perms) :=
  prodBitEncoding NB (prodBitEncoding RB (prodBitEncoding RB (prodBitEncoding (listBitEncoding (finBitEncoding d))
    permsBits)))

/-- **The keys of the local maps**: a listed entry, a turn tuple of at most `KT + 1` slots and a twist. -/
def locKeys : List (ℕ × Word × Word × List (Fin d) × R.Perms) :=
  KLE.flatMap fun e => (listsUpTo (List.finRange d) (KT + 1)).flatMap fun τ =>
    MemoKey.permsList.map fun h => (e.1, e.2.1, e.2.2, τ, h)

/-- **The key of the local map at the frame**: the label, the short port words, the first `KT + 1` turn slots of the
oracle value and the twist. -/
def locKeyProgram : Program I (ℕ × Word × Word × List (Fin d) × R.Perms) XB (locKeyBits (R := R) d) :=
  let τ : Program I (List (Fin d)) XB (listBitEncoding (finBitEncoding d)) :=
    (selTurnsProgram hr).comp (denPrefixProgram.comp ((((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout (orTP T LB Gl d)).fanout
      (constant _ (listBitEncoding NB) (List.range (KT + 1)))))
  (tNum T LB Gl d (tokP T LB Gl d)).fanout ((wGet T LB Gl (portP T LB Gl KW false)).fanout
    ((wGet T LB Gl (portP T LB Gl KW true)).fanout (τ.fanout (lH T LB Gl d))))

end Program

end EvenProg

end SymPlGH.Evaluation.Odd.Record
