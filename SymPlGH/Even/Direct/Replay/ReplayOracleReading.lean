module

public import SymPlGH.Even.Direct.Replay.ReplayOracleInst
public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal

/-!
# The reading of the decorated words at an assignment

See Lemmas 14.34 and 14.37. The decorated letters are read with the letters of the compressed expansion, the
start of every strand at its slot read on the letter (`startReading`), and the decorations at the values of their
group words. When a letter and its dual have one sort, a dual letter has the slot of its letter under every
member (`startReading_dual`), so the read cups and read caps of the elimination are diagonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The reading of the decorated words**: the letters of the expansion, the start of every strand at its slot
`startNat` taken in the slots of the letter, and the values of the decorations. -/
def startReading (X : CompressedExpansion R.signature) (hpos : ∀ a, 0 < R.readerCount a) (startNat : ℕ × ℕ → ℕ)
    (decoVal : ℕ → R.Perms) : DecoReading R where
  lo := X.letterOf
  start lab a := ⟨startNat lab % R.readerCount a, Nat.mod_lt _ (hpos a)⟩
  decoVal := decoVal

end SymPlGH.Record.Direct
