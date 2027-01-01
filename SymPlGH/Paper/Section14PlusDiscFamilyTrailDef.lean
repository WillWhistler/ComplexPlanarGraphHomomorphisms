module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramLocal

/-! Retain both children of each split along the readout chain. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev trailBits : BitEncoding (List (ℕ × ℕ)) := listBitEncoding (prodBitEncoding NB NB)

def readTrail (ws : WordProgram) : ℕ → ℕ → Option (ℕ × List (ℕ × ℕ))
  | 0, p => some (p, [])
  | d + 1, p => (readoutSplit ws p).bind fun xz =>
      (readTrail ws d xz.2).map fun y => (y.1, xz :: y.2)


end SymPlGH.Paper.Section14Record
