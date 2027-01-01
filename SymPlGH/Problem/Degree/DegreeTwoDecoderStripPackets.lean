module

public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripLayout
public import SymPlGH.Problem.Native.NativeHostFringeStripWords
public import SymPlGH.Problem.NativeSource.NativeSourceOneArchiveCut

/-!
# Attach the paid middle packet at the true decoder visits

One choice of coordinates runs through the whole marked COPY fan.
Each decoder strip reads the two adjacent coordinates of that
same old wire, leaving the other decoder paths and old strip
records available under their original addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

/-- Extending the word table retains the typed strip at its old
address, with the same two occupied coordinates. -/
def NativeArchivedHostStrip.extendWordTable {n : ℕ} {d : WordDag ℕ n}
    {letters : ℕ → PortRow R} (strip : NativeArchivedHostStrip d letters sources one)
    (ext : WordDag.Extension d) : NativeArchivedHostStrip ext.dag letters sources one where
  wordAddress := strip.wordAddress.castLE ext.grows
  count := strip.count
  shores := strip.shores
  currents := strip.currents
  Carrier := strip.Carrier
  packet := strip.packet
  source := strip.source
  target := strip.target
  cutRead := by rw [ext.keeps]; exact strip.cutRead

omit [Nonempty I] in
/-- Extending the word table of a strip keeps its word address. -/
theorem NativeArchivedHostStrip.extendWordTable_address {n : ℕ} {d : WordDag ℕ n}
    {letters : ℕ → PortRow R} (strip : NativeArchivedHostStrip d letters sources one)
    (ext : WordDag.Extension d) : (strip.extendWordTable ext).wordAddress.val = strip.wordAddress.val := rfl

attribute [local irreducible] degreeTwoDecoderStripReplayProgram degreeTwoDecoderFanProgram
    degreeTwoDecoratedVisitsProgram
  NativeSourceOneSegment.tape

end SymPlGH.Record
