module

public import SymPlGH.Problem.RecursiveHostArchive
public import SymPlGH.Problem.NativeSource.NativeSourceOneHostRead
public import SymPlGH.Problem.Native.NativeFringeCutWord

/-!
# One saved strip reads its original signed word

The strip uses the occupied source-one packet of its original
cut. Its word handle reads the very same shores and currents.
The two regular host actions are derived from that packet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}

/-- The literal strip itself has one whole old packet word, and
one input and output on that carrier at a fixed closed read. -/
structure NativeArchivedHostStrip {n : ℕ} (words : WordDag ℕ n) (letters : ℕ → PortRow R)
    (sources : S → PlacedCheckerboardSource R false true lc rc embed) (one : S) where
  wordAddress : Fin n
  count : ℕ
  shores : Fin count → Bool
  currents : Fin count → R.PortCurrent
  Carrier : Type
  [finiteCarrier : Fintype Carrier]
  [equalCarrier : DecidableEq Carrier]
  packet : NativeMarkedSourcePacket sources one one shores currents Carrier
  source : Carrier
  target : Carrier
  cutRead : List.ofFn (fun i => (shores i,currents i)) = readCut letters (words.read wordAddress)

attribute [instance] NativeArchivedHostStrip.finiteCarrier NativeArchivedHostStrip.equalCarrier

namespace NativeArchivedHostStrip

variable {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}

/-- The physical word and its two actual shore payments
determine the host passage at the recorded old coordinates. -/
def archiveStrip (strip : NativeArchivedHostStrip words letters sources one) :
    ArchivedHostStrip (K := ℂ)
      (fun side => hostRegularVector (checkerboardRegularHost (sources one).matrix side)) where
  Carrier := strip.Carrier
  finite := strip.finiteCarrier
  equal := strip.equalCarrier
  crossing := strip.packet.sourceOneArchiveRead
  output := strip.target
  input := strip.source

end NativeArchivedHostStrip

variable {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}

end SymPlGH.Record
