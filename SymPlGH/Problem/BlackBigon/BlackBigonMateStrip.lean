module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanValue
public import SymPlGH.Problem.SavedHostSignedNativeWord
public import SymPlGH.Problem.Native.NativeHostFringeStripWords
/-!
# Read a live marked arm on the genuine mate of its old strip

The archived word uses the genuine signed dual at its original
address. Reversing its two old coordinates yields exactly the
reverse COPY block at the new retained colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.NativeArchivedHostStrip

open Matrix SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (strip : NativeArchivedHostStrip words letters sources one)

/-- Keep one old packet and use its actual signed mate for a
retained host arm. The old output becomes the mate's input. -/
def mateVisit (u v : strip.Carrier) : NativeArchivedHostStrip (words.push (.dual strip.wordAddress)) letters sources
    one where
  wordAddress := Fin.last n
  count := strip.count
  shores := strip.shores ∘ Fin.rev
  currents := fun i => -strip.currents i.rev
  Carrier := strip.Carrier
  packet := strip.packet.dual
  source := u
  target := v
  cutRead := by
    change strip.sourceOneSegment.dual.cutPorts = readCut letters
        ((words.push (.dual strip.wordAddress)).read (Fin.last n))
    rw [NativeSourceOneSegment.cutPorts_dual,sourceSegment_ports,WordDag.read_push_last,WordNode.read,readCut_dual]

variable [Nonempty I]

end SymPlGH.Record.NativeArchivedHostStrip
