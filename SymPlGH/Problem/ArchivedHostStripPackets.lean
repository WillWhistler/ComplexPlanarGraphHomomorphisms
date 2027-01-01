module

public import SymPlGH.Problem.NativeSource.NativeSourceOneArchiveCut
public import SymPlGH.Problem.Native.NativeCurriedHostRoster
public import SymPlGH.Problem.Native.NativeFringePacketReplay

/-!
# Whole source packets at an archived strip address

The two occupied coordinate selections belong to the same old
packet. Currying its actual passage inserts the dual strip, the
old decoder word and then the strip, in the written order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {n : ℕ} {words : WordDag ℕ n} {ports : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- Keep the entire old strip word, including its original two
paid shores. Its selected input and output remain in the strip. -/
def NativeArchivedHostStrip.sourceOneSegment (strip : NativeArchivedHostStrip words ports sources one) :
    NativeSourceOneSegment sources one :=
  ⟨⟨one,one,strip.count,strip.shores,strip.currents,strip.Carrier,strip.packet⟩,rfl,rfl⟩

end SymPlGH.Record
