module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry
public import SymPlGH.Problem.ArchivedHostStripPackets

/-!
# Native packets at the aliases of both endpoint controls

An alias retains its original word address and complete source-one
packet. The two new end coordinates select a different slice of that
packet. The second split may take an alias of the first as its source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

local notation "Tape" => NativeSourceOneSegment.tape L V letter words

end SymPlGH.Record
