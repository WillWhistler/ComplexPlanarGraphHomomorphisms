module

public import SymPlGH.Problem.Native.NativeOccupiedPairCoherence
public import SymPlGH.Problem.Native.NativeOccupiedRebracket
public import SymPlGH.Problem.White.WhiteBigonSelectedNativeCaps
public import SymPlGH.Problem.NativeSource.NativeSourceOneArchiveCut

/-!
# The occupied chart of an original concatenated bank

First use the measured ordered product of the two child charts.
Then read their grouped packet on the specified shore and
current row, with the same basis coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH SymPlGH.PhysicalPassage CategoryTheory MonoidalCategory

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {v : Fin m → Bool} {q : Fin m → R.PortCurrent}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)

/-- Both probe strands read the physical crossing of the
same marked packet in its chosen brackets. -/
abbrev OrderedWord.bankRead (W : OrderedWord u) (A : NativeMarkedSourcePacket sources one one u p X) :
    Passages (checkerboardHosts L Q) (W.chartedPacket A).1 :=
  bankPassages L Q W.marks (W.packet A)

end SymPlGH.TwoSorted.NativeOccupiedCut

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH SymPlGH.NativeOwner SymPlGH.PhysicalPassage CategoryTheory MonoidalCategory SymPlGH.TwoSorted.NativeOccupiedCut
open SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)

/-- Place the original source-one segment at its two recorded
base labels, without changing the packet. -/
def basedPacket (A : NativeSourceOneSegment sources one) :
    NativeMarkedSourcePacket sources one one A.val.word A.val.currents A.val.Index := by
  have saved := A.val.packet
  rw [A.property.1,A.property.2] at saved
  exact saved

/-- The occupied chart of one exact source-one segment. -/
abbrev bankChart (A : NativeSourceOneSegment sources one) :
    Σ C : NativeOccupiedCut.Category R embed, Chart R embed C A.val.Index :=
  (OrderedWord.fromShoreVector A.val.word).chartedPacket A.basedPacket

/-- The matching inverse passages, read on the very same chart. -/
abbrev bankRead (A : NativeSourceOneSegment sources one) :
    Passages (checkerboardHosts L Q) A.bankChart.1 :=
  OrderedWord.bankRead L Q (OrderedWord.fromShoreVector A.val.word) A.basedPacket

variable {n : ℕ} (letter : ℕ → NativeSourceOneSegment sources one) (words : WordDag ℕ n)

end SymPlGH.TwoSorted.NativeSourceOneSegment
