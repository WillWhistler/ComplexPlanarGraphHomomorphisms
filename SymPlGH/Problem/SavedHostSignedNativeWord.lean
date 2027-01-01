module

public import SymPlGH.Problem.SavedHostSignedWord
public import SymPlGH.Problem.ArchivedHostStripPackets

/-!
# The saved host word reads its original native packets

At a unary node both uses of the old strip come from the same
occupied packet and its genuine dual. The saved contour retains
the packet's original source, target, and word address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}

namespace NativeArchivedHostStrip

omit [Nonempty I] in
/-- The cut ports of an archived strip's segment are read from the word at its address. -/
theorem sourceSegment_ports (old : NativeArchivedHostStrip words letters sources one) :
    old.sourceOneSegment.cutPorts = readCut letters (words.read old.wordAddress) := old.cutRead

end NativeArchivedHostStrip

variable (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (strip : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : ArchivedHostFringe → NativeSourceOneSegment sources one)

namespace SavedHostWordPiece

/-- Interpret the printed address in its displayed orientation.
The two orientations of a saved strip refer to one placed packet. -/
def placedSegment (piece : SavedHostWordPiece) : NativeSourceOneSegment sources one :=
  let old := piece.1.elim fringe (NativeArchivedHostStrip.sourceOneSegment ∘ strip)
  if piece.2 then old.dual else old

omit [Nonempty I] in
/-- A fringe piece is the fringe segment. -/
@[simp] theorem placedSegment_fringe (f : ArchivedHostFringe) :
    placedSegment strip fringe (.inl f,false) = fringe f := rfl

omit [Nonempty I] in
/-- A strip piece is the strip segment. -/
@[simp] theorem placedSegment_strip (address : ℕ) :
    placedSegment strip fringe (.inr address,false) = (strip address).sourceOneSegment := rfl

omit [Nonempty I] in
/-- A reversed strip piece is the dual strip segment. -/
@[simp] theorem placedSegment_strip_dual (address : ℕ) :
    placedSegment strip fringe (.inr address,true) = (strip address).sourceOneSegment.dual := rfl

end SavedHostWordPiece

namespace SavedHostTree

/-- The whole signed contour of the original saved tree uses its
literal product seams. A saved strip brackets its complete child
with the dual and forward packets of the same original word. -/
def nativePassageWord : SavedHostTree → NativeSourceOneSegment sources one
  | .leaf none _ => NativeSourceOneSegment.empty L V one
  | .leaf (some old) _ => fringe old
  | .unary address _ child =>
    let read := (strip address).sourceOneSegment
    read.dual.cat L V ((nativePassageWord child).cat L V read)
  | .binary _ _ left right => (nativePassageWord left).cat L V (nativePassageWord right)

end SavedHostTree

end SymPlGH.Record
