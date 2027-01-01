module

public import SymPlGH.Problem.Native.NativeSignedHostStripRead
public import SymPlGH.Core.Native.NativeFringeReplayWordProgram

/-!
# Read each curried fringe on the actual saved strip word

The same saved address supplies the old packet, its dual and the
two original old ends. The new pure fringe keeps its own shore
and the directed old input order used by the fringe replay tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringePlacement SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- A host fringe at a position. -/
structure NativeHostFringeAt {side : Bool}
    (host : CheckerboardEncoderControl R side (if side then rc else lc) embed) where
  entry : NativeFringeEntry sources one host
  input : entry.Index

namespace NativeHostFringeAt

variable {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}

/-- The fixed old input reads directly in the regular shore
embedding of its paid decoder. -/
def hostFactor (F : NativeHostFringeAt (sources := sources) (one := one) host) : Matrix I I ℂ :=
  hostRegularVector (checkerboardRegularHost (sources one).matrix side) (F.entry.placement.decoder.col F.input)

/-- Curry a strip onto the actual decoder with its original old
index and both ends of the same saved strip. -/
def throughStrip (F : NativeHostFringeAt (sources := sources) (one := one) host)
    (strip : NativeArchivedHostStrip words letters sources one) :
    NativeHostFringeAt (sources := sources) (one := one) host := by
  cases side
  · let entry := ofPlacement (leftAfter host V F.entry.placement strip.packet)
    exact ⟨entry,(strip.target,(F.input,strip.source))⟩
  · let entry := ofPlacement (rightAfter L host F.entry.placement strip.packet)
    exact ⟨entry,(strip.target,(F.input,strip.source))⟩

/-- Successive measured strips are read from the old decoder
outward, retaining their two actual ends at every step. -/
def throughStrips (F : NativeHostFringeAt (sources := sources) (one := one) host)
    (strips : List (NativeArchivedHostStrip words letters sources one)) :
    NativeHostFringeAt (sources := sources) (one := one) host :=
  strips.foldl (throughStrip L V) F

end NativeHostFringeAt
end SymPlGH.Record
