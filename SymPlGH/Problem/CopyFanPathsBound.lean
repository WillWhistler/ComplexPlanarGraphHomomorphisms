module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldPaths
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterPaths

/-!
# Bound both path banks by their emitted strip registry

Decoder legs append the bend. Live corners insert the mate in the
specified order. Every address read from either path already
belongs to the enlarged strip registry at the end of that visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner

/-- Every strip address read from the named path bank has an
entry in the registry of the same frame. -/
def DecoderStripPaths.StripsBelow (paths : DecoderStripPaths) (limit : ℕ) : Prop :=
  ∀ name i, i ∈ paths.read name → i < limit

/-- A bound on the strip addresses of path banks is monotone in the bound. -/
theorem DecoderStripPaths.StripsBelow.mono {paths : DecoderStripPaths} {a b : ℕ}
    (old : paths.StripsBelow a) (grows : a ≤ b) : paths.StripsBelow b :=
  fun name i member => (old name i member).trans_le grows

attribute [local irreducible] physicalCopyFanReplayProgram decoderFanStripReplayProgram
  blackBigonFanOuterPathsProgram

end SymPlGH.Record
