module

public import SymPlGH.Problem.BlackLeaf.BlackLeafStackWord
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripPackets

/-!
# Carry the original numbered tip through its counted first stack

The old tip word, the original strip registry and the result
share one addressed array. Extending the array leaves every typed
seam pair of the selected first control in its original carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

namespace ProjectedHostCornerContext

end ProjectedHostCornerContext

local notation "tape" => NativeSourceOneSegment.tape L V letter
local notation "mark" step => Prod.fst (blackBigonProjectedMarksProgram.run step)
local notation "control" step => nativeFringeControl L V (Prod.fst (mark step))

end SymPlGH.Record
