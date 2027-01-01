module

public import SymPlGH.Problem.Native.NativeProjectedDegreeTwoFringe
public import SymPlGH.Problem.Degree.DegreeTwoProjectedHostReads

/-!
# Degree-two move on an inverse face word

The following original flag heads the projected interval. It
keeps its COPY colour while the incoming flag at the end moves
backwards through the entire curried middle. The surrounding
paid host remains at its original coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.NativeHostStripPath
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "H" => PlacedCheckerboardSource.matrix (sources one)
local notation "strips" => fun address => NativeArchivedHostStrip.archiveStrip (directory address)

variable (colour : LiveHostProjectorMark → I)

local notation "Eval" => LayeredHostProduct.value strips ProjectedHostLeaf.shore
  (projectedHostLeafRead (SavedHostTree.originalRead L V fringe) colour)

end SymPlGH.Record
