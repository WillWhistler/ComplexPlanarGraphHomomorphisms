module

public import SymPlGH.Problem.SavedHostNativeOperator
public import SymPlGH.Problem.Native.NativeStripProjectorSlide
public import SymPlGH.Problem.Native.NativeHostCornerMoves
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
public import SymPlGH.Core.Checkerboard.CheckerboardHostFringeInterchange
/-!
# The saved host coefficient has the corner law on its one word

The products use the successive passage of their actual child
words. The saved strip's mate and forward passage close over the
same old input and output on the ordered native carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.SavedHostTree

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry
open scoped Matrix

private abbrev cornerLaw {C X : Type} [Fintype C] [Fintype X]
    (P : C → Matrix C C ℂ) (F : X → Matrix C C ℂ) (pass : Matrix (X × C) (C × X) ℂ) :=
  ∀ i x, P i * F x = ∑ j, ∑ y, passageBlock pass j i y x • (F y * P j)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "H" => PlacedCheckerboardSource.matrix (sources one)

private abbrev packetAt (tree : SavedHostTree) :=
  tree.nativePassageWord L V directory (fun f => (fringe f).entry.sourceOneSegment)

local notation "packet" => packetAt L V directory fringe
local notation "valOf" => nativeWordValue L V directory fringe

private theorem empty_corner (side : Bool) (hints : List Unit) :
    cornerLaw (nativeBareCorner H side) (valOf (.leaf none hints))
      ((packet (.leaf none hints)).shoreOperator side) := by
  intro i x
  change Unit at x
  cases x
  have exactEntry (j : I) :
      ((packet (.leaf none hints)).shoreOperator side) ((),j) (i,()) =
        if i = j then 1 else 0 := by
    have read :
        ((packet (.leaf none hints)).shoreOperator side) ((),j) (i,()) =
          star ((1 : Matrix I I ℂ) i j) := by
      cases side <;> rfl
    rw [read,Matrix.one_apply]
    split <;> simp
  change nativeBareCorner H side i * 1 = ∑ j, ∑ y : Unit,
    ((packet (.leaf none hints)).shoreOperator side) (y,j) (i,()) •
      ((1 : Matrix I I ℂ) * nativeBareCorner H side j)
  simp only [Matrix.mul_one,Matrix.one_mul,Fintype.sum_unique,exactEntry,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end SymPlGH.Record.SavedHostTree
