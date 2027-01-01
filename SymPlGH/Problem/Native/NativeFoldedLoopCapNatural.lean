module

public import SymPlGH.Problem.Native.NativeFoldedLoopCapAtAddress
public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# The carrier square of the paid cap at the folded loop

The two retained passages keep their original order. The genuine cap
supplies the middle evaluation square, and the original Cat address
reads precisely the product of the surviving passage blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition.MatrixPassNatural

open SymPlGH.TwoSorted.NativePacketCut.PaidMap
open scoped Matrix Kronecker

variable {H X Y Z W : Type} [Fintype H] [DecidableEq H]
  [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [Fintype W] [DecidableEq W]

/-- The cap's original naturality square extends past the two
unchanged exterior words. Reassociation leaves their order intact. -/
theorem adjacentCap
    (front : Matrix (H × X) (X × H) ℂ) (first : Matrix (H × Y) (Y × H) ℂ)
    (last : Matrix (H × Z) (Z × H) ℂ) (back : Matrix (H × W) (W × H) ℂ)
    {g : Matrix Unit (Y × Z) ℂ}
    (close : MatrixPassNatural (successiveCablePassage first last) unitCarrierPassage g) :
    MatrixPassNatural
      (successiveCablePassage front (successiveCablePassage first (successiveCablePassage last back)))
      (successiveCablePassage front back) (adjacentCapMatrix g) := by
  let source := (Equiv.prodAssoc Y Z W).symm
  let target := (Equiv.uniqueProd W Unit).symm
  have before : reindexMatrixPassage source (successiveCablePassage (successiveCablePassage first last) back) =
      successiveCablePassage first (successiveCablePassage last back) := by
    ext ⟨i,y,z,w⟩ ⟨⟨a,b,c⟩,j⟩
    change ((passageBlock first y a * passageBlock last z b) * passageBlock back w c) i j =
      (passageBlock first y a * (passageBlock last z b * passageBlock back w c)) i j
    rw [Matrix.mul_assoc]
  have after : reindexMatrixPassage target (successiveCablePassage unitCarrierPassage back) = back := by
    ext ⟨i,w⟩ ⟨c,j⟩
    change ((1 : Matrix H H ℂ) * passageBlock back w c) i j = back (i,w) (c,j)
    rw [Matrix.one_mul]
    rfl
  have inner := (close.kronecker (one back)).reindex source target
  rw [before,after] at inner
  exact (one front).kronecker inner

end SymPlGH.CopyPartition.MatrixPassNatural

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.NativePacketCut.PaidMap
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

end SymPlGH.TwoSorted.NativeSourceOneSegment
