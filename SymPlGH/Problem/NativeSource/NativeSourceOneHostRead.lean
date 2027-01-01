module

public import SymPlGH.Problem.Source.SourceOneHostRegular

/-!
# The regular archive reader of an actual source-one packet

The packet already carries the two original occupied passages and
their common source cube. Reading its whole host on the original
matrix chart determines the product and both regular actions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open Matrix SymPlGH.CopyPartition SymPlGH.Record
open scoped Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {left right : I ↪ Fin l ⊕ Fin r} {S : Type} {a : S}
  {sources : S → PlacedCheckerboardSource (P := P) (I := I) R false true left right emb}
  {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}

variable (packet : NativeMarkedSourcePacket sources a a word currents X)

/-- The stored whole host passage yields the regular product
reader directly from the packet's own cube and projectors. -/
def regularHostProduct
    (Γ : Matrix (X × (I × I)) ((I × I) × X) ℂ)
    (chart : MatrixPassNatural (successiveCablePassage packet.left.operator packet.right.operator) Γ
      (checkerboardHostLR (sources a).matrix)) :
    RegularHostProductPassage (K := ℂ) (fun side => hostRegularVector (checkerboardRegularHost (sources a).matrix side))
        X :=
  nativeRegularHostProductPassage Γ
    (sourceOneHostUnit_natural (sources a).hadamard packet.left.blocks packet.right.blocks Γ chart)
    (sourceOneHostProduct_natural (sources a).hadamard packet.left.operator packet.right.operator packet.cube
      (shoreCopyProduct_natural packet.left.blocks) (shoreCopyProduct_natural packet.right.blocks) Γ chart
      ((Fintype.card I : ℂ) • (checkerboardHostLR (sources a).matrix)ᴴ)
          (sourceOneHostChart_rightInverse (sources a).hadamard))
    (checkerboardRegularHost (sources a).matrix) (fun side =>
        if side then packet.right.operator else packet.left.operator)
    (sourceOneHostRegular_natural (sources a).hadamard packet.left.blocks packet.right.blocks Γ chart)

/-- The source-one whole passage applies the original two shore
passes to the same old carrier in their row-column chart. -/
def sourceOneHostMatrix : Matrix (X × (I × I)) ((I × I) × X) ℂ :=
  (((1 : Matrix X X ℂ) ⊗ₖ checkerboardHostLR (sources a).matrix) *
    successiveCablePassage packet.left.operator packet.right.operator) *
      (((Fintype.card I : ℂ) • (checkerboardHostLR (sources a).matrix)ᴴ) ⊗ₖ (1 : Matrix X X ℂ))

/-- The successive cable passage of the two operators of the packet carries its source-one host
    matrix to the checkerboard host matrix of the source. -/
theorem sourceOneHostMatrix_chart :
    MatrixPassNatural (successiveCablePassage packet.left.operator packet.right.operator)
      packet.sourceOneHostMatrix (checkerboardHostLR (sources a).matrix) := by
  have reverse : ((Fintype.card I : ℂ) • (checkerboardHostLR (sources a).matrix)ᴴ) * checkerboardHostLR (sources
      a).matrix = 1 :=
    mul_eq_one_comm.mp (sourceOneHostChart_rightInverse (sources a).hadamard)
  unfold MatrixPassNatural sourceOneHostMatrix
  rw [Matrix.mul_assoc (_ * _),← Matrix.mul_kronecker_mul,reverse,Matrix.mul_one,
    Matrix.one_kronecker_one,Matrix.mul_one]

/-- The archive reads the whole passage of this packet. The
two shore responses keep the original occupied packet chart. -/
def sourceOneArchiveRead :
    RegularHostProductPassage (K := ℂ) (fun side => hostRegularVector (checkerboardRegularHost (sources a).matrix side))
        X :=
  packet.regularHostProduct packet.sourceOneHostMatrix packet.sourceOneHostMatrix_chart

end SymPlGH.TwoSorted.NativeMarkedSourcePacket
