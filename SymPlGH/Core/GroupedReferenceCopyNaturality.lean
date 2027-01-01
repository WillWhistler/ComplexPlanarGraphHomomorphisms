module

public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.OpenReferenceCarrierWord

/-!
# The original grouped COPY passes the whole old carrier

The reordered copies use the mixed exchange itself. Naturality
of each marked exchange passes the continuation at the same
adjacent positions. Rebracketing leaves the order of all
original coordinates fixed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {A B C X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

local notation "Id[" T "]" => (1 : Matrix T T ℂ)

omit [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] in
/-- Group the two pairs of copies using their actual mixed
exchange in the centre of the four ordered intervals. -/
def groupedReferenceCopy (a : Matrix (A × A) A ℂ) (b : Matrix (B × B) B ℂ)
    (e : Matrix (B × A) (A × B) ℂ) : Matrix ((A × B) × (A × B)) (A × B) ℂ :=
  let middle := (Id[A] ⊗ₖ e).submatrix (Equiv.prodAssoc A B A) (Equiv.prodAssoc A A B)
  let whole := (middle ⊗ₖ Id[B]).submatrix
    (Equiv.prodAssoc (A × B) A B).symm (Equiv.prodAssoc (A × A) B B).symm
  whole * (a ⊗ₖ b)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [DecidableEq X] in
private theorem cable_reindex_assoc {U V W : Type*}
    (f : Matrix (X × U) (U × X) ℂ) (g : Matrix (X × V) (V × X) ℂ) (h : Matrix (X × W) (W × X) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc U V W)
      (successiveCablePassage f (successiveCablePassage g h)) =
    successiveCablePassage (successiveCablePassage f g) h := by
  ext ⟨x,⟨a,b⟩,c⟩ ⟨⟨⟨i,j⟩,k⟩,y⟩
  change (passageBlock f a i * (passageBlock g b j * passageBlock h c k)) x y =
    (passageBlock f a i * passageBlock g b j * passageBlock h c k) x y
  rw [Matrix.mul_assoc]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [DecidableEq X] in
private theorem cable_reindex_assoc_symm {U V W : Type*}
    (f : Matrix (X × U) (U × X) ℂ) (g : Matrix (X × V) (V × X) ℂ) (h : Matrix (X × W) (W × X) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc U V W).symm
      (successiveCablePassage (successiveCablePassage f g) h) =
    successiveCablePassage f (successiveCablePassage g h) := by
  ext ⟨x,a,b,c⟩ ⟨⟨i,j,k⟩,y⟩
  change (passageBlock f a i * passageBlock g b j * passageBlock h c k) x y =
    (passageBlock f a i * (passageBlock g b j * passageBlock h c k)) x y
  rw [Matrix.mul_assoc]

omit [Fintype C] [DecidableEq C] in
/-- The actual COPYs and the mixed exchange give the
naturality square of the grouped pair of reference words. -/
theorem groupedReferenceCopy_natural
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    {a : Matrix (A × A) A ℂ} {b : Matrix (B × B) B ℂ} {e : Matrix (B × A) (A × B) ℂ}
    (left : MatrixPassNatural f (successiveCablePassage f f) a)
    (right : MatrixPassNatural g (successiveCablePassage g g) b)
    (exchange : MatrixPassNatural (successiveCablePassage f g) (successiveCablePassage g f) e) :
    MatrixPassNatural (successiveCablePassage f g)
      (successiveCablePassage (successiveCablePassage f g) (successiveCablePassage f g))
      (groupedReferenceCopy a b e) := by
  have middle := ((MatrixPassNatural.one f).kronecker exchange).reindex
    (Equiv.prodAssoc A A B) (Equiv.prodAssoc A B A)
  rw [cable_reindex_assoc,cable_reindex_assoc] at middle
  have grouped := (middle.kronecker (MatrixPassNatural.one g)).reindex
    (Equiv.prodAssoc (A × A) B B).symm (Equiv.prodAssoc (A × B) A B).symm
  rw [cable_reindex_assoc_symm,cable_reindex_assoc_symm] at grouped
  exact grouped.mul (left.kronecker right)

end SymPlGH.CopyPartition
