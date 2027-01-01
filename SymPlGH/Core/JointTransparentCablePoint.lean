module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.Matrix.MatrixColumnTensor

/-!
# Transparency of joint code points

A passage that carries a point unchanged acts by its scalar
coordinates in each output block. Across two successive
code factors these block sums multiply, giving the same
transparency for the tensor of the points.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V X : Type*} [Fintype U] [Fintype V] [Fintype X] [DecidableEq X]

omit [Fintype V] in
/-- In the coordinate blocks, passing a point is its scalar
coordinate times the carrier identity at every output. -/
theorem matrixPassNatural_unitPoint_iff (c : Matrix (X × U) (U × X) ℂ)
    (p : Matrix U Unit ℂ) :
    MatrixPassNatural unitCarrierPassage c p ↔
      ∀ a, (∑ b, p b () • passageBlock c a b) = p a () • (1 : Matrix X X ℂ) := by
  rw [matrixPassNatural_iff_block]
  have unit (a b : Unit) : passageBlock (unitCarrierPassage (H := X)) a b = 1 := rfl
  constructor
  · intro natural a
    simpa only [Fintype.sum_unique, unit] using natural a ()
  · intro natural a b
    cases b
    simpa only [Fintype.sum_unique, unit] using natural a

/-- The point made from both transparent code coupons passes the
successive cable, in its actual tensor order. -/
theorem MatrixPassNatural.joint_transparent_point
    (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (X × V) (V × X) ℂ)
    (p : Matrix U Unit ℂ) (q : Matrix V Unit ℂ)
    (leftPoint : MatrixPassNatural unitCarrierPassage left p)
    (rightPoint : MatrixPassNatural unitCarrierPassage right q) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage left right) (columnTensor p q) := by
  rw [matrixPassNatural_unitPoint_iff] at leftPoint rightPoint ⊢
  rintro ⟨u, v⟩
  change (∑ b : U × V, (p b.1 () * q b.2 ()) •
    (passageBlock left u b.1 * passageBlock right v b.2)) =
    (p u () * q v ()) • (1 : Matrix X X ℂ)
  calc
    _ = (∑ b, p b () • passageBlock left u b) *
        (∑ b, q b () • passageBlock right v b) :=
      scalar_block_product (fun b => p b ()) (fun b => q b ()) (passageBlock left u) (passageBlock right v)
    _ = _ := by rw [leftPoint, rightPoint, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

end SymPlGH.CopyPartition
