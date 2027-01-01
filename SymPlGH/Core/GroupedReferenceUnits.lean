module

public import SymPlGH.Core.GroupedReferenceProductSupport
public import SymPlGH.Core.JointTransparentCablePoint

/-!
# The two counits of the physically grouped reference

A unit is placed on each code in its own coordinates. The
physical interchange moves that inserted unit at the single
mixed crossing, so each grouped counit acts as the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "I[" T "]" => (1 : Matrix T T ℂ)

/-- Read the mixed interchange on four columns in the actual
paired output positions. The two exterior columns stay in place. -/
theorem groupInterchange_mul_columns (e : Matrix (B × A) (A × B) ℂ)
    (a b : Matrix A Unit ℂ) (c d : Matrix B Unit ℂ) :
    groupInterchange e * columnTensor (columnTensor a b) (columnTensor c d) =
      Matrix.of (fun p _ =>
        a p.1.1 () * (e * columnTensor b c) (p.1.2,p.2.1) () * d p.2.2 ()) := by
  let p := Equiv.prodAssoc A B A
  let q := Equiv.prodAssoc A A B
  let out := (Equiv.prodAssoc (A × B) A B).symm
  let input := (Equiv.prodAssoc (A × A) B B).symm
  let mid := (I[A] ⊗ₖ e).submatrix p q
  let knots := (columnTensor a (columnTensor b c)).submatrix q id
  have enter : columnTensor (columnTensor a b) (columnTensor c d) = (columnTensor knots d).submatrix input id := by
    ext ⟨⟨i,j⟩,k,l⟩ ⟨⟩
    change (a i () * b j ()) * (c k () * d l ()) = (a i () * (b j () * c k ())) * d l ()
    ring
  have moves : mid * knots = (columnTensor a (e * columnTensor b c)).submatrix p id := by
    dsimp only [mid,knots]
    rw [Matrix.submatrix_mul_equiv,kronecker_mul_columnTensor,Matrix.one_mul]
  have reorder : groupInterchange e = (mid ⊗ₖ I[B]).submatrix out input := rfl
  rw [reorder,enter,Matrix.submatrix_mul_equiv,kronecker_mul_columnTensor,Matrix.one_mul,moves]
  rfl

private def basisVector {T : Type} [DecidableEq T] (j : T) : Matrix T Unit ℂ :=
  Matrix.of (fun i _ => if i = j then 1 else 0)

omit [DecidableEq A] in
private theorem passes_basisWithUnit (e : Matrix (B × A) (A × B) ℂ) (u : Matrix A Unit ℂ)
    (unit : MatrixPassNatural unitCarrierPassage e u) (j : B) :
    e * columnTensor u (basisVector j) = columnTensor (basisVector j) u := by
  have passes := (matrixPassNatural_unitPoint_iff e u).mp unit
  ext ⟨k,i⟩ ⟨⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [columnTensor_apply,basisVector,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have entry := congrFun (congrFun (passes i) k) j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passageBlock] at entry
  simpa only [Matrix.one_apply,mul_comm] using entry

omit [Fintype A] [Fintype B] in
private theorem insertedUnit_pairColumn (u : Matrix A Unit ℂ) (v : Matrix B Unit ℂ) (i : A) (j : B) :
    (insertLeftUnit (columnTensor u v)).submatrix id (fun _ : Unit => (i,j)) =
        columnTensor (columnTensor u v) (columnTensor (basisVector i) (basisVector j)) ∧
      (insertRightUnit (columnTensor u v)).submatrix id (fun _ : Unit => (i,j)) =
        columnTensor (columnTensor (basisVector i) (basisVector j)) (columnTensor u v) := by
  have test : (basisVector (i,j)).submatrix id id =
      columnTensor (basisVector i) (basisVector j) := by
    ext ⟨x,y⟩ ⟨⟩
    by_cases h : x = i <;> by_cases k : y = j <;>
      simp [basisVector,Prod.mk.injEq,h,k]
  constructor
  · change columnTensor (columnTensor u v) (basisVector (i,j)) = _
    rw [← test,Matrix.submatrix_id_id]
  · change columnTensor (basisVector (i,j)) (columnTensor u v) = _
    rw [← test,Matrix.submatrix_id_id]

/-- The genuine middle exchange moves a unit at either insertion
without changing the other exterior column or its original name. -/
theorem groupInterchange_insertUnits (e : Matrix (B × A) (A × B) ℂ)
    (u : Matrix A Unit ℂ) (v : Matrix B Unit ℂ) (coiso : e * eᴴ = 1)
    (left : MatrixPassNatural unitCarrierPassage e u)
    (right : MatrixPassNatural unitCarrierPassage eᴴ v) :
    groupInterchange e * (insertLeftUnit u ⊗ₖ insertLeftUnit v) = insertLeftUnit (columnTensor u v) ∧
      groupInterchange e * (insertRightUnit u ⊗ₖ insertRightUnit v) = insertRightUnit (columnTensor u v) := by
  constructor
  · ext row ⟨i,j⟩
    let x := basisVector i
    let y := basisVector j
    have pass : e * columnTensor x v = columnTensor v x := by
      have reverse := passes_basisWithUnit eᴴ v right i
      change eᴴ * columnTensor v x = columnTensor x v at reverse
      rw [← reverse,← Matrix.mul_assoc,coiso,Matrix.one_mul]
    have rowRead := congrFun (congrFun (groupInterchange_mul_columns e u x v y) row) ()
    rw [pass] at rowRead
    have outRead := congrFun (congrFun (insertedUnit_pairColumn u v i j).1 row) ()
    change insertLeftUnit (columnTensor u v) row (i,j) =
      columnTensor (columnTensor u v) (columnTensor x y) row () at outRead
    change (groupInterchange e * columnTensor (columnTensor u x) (columnTensor v y)) row () =
      (insertLeftUnit (columnTensor u v)) row (i,j)
    rw [rowRead]
    change u row.1.1 () * (v row.1.2 () * x row.2.1 ()) * y row.2.2 () = _
    rw [outRead]
    change _ = (u row.1.1 () * v row.1.2 ()) * (x row.2.1 () * y row.2.2 ())
    ring
  · ext row ⟨i,j⟩
    let x := basisVector i
    let y := basisVector j
    have pass : e * columnTensor u y = columnTensor y u := passes_basisWithUnit e u left j
    have rowRead := congrFun (congrFun (groupInterchange_mul_columns e x u y v) row) ()
    rw [pass] at rowRead
    have outRead := congrFun (congrFun (insertedUnit_pairColumn u v i j).2 row) ()
    change insertRightUnit (columnTensor u v) row (i,j) =
      columnTensor (columnTensor x y) (columnTensor u v) row () at outRead
    change (groupInterchange e * columnTensor (columnTensor x u) (columnTensor y v)) row () =
      (insertRightUnit (columnTensor u v)) row (i,j)
    rw [rowRead]
    change x row.1.1 () * (y row.1.2 () * u row.2.1 ()) * v row.2.2 () = _
    rw [outRead]
    change _ = (x row.1.1 () * y row.1.2 ()) * (u row.2.1 () * v row.2.2 ())
    ring

/-- The grouped reference COPY has both of its adjoint product
unit laws on the original two words. -/
theorem groupedReferenceCopy_unitLaws
    (f : Matrix (A × A) A ℂ) (g : Matrix (B × B) B ℂ) (e : Matrix (B × A) (A × B) ℂ)
    (u : Matrix A Unit ℂ) (v : Matrix B Unit ℂ)
    (iso : eᴴ * e = 1) (coiso : e * eᴴ = 1)
    (left : MatrixPassNatural unitCarrierPassage e u)
    (right : MatrixPassNatural unitCarrierPassage eᴴ v)
    (fL : fᴴ * insertLeftUnit u = 1) (fR : fᴴ * insertRightUnit u = 1)
    (gL : gᴴ * insertLeftUnit v = 1) (gR : gᴴ * insertRightUnit v = 1) :
    let D := groupedReferenceCopy f g e
    let unit := columnTensor u v
    Dᴴ * insertLeftUnit unit = 1 ∧ Dᴴ * insertRightUnit unit = 1 := by
  have moves := groupInterchange_insertUnits e u v coiso left right
  have keep := groupInterchange_isometry e iso
  dsimp only
  rw [groupedReferenceCopy_factor,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker]
  constructor
  · rw [← moves.1,Matrix.mul_assoc,← Matrix.mul_assoc (groupInterchange e)ᴴ _ _,
      keep,Matrix.one_mul,← Matrix.mul_kronecker_mul,fL,gL,Matrix.one_kronecker_one]
  · rw [← moves.2,Matrix.mul_assoc,← Matrix.mul_assoc (groupInterchange e)ᴴ _ _,
      keep,Matrix.one_mul,← Matrix.mul_kronecker_mul,fR,gR,Matrix.one_kronecker_one]

end SymPlGH.CopyPartition
