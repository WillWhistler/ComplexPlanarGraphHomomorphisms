module

public import SymPlGH.Problem.Ordinary.OrdinaryBoundarySeam
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Ordinary graph values at rectangular cuts

The input interval is read backwards on the contour, and the
output interval is read forwards. Joining two entire ordered
cuts gives literal matrix multiplication in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K] {a b c : ℕ}

/-- Interpret an ordinary ordered contour as a matrix with
specified input and output intervals. -/
def ordinaryRectangularTable (f : (Fin (a+b) → C) → K) :
    Matrix (Fin b → C) (Fin a → C) K :=
  Matrix.of fun y x => f (operatorContour x y)

/-- Put a rectangular matrix into its original contour order. -/
def ordinaryRectangularTensor (T : Matrix (Fin b → C) (Fin a → C) K) :
    (Fin (a+b) → C) → K :=
  fun p => T (fun j => p (Fin.natAdd a j)) (fun i => p (Fin.castAdd b i.rev))

omit [Fintype C] [Field K] in
/-- The rectangular tensor read along the contour is the matrix entry. -/
theorem ordinaryRectangularTensor_contour (T : Matrix (Fin b → C) (Fin a → C) K)
    (x : Fin a → C) (y : Fin b → C) : ordinaryRectangularTensor T (operatorContour x y) = T y x := by
  have out : (fun j => operatorContour x y (Fin.natAdd a j)) = y := funext (Fin.append_right _ _)
  have input : (fun i => operatorContour x y (Fin.castAdd b i.rev)) = x := by
    funext i
    simp only [operatorContour, Fin.append_left, Function.comp_apply, Fin.rev_rev]
  simp only [ordinaryRectangularTensor, out, input]

omit [Fintype C] [Field K] in
/-- Reading the rectangular table as a tensor recovers the tensor. -/
theorem ordinaryRectangularTensor_table (f : (Fin (a+b) → C) → K) :
    ordinaryRectangularTensor (ordinaryRectangularTable f) = f := by
  funext p
  change f (operatorContour (fun i => p (Fin.castAdd b i.rev)) (fun j => p (Fin.natAdd a j))) = f p
  apply congrArg f
  simp only [operatorContour, Function.comp_def, Fin.rev_rev, Fin.append_castAdd_natAdd]

/-- The literal tensor of an ordered rectangular table. -/
def OrderedTensorLibrary.Rectangular (L : OrderedTensorLibrary C K)
    (T : Matrix (Fin b → C) (Fin a → C) K) : Prop :=
  ordinaryRectangularTensor T ∈ L.values (a+b)

/-- A boundary tensor of a library is a rectangular value. -/
theorem OrderedTensorLibrary.rectangular_of_boundary (L : OrderedTensorLibrary C K)
    (f : (Fin (a+b) → C) → K) (actual : f ∈ L.values (a+b)) :
    L.Rectangular (ordinaryRectangularTable f) := by
  rwa [OrderedTensorLibrary.Rectangular, ordinaryRectangularTensor_table]

/-- A rectangular table read from an actual ordinary graph. -/
def IsOrdinaryRectangularValue (tables : Set (Matrix C C K))
    (T : Matrix (Fin b → C) (Fin a → C) K) : Prop :=
  ordinaryRectangularTensor T ∈ orderedBoundaryGraphValues tables (a+b)

/-- An actual boundary tensor is an ordinary rectangular value. -/
theorem ordinaryRectangularValue_of_boundary (tables : Set (Matrix C C K))
    (f : (Fin (a+b) → C) → K) (actual : f ∈ orderedBoundaryGraphValues tables (a+b)) :
    IsOrdinaryRectangularValue tables (ordinaryRectangularTable f) := by
  rwa [IsOrdinaryRectangularValue, ordinaryRectangularTensor_table]

omit [Fintype C] in
private theorem right_contour (y : Fin c → C) (z : Fin b → C) :
    (operatorContour y z ∘ Fin.cast (Nat.add_comm b c)) ∘ Fin.rev = operatorContour z y := by
  have commute : Fin.cast (Nat.add_comm b c) ∘ Fin.rev =
      Fin.rev ∘ Fin.cast (Nat.add_comm b c) := by funext i; apply Fin.ext; simp only [Function.comp_apply, Fin.val_rev, Fin.val_cast]; omega
  rw [Function.comp_assoc, commute, ← Function.comp_assoc, operatorContour, Fin.append_comp_rev,
    Function.comp_assoc]
  have cancel : Fin.cast (Nat.add_comm c b) ∘ Fin.cast (Nat.add_comm b c) = id := by
    funext i
    rfl
  rw [cancel, Function.comp_id]
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [operatorContour, Fin.append_left, Fin.append_right, Function.comp_apply, Fin.rev_rev]

/-- Series placement on an entire ordinary cut gives the exact
table product with no dimension factor. -/
theorem OrderedTensorLibrary.series (L : OrderedTensorLibrary C K)
    {F : Matrix (Fin b → C) (Fin a → C) K} {G : Matrix (Fin c → C) (Fin b → C) K}
    (first : L.Rectangular F) (second : L.Rectangular G) :
    L.Rectangular (G * F) := by
  let turned (p : Fin (c+b) → C) :=
    ordinaryRectangularTensor G ((p ∘ Fin.cast (Nat.add_comm b c)) ∘ Fin.rev)
  have turnActual : turned ∈ L.values (c+b) :=
    L.cast (Nat.add_comm b c) (L.reflect second)
  have joined := L.joinSeam first turnActual
  have actual : boundarySeamContraction (ordinaryRectangularTensor F) turned =
      ordinaryRectangularTensor (G * F) := by
    funext p
    let x (i : Fin a) := p (Fin.castAdd c i.rev)
    let y (i : Fin c) := p (Fin.natAdd a i)
    have left : (fun i : Fin a => p (Fin.castAdd c i)) = x ∘ Fin.rev := by
      funext i
      simp only [Function.comp_apply, x, Fin.rev_rev]
    unfold boundarySeamContraction
    change (∑ z : Fin b → C, ordinaryRectangularTensor F
      (Fin.append (fun i : Fin a => p (Fin.castAdd c i)) z) * turned (operatorContour y z)) = (G * F) y x
    rw [left, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    change ordinaryRectangularTensor F (operatorContour x z) *
      ordinaryRectangularTensor G ((operatorContour y z ∘ Fin.cast (Nat.add_comm b c)) ∘ Fin.rev) = _
    rw [right_contour, ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour, mul_comm]
  rwa [actual] at joined

/-- The ordinary specialization keeps the same ordered graph witness. -/
theorem IsOrdinaryRectangularValue.series {tables : Set (Matrix C C K)}
    {F : Matrix (Fin b → C) (Fin a → C) K} {G : Matrix (Fin c → C) (Fin b → C) K}
    (first : IsOrdinaryRectangularValue tables F) (second : IsOrdinaryRectangularValue tables G) :
    IsOrdinaryRectangularValue tables (G * F) :=
  (OrderedTensorLibrary.ordinary tables).series first second

end SymPlGH
