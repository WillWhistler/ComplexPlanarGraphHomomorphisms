module

public import SymPlGH.Problem.Ordinary.OrdinaryRectangularValue
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Parallel placement of ordinary rectangular graph values

Disjoint ordinary graphs keep all their edges. Moving the cut around
the second piece exposes the two input intervals in reverse contour
order and the two output intervals in forward order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Kronecker Classical

variable {C K : Type} [Fintype C] [Field K] {a b c d : ℕ}

omit [Fintype C] in
private theorem append_flip (x : Fin a → C) (y : Fin b → C) :
    Fin.append y x ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd,
      Fin.append_left, Fin.append_right]

private theorem parallel_width : c+((a+b)+d) = (a+c)+(b+d) := by omega

omit [Fintype C] in
private theorem grouped_parallel_contour (x : Fin a → C) (u : Fin c → C)
    (y : Fin b → C) (v : Fin d → C) :
    operatorContour (Fin.append x u) (Fin.append y v) ∘ Fin.cast parallel_width =
      Fin.append (u ∘ Fin.rev) (Fin.append (operatorContour x y) v) := by
  have input : (Fin.append x u) ∘ Fin.rev =
      Fin.append (u ∘ Fin.rev) (x ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm a c) :=
    Fin.append_comp_rev x u
  funext i
  apply Fin.addCases (motive := fun i => _ = _) _ _ i
  · intro j
    have pos : Fin.cast parallel_width (Fin.castAdd ((a+b)+d) j) =
        Fin.castAdd (b+d) (Fin.cast (Nat.add_comm c a) (Fin.castAdd a j)) := Fin.ext rfl
    simp only [Function.comp_apply, pos, operatorContour, Fin.append_left, input, Fin.cast_cast,
      Fin.cast_eq_self]
  · intro j
    refine Fin.addCases (motive := fun j =>
      (operatorContour (Fin.append x u) (Fin.append y v) ∘ Fin.cast parallel_width) (Fin.natAdd c j) =
        Fin.append (u ∘ Fin.rev) (Fin.append (operatorContour x y) v) (Fin.natAdd c j)) ?_ ?_ j
    · intro k
      refine Fin.addCases (motive := fun k =>
        (operatorContour (Fin.append x u) (Fin.append y v) ∘ Fin.cast parallel_width)
          (Fin.natAdd c (Fin.castAdd d k)) =
        Fin.append (u ∘ Fin.rev) (Fin.append (operatorContour x y) v) (Fin.natAdd c (Fin.castAdd d k))) ?_ ?_ k
      · intro i
        have pos : Fin.cast parallel_width (Fin.natAdd c (Fin.castAdd d (Fin.castAdd b i))) =
            Fin.castAdd (b+d) (Fin.cast (Nat.add_comm c a) (Fin.natAdd c i)) := Fin.ext rfl
        simp only [Function.comp_apply, pos, operatorContour, Fin.append_left, Fin.append_right,
          input, Fin.cast_cast, Fin.cast_eq_self]
      · intro i
        have pos : Fin.cast parallel_width (Fin.natAdd c (Fin.castAdd d (Fin.natAdd a i))) =
            Fin.natAdd (a+c) (Fin.castAdd d i) := Fin.ext (by
              simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega)
        simp only [Function.comp_apply, pos, operatorContour, Fin.append_left, Fin.append_right]
    · intro k
      have pos : Fin.cast parallel_width (Fin.natAdd c (Fin.natAdd (a+b) k)) =
          Fin.natAdd (a+c) (Fin.natAdd b k) := Fin.ext (by
            simp only [Fin.val_cast, Fin.val_natAdd]; omega)
      simp only [Function.comp_apply, pos, operatorContour, Fin.append_right]

/-- The two rectangles placed in parallel read the ordered
Kronecker product, with no extra scalar. -/
theorem OrderedTensorLibrary.parallel (L : OrderedTensorLibrary C K)
    {F : Matrix (Fin b → C) (Fin a → C) K} {G : Matrix (Fin d → C) (Fin c → C) K}
    (first : L.Rectangular F) (second : L.Rectangular G) :
    L.Rectangular
      ((F ⊗ₖ G).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm) := by
  let f := ordinaryRectangularTensor F
  let g := ordinaryRectangularTensor G
  let turned (p : Fin (d+c) → C) := g (p ∘ finAddFlip)
  have turnedActual : turned ∈ L.values (d+c) :=
    L.rotateBlocks second
  let placed := juxtaposeBoundaryTensors f turned
  have placedActual : placed ∈ L.values ((a+b)+(d+c)) :=
    L.juxtapose first turnedActual
  let group : (a+b)+(d+c) = ((a+b)+d)+c := (Nat.add_assoc _ _ _).symm
  let regrouped (p : Fin (((a+b)+d)+c) → C) := placed (p ∘ Fin.cast group)
  have regroupedActual : regrouped ∈ L.values (((a+b)+d)+c) :=
    L.cast group placedActual
  let cut (p : Fin (c+((a+b)+d)) → C) := regrouped (p ∘ finAddFlip)
  have cutActual : cut ∈ L.values (c+((a+b)+d)) :=
    L.rotateBlocks regroupedActual
  let joined (p : Fin ((a+c)+(b+d)) → C) := cut (p ∘ Fin.cast parallel_width)
  have actual : joined ∈ L.values ((a+c)+(b+d)) :=
    L.cast parallel_width cutActual
  have read : joined = ordinaryRectangularTensor
      ((F ⊗ₖ G).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm) := by
    funext p
    obtain ⟨⟨inputs, outputs⟩, rfl⟩ := (Fin.appendEquiv (a+c) (b+d)).surjective p
    obtain ⟨⟨x,u⟩, hx⟩ := (Fin.appendEquiv a c).surjective (inputs ∘ Fin.rev)
    obtain ⟨⟨y,v⟩, rfl⟩ := (Fin.appendEquiv b d).surjective outputs
    have order : Fin.append inputs (Fin.append y v) =
        operatorContour (Fin.append x u) (Fin.append y v) := by
      apply congrArg (fun k => Fin.append k (Fin.append y v))
      have h := congrArg (fun k : Fin (a+c) → C => k ∘ Fin.rev) hx
      have same : (inputs ∘ Fin.rev) ∘ Fin.rev = inputs := by
        funext i
        simp only [Function.comp_apply, Fin.rev_rev]
      exact h.trans same |>.symm
    change joined (Fin.append inputs (Fin.append y v)) =
      ordinaryRectangularTensor ((F ⊗ₖ G).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm)
        (Fin.append inputs (Fin.append y v))
    rw [order, ordinaryRectangularTensor_contour]
    change placed (((operatorContour (Fin.append x u) (Fin.append y v) ∘ Fin.cast parallel_width) ∘
      finAddFlip) ∘ Fin.cast group) = _
    rw [grouped_parallel_contour, append_flip]
    have flatten : Fin.append (Fin.append (operatorContour x y) v) (u ∘ Fin.rev) ∘ Fin.cast group =
        Fin.append (operatorContour x y) (Fin.append v (u ∘ Fin.rev)) := by
      rw [Fin.append_assoc, Function.comp_assoc]
      rfl
    rw [flatten]
    have left : Fin.append (operatorContour x y) (Fin.append v (u ∘ Fin.rev)) ∘ Fin.castAdd (d+c) =
        operatorContour x y := funext (Fin.append_left _ _)
    have right : Fin.append (operatorContour x y) (Fin.append v (u ∘ Fin.rev)) ∘ Fin.natAdd (a+b) =
        Fin.append v (u ∘ Fin.rev) := funext (Fin.append_right _ _)
    change f (Fin.append (operatorContour x y) (Fin.append v (u ∘ Fin.rev)) ∘ Fin.castAdd (d+c)) *
      turned (Fin.append (operatorContour x y) (Fin.append v (u ∘ Fin.rev)) ∘ Fin.natAdd (a+b)) = _
    rw [left, right]
    change ordinaryRectangularTensor F (operatorContour x y) *
      ordinaryRectangularTensor G (Fin.append v (u ∘ Fin.rev) ∘ finAddFlip) =
      (F ⊗ₖ G) ((Fin.appendEquiv b d).symm (Fin.appendEquiv b d (y,v)))
        ((Fin.appendEquiv a c).symm (Fin.appendEquiv a c (x,u)))
    rw [append_flip]
    change ordinaryRectangularTensor F (operatorContour x y) *
      ordinaryRectangularTensor G (operatorContour u v) = _
    rw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
  rwa [read] at actual

/-- The ordinary specialization uses the original boundary order. -/
theorem IsOrdinaryRectangularValue.parallel {tables : Set (Matrix C C K)}
    {F : Matrix (Fin b → C) (Fin a → C) K} {G : Matrix (Fin d → C) (Fin c → C) K}
    (first : IsOrdinaryRectangularValue tables F) (second : IsOrdinaryRectangularValue tables G) :
    IsOrdinaryRectangularValue tables
      ((F ⊗ₖ G).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm) :=
  (OrderedTensorLibrary.ordinary tables).parallel first second

end SymPlGH
