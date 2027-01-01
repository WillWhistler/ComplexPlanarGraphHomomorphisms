module

public import SymPlGH.Core.Code.CodeDiagramSumTensor
public import SymPlGH.Core.NumberedMatrixSumPermutation
public import Mathlib.Tactic.Ring

/-!
# Ordered tensor indices for finite sums of code words

The lexicographic numbering of pairs associates without permuting
the underlying ordered addresses. Consequently the sum tensor
objects have canonical equalities for reassociation and unit
insertion. An equality of numbered sums reads as the corresponding
reindexing with its component transports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NumberedMatrixSum

open CategoryTheory

variable {C : Type} [SmallCategory C] [Preadditive C]

omit [SmallCategory C] [Preadditive C] in
/-- Sum objects with equal summands are equal. -/
theorem eq_of_summand_eq {X Y : NumberedMatrixSum C} (size_eq : X.size = Y.size)
    (reads : ∀ i : Fin X.size, X.summand i = Y.summand (Fin.cast size_eq i)) : X = Y := by
  obtain ⟨n, F⟩ := X
  obtain ⟨m, G⟩ := Y
  change n = m at size_eq
  subst m
  have family : F = G := funext reads
  subst G
  rfl

end SymPlGH.NumberedMatrixSum

namespace SymPlGH.CodeDiagramSum

open CategoryTheory

variable {I : Type} (S : CodeDiagramSeed I) [Fintype I] [DecidableEq I]

/-- The one-summand sum of the empty code word. -/
def tensorUnit : CodeDiagramSum S := (includeWord S).obj (CodeDiagramWord.empty S)

omit [Fintype I] [DecidableEq I] in
/-- The tensor product has the product size. -/
@[simp]
theorem tensorObj_size (X Y : CodeDiagramSum S) :
    (tensorObj S X Y).size = X.size * Y.size := rfl

omit [Fintype I] [DecidableEq I] in
/-- The summand of a tensor product of sums at a pair of indices is the tensor product of the
    summands. -/
@[simp]
theorem tensorObj_summand (X Y : CodeDiagramSum S) (i : Fin X.size) (j : Fin Y.size) :
    (tensorObj S X Y).summand (summandProduct S X Y (i, j)) =
      CodeDiagramWord.tensorObj S (X.summand i) (Y.summand j) := by
  change CodeDiagramWord.tensorObj S
    (X.summand ((summandProduct S X Y).symm (summandProduct S X Y (i, j))).1)
    (Y.summand ((summandProduct S X Y).symm (summandProduct S X Y (i, j))).2) = _
  rw [Equiv.symm_apply_apply]

private theorem finProdFinEquiv_assoc_cast {a b c : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin c) :
    Fin.cast (Nat.mul_assoc a b c)
      (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  apply Fin.ext
  change k.val + c * (j.val + b * i.val) = (k.val + c * j.val) + (b * c) * i.val
  ring

omit [Fintype I] [DecidableEq I] in
/-- The tensor product of finite sums of code words is strictly associative. -/
theorem tensorObj_assoc (X Y Z : CodeDiagramSum S) :
    tensorObj S (tensorObj S X Y) Z = tensorObj S X (tensorObj S Y Z) := by
  refine NumberedMatrixSum.eq_of_summand_eq (Nat.mul_assoc X.size Y.size Z.size) ?_
  intro p
  obtain ⟨⟨uv, k⟩, rfl⟩ := (summandProduct S (tensorObj S X Y) Z).surjective p
  obtain ⟨⟨i, j⟩, rfl⟩ := (summandProduct S X Y).surjective uv
  have address : Fin.cast (Nat.mul_assoc X.size Y.size Z.size)
      (summandProduct S (tensorObj S X Y) Z (summandProduct S X Y (i, j), k)) =
    summandProduct S X (tensorObj S Y Z) (i, summandProduct S Y Z (j, k)) :=
    finProdFinEquiv_assoc_cast i j k
  calc
    _ = CodeDiagramWord.tensorObj S
        ((tensorObj S X Y).summand (summandProduct S X Y (i, j))) (Z.summand k) :=
      tensorObj_summand S (tensorObj S X Y) Z (summandProduct S X Y (i, j)) k
    _ = CodeDiagramWord.tensorObj S (CodeDiagramWord.tensorObj S (X.summand i) (Y.summand j))
        (Z.summand k) :=
      congrArg (fun W => CodeDiagramWord.tensorObj S W (Z.summand k)) (tensorObj_summand S X Y i j)
    _ = CodeDiagramWord.tensorObj S (X.summand i)
        (CodeDiagramWord.tensorObj S (Y.summand j) (Z.summand k)) :=
      congrArg (CodeDiagramWord.mk (S := S)) (Nat.add_assoc _ _ _)
    _ = CodeDiagramWord.tensorObj S (X.summand i)
        ((tensorObj S Y Z).summand (summandProduct S Y Z (j, k))) :=
      congrArg (CodeDiagramWord.tensorObj S (X.summand i)) (tensorObj_summand S Y Z j k).symm
    _ = (tensorObj S X (tensorObj S Y Z)).summand
        (summandProduct S X (tensorObj S Y Z) (i, summandProduct S Y Z (j, k))) :=
      (tensorObj_summand S X (tensorObj S Y Z) i (summandProduct S Y Z (j, k))).symm
    _ = _ := congrArg (tensorObj S X (tensorObj S Y Z)).summand address.symm

/-- The tensor unit is a strict left unit. -/
theorem tensorObj_leftUnit (X : CodeDiagramSum S) : tensorObj S (tensorUnit S) X = X := by
  refine NumberedMatrixSum.eq_of_summand_eq (Nat.one_mul X.size) ?_
  intro p
  obtain ⟨⟨u, i⟩, rfl⟩ := (summandProduct S (tensorUnit S) X).surjective p
  have address : Fin.cast (Nat.one_mul X.size) (summandProduct S (tensorUnit S) X (u, i)) = i := by
    apply Fin.ext
    change i.val + X.size * u.val = i.val
    have one := (Fin.eq_zero (u : Fin 1))
    rw [one]
    simp
  calc
    _ = CodeDiagramWord.tensorObj S (CodeDiagramWord.empty S) (X.summand i) :=
      tensorObj_summand S (tensorUnit S) X u i
    _ = X.summand i := congrArg (CodeDiagramWord.mk (S := S)) (Nat.zero_add _)
    _ = _ := congrArg X.summand address.symm

/-- The tensor unit is a strict right unit. -/
theorem tensorObj_rightUnit (X : CodeDiagramSum S) : tensorObj S X (tensorUnit S) = X := by
  refine NumberedMatrixSum.eq_of_summand_eq (Nat.mul_one X.size) ?_
  intro p
  obtain ⟨⟨i, u⟩, rfl⟩ := (summandProduct S X (tensorUnit S)).surjective p
  have address : Fin.cast (Nat.mul_one X.size) (summandProduct S X (tensorUnit S) (i, u)) = i := by
    apply Fin.ext
    change u.val + 1 * i.val = i.val
    have one := (Fin.eq_zero (u : Fin 1))
    rw [one]
    simp
  calc
    _ = CodeDiagramWord.tensorObj S (X.summand i) (CodeDiagramWord.empty S) :=
      tensorObj_summand S X (tensorUnit S) i u
    _ = X.summand i := congrArg (CodeDiagramWord.mk (S := S)) (Nat.add_zero _)
    _ = _ := congrArg X.summand address.symm

end SymPlGH.CodeDiagramSum
