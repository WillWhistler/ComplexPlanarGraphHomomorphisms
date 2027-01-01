module

public import SymPlGH.Problem.Ordinary.OrdinaryHalfPassage

/-!
# The actual two adjacent operators on three ordinary slots

The first and last adjacent crossings each preserve an outside
equality strand. A half-turn and a cut transpose give the
simultaneous reversal of the input and output slot orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [Field K] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "One" => Fin 1 → C
local notation "Slots" => Fin 3 → C
local notation "assoc" => Equiv.symm (Equiv.prodAssoc C C C)
local notation "head" => ordinaryHeadPairEquiv C

/-- Act on the first two slots while keeping the third. -/
def ordinaryFirstTwo (T : Matrix Pair Pair ℂ) : Matrix Triple Triple ℂ :=
  (T ⊗ₖ (1 : Matrix C C ℂ)).submatrix assoc assoc

/-- Act on the last two slots while keeping the first. -/
def ordinaryLastTwo (T : Matrix Pair Pair ℂ) : Matrix Triple Triple ℂ :=
  (1 : Matrix C C ℂ) ⊗ₖ T

/-- Reverse the three original slot addresses. -/
def ordinaryReverseThree (C : Type) : C × (C × C) ≃ C × (C × C) where
  toFun p := (p.2.2,(p.2.1,p.1))
  invFun p := (p.2.2,(p.2.1,p.1))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype C] [DecidableEq C] [Field K] in
/-- The reversal of three slots sends `(a, (b, c))` to `(c, (b, a))`. -/
@[simp] theorem ordinaryReverseThree_apply (p : Triple) :
    ordinaryReverseThree C p = (p.2.2,(p.2.1,p.1)) := rfl

omit [Fintype C] [Field K] in
/-- The first-two operator acts on the first two slots and as identity on the third. -/
@[simp] theorem ordinaryFirstTwo_apply (T : Matrix Pair Pair ℂ) (p q : Triple) :
    ordinaryFirstTwo T p q = T (p.1,p.2.1) (q.1,q.2.1) * (1 : Matrix C C ℂ) p.2.2 q.2.2 := rfl

omit [Fintype C] [Field K] in
/-- The last-two operator acts as identity on the first slot and on the last two. -/
@[simp] theorem ordinaryLastTwo_apply (T : Matrix Pair Pair ℂ) (p q : Triple) :
    ordinaryLastTwo T p q = (1 : Matrix C C ℂ) p.1 q.1 * T p.2 q.2 := rfl

omit [Field K] in
/-- Placing a unitary on the first two slots gives a unitary. -/
theorem ordinaryFirstTwo_unitary (T : Matrix Pair Pair ℂ)
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1) :
    (ordinaryFirstTwo T)ᴴ * ordinaryFirstTwo T = 1 ∧
      ordinaryFirstTwo T * (ordinaryFirstTwo T)ᴴ = 1 := by
  constructor <;>
    simp only [ordinaryFirstTwo, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      iso, coiso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Field K] in
/-- Placing a unitary on the last two slots gives a unitary. -/
theorem ordinaryLastTwo_unitary (T : Matrix Pair Pair ℂ)
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1) :
    (ordinaryLastTwo T)ᴴ * ordinaryLastTwo T = 1 ∧
      ordinaryLastTwo T * (ordinaryLastTwo T)ᴴ = 1 := by
  constructor <;>
    simp only [ordinaryLastTwo, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, iso, coiso,
      Matrix.one_mul, Matrix.one_kronecker_one]

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

/-- Place the first crossing with its original right spectator. -/
def PlacedRectangular.firstTwo {T : Matrix (C × C) (C × C) ℂ}
    (wire : PlacedRectangular L embed (1 : Matrix One One ℂ))
    (cross : PlacedRectangular L embed (T.submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C))) :
    PlacedRectangular L embed ((ordinaryFirstTwo T).submatrix head head) := by
  exact (cross.parallel wire).congr (ordinary_pair_tail_read T)

/-- Place the last crossing with its original left spectator. -/
def PlacedRectangular.lastTwo {T : Matrix (C × C) (C × C) ℂ}
    (wire : PlacedRectangular L embed (1 : Matrix One One ℂ))
    (cross : PlacedRectangular L embed (T.submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C))) :
    PlacedRectangular L embed ((ordinaryLastTwo T).submatrix head head) := by
  exact (wire.parallel cross).congr (ordinary_head_pair_read T)

omit [DecidableEq C] in
/-- Reverse both numbered three-slot words by literal planar cut
operations, with the same graph multiplier. -/
def PlacedRectangular.mirrorThree {A : Matrix Triple Triple ℂ}
    (F : PlacedRectangular L embed (A.submatrix head head)) :
    PlacedRectangular L embed
      ((A.submatrix (ordinaryReverseThree C) (ordinaryReverseThree C)).submatrix head head) := by
  let turn := F.transpose
  let original := ordinaryRectangularTensor (a := 3) (b := 3) turn.table
  let rotated (p : Fin 6 → C) := original (p ∘ (finAddFlip : Fin (3+3) ≃ Fin (3+3)))
  have actual : rotated ∈ L.values 6 :=
    L.rotateBlocks (a := 3) (b := 3) turn.actual
  refine ⟨ordinaryRectangularTable (a := 3) (b := 3) rotated,
    L.rectangular_of_boundary (a := 3) (b := 3) rotated actual,
    F.scale, F.nonzero, ?_⟩
  ext y x
  have slots : operatorContour x y ∘ (finAddFlip : Fin (3+3) ≃ Fin (3+3)) =
      operatorContour (y ∘ Fin.rev) (x ∘ Fin.rev) := by
    funext j
    fin_cases j <;> rfl
  change embed (original (operatorContour x y ∘ (finAddFlip : Fin (3+3) ≃ Fin (3+3)))) =
    F.scale * A (ordinaryReverseThree C (head y)) (ordinaryReverseThree C (head x))
  rw [slots]
  dsimp only [original]
  rw [ordinaryRectangularTensor_contour]
  exact congrArg (fun M : Matrix Slots Slots ℂ => M (y ∘ Fin.rev) (x ∘ Fin.rev)) F.read

variable {tables : Set (Matrix C C K)}

omit [DecidableEq C] in
/-- Reverse both numbered words in the ordinary graph library. -/
def OrdinaryScaledPlacement.mirrorThree {A : Matrix Triple Triple ℂ}
    (F : OrdinaryScaledPlacement tables embed (A.submatrix head head)) :
    OrdinaryScaledPlacement tables embed
      ((A.submatrix (ordinaryReverseThree C) (ordinaryReverseThree C)).submatrix head head) :=
  PlacedRectangular.mirrorThree F

end SymPlGH
