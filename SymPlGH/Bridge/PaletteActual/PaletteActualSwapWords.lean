module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentDiagonalRoute

/-!
# Finite words of actual adjacent crossings

At fixed standard cable width, a slot specifies the number of
identity wires on each side of one actual two-wire crossing. Lists of
slots compose by rectangular gluing. Their matrix values are weighted
permutations with exact accumulated weights. Under finite planar type,
chosen actual projective inverses of the local crossings compose in
reverse order, with the product of their unit scalars retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- A pair of adjacent wires in a standard cable, recorded by the
number of straight wires on either side. -/
structure AdjacentCableSlot (width : ℕ) where
  left : ℕ
  right : ℕ
  width_eq : (left + 2) + right = width

namespace AdjacentCableSlot

variable {width : ℕ} (slot : AdjacentCableSlot width)

/-- The actual weighted crossing matrix at this slot, in the common
width-indexed matrix space. -/
def matrix (weight : Domain d → Domain d → F) :
    Matrix (Fin width → Domain d) (Fin width → Domain d) F := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      exact adjacentWeightedSwapMatrix left right weight

/-- The colour permutation induced by this adjacent crossing. -/
def assignment (input : Fin width → Domain d) :
    Fin width → Domain d := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      exact adjacentSwapAssignment left right input

/-- Its local weight on an input assignment. -/
def amplitude (weight : Domain d → Domain d → F)
    (input : Fin width → Domain d) : F := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      exact weight (adjacentPairColours left right input 0)
        (adjacentPairColours left right input 1)

/-- The matrix of a cable slot is the weighted permutation matrix of its assignment. -/
theorem matrix_apply (weight : Domain d → Domain d → F)
    (row column : Fin width → Domain d) :
    slot.matrix weight row column =
      if row = slot.assignment column then slot.amplitude weight column
      else 0 := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      exact adjacentWeightedSwapMatrix_eq_weightedPermutation
        left right weight row column

/-- The matrix of an adjacent crossing slot is an actual palette value. -/
theorem matrix_actual
    (palette : Palette F d)
    (weight : Domain d → Domain d → F)
    (hactual : weightedSwapMatrix weight ∈
      actualRectangularValues palette 2 2) :
    slot.matrix weight ∈ actualRectangularValues palette width width := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      exact actual_adjacentWeightedSwapMatrix
        palette left right weight hactual

/-- The amplitude of an adjacent crossing slot with nonzero weights is nonzero. -/
theorem amplitude_ne_zero
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (input : Fin width → Domain d) :
    slot.amplitude weight input ≠ 0 := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      exact hweight _ _

end AdjacentCableSlot

variable {width : ℕ}

/-- A weighted deterministic routing matrix on full cable-colour
assignments. No injectivity assumption on `route` is needed for its
composition law. -/
def weightedRouteMatrix
    (route : (Fin width → Domain d) → (Fin width → Domain d))
    (amplitude : (Fin width → Domain d) → F) :
    Matrix (Fin width → Domain d) (Fin width → Domain d) F :=
  fun row column => if row = route column then amplitude column else 0

/-- The weighted route matrix of the identity with unit weights is the identity. -/
theorem weightedRouteMatrix_id :
    weightedRouteMatrix (F := F) (d := d)
      (fun input : Fin width → Domain d => input) (fun _ => 1) = 1 := by
  classical
  ext row column
  simp [weightedRouteMatrix, Matrix.one_apply]

/-- Composition multiplies the two weights along the uniquely
determined intermediate cable assignment. -/
theorem weightedRouteMatrix_mul
    (firstRoute secondRoute :
      (Fin width → Domain d) → (Fin width → Domain d))
    (firstWeight secondWeight :
      (Fin width → Domain d) → F) :
    weightedRouteMatrix secondRoute secondWeight *
        weightedRouteMatrix firstRoute firstWeight =
      weightedRouteMatrix (secondRoute ∘ firstRoute)
        (fun input =>
          secondWeight (firstRoute input) * firstWeight input) := by
  classical
  ext row column
  simp only [Matrix.mul_apply, weightedRouteMatrix,
    Function.comp_apply]
  rw [Fintype.sum_eq_single (firstRoute column)]
  · by_cases h : row = secondRoute (firstRoute column) <;>
      simp [h]
  · intro middle hne
    simp [hne]

/-- The matrix of a cable slot is the weighted route matrix of its assignment and amplitude. -/
theorem AdjacentCableSlot.matrix_eq_weightedRouteMatrix
    (slot : AdjacentCableSlot width)
    (weight : Domain d → Domain d → F) :
    slot.matrix weight =
      weightedRouteMatrix slot.assignment (slot.amplitude weight) := by
  ext row column
  exact slot.matrix_apply weight row column

/-- A word applies its first listed crossing first, then the
remaining crossings in order. Matrix multiplication therefore places
the recursive suffix on the left. -/
def adjacentWordMatrix
    (weight : Domain d → Domain d → F) :
    List (AdjacentCableSlot width) →
      Matrix (Fin width → Domain d) (Fin width → Domain d) F
  | [] => 1
  | slot :: rest => adjacentWordMatrix weight rest * slot.matrix weight

/-- The exact permutation of full cable assignments represented by a
word of adjacent transpositions. -/
def adjacentWordAssignment :
    List (AdjacentCableSlot width) →
      (Fin width → Domain d) → (Fin width → Domain d)
  | [] => id
  | slot :: rest => fun input =>
      adjacentWordAssignment rest (slot.assignment input)

/-- The product of crossing weights evaluated along the successive
intermediate cable assignments of the word. -/
def adjacentWordAmplitude
    (weight : Domain d → Domain d → F) :
    List (AdjacentCableSlot width) →
      (Fin width → Domain d) → F
  | [] => fun _ => 1
  | slot :: rest => fun input =>
      adjacentWordAmplitude weight rest (slot.assignment input) *
        slot.amplitude weight input

/-- Every finite adjacent-crossing word is exactly the weighted
permutation matrix with the composed assignment map and the path
product of local weights. -/
theorem adjacentWordMatrix_eq_weightedRouteMatrix
    (weight : Domain d → Domain d → F)
    (word : List (AdjacentCableSlot width)) :
    adjacentWordMatrix weight word =
      weightedRouteMatrix (adjacentWordAssignment word)
        (adjacentWordAmplitude weight word) := by
  induction word with
  | nil =>
      exact weightedRouteMatrix_id.symm
  | cons slot rest ih =>
      simp only [adjacentWordMatrix, adjacentWordAssignment,
        adjacentWordAmplitude]
      rw [ih, slot.matrix_eq_weightedRouteMatrix,
        weightedRouteMatrix_mul]
      rfl

/-- Entrywise form of the word equation: there is one possible
output assignment, with the product of all weights on its route. -/
theorem adjacentWordMatrix_apply
    (weight : Domain d → Domain d → F)
    (word : List (AdjacentCableSlot width))
    (row column : Fin width → Domain d) :
    adjacentWordMatrix weight word row column =
      if row = adjacentWordAssignment word column then
        adjacentWordAmplitude weight word column else 0 := by
  rw [adjacentWordMatrix_eq_weightedRouteMatrix]
  rfl

/-- Full support of the local crossing makes every accumulated word
weight nonzero, regardless of repeated transpositions. -/
theorem adjacentWordAmplitude_ne_zero
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (word : List (AdjacentCableSlot width))
    (input : Fin width → Domain d) :
    adjacentWordAmplitude weight word input ≠ 0 := by
  induction word generalizing input with
  | nil => simp [adjacentWordAmplitude]
  | cons slot rest ih =>
      exact mul_ne_zero (ih (slot.assignment input))
        (slot.amplitude_ne_zero weight hweight input)

/-- A chosen actual inverse witness for one local crossing, retaining
the unit scalar produced by projective finite type. -/
structure AdjacentCableSlot.ProjectiveInverse
    (palette : Palette F d)
    (weight : Domain d → Domain d → F)
    (slot : AdjacentCableSlot width) where
  value : Matrix (Fin width → Domain d) (Fin width → Domain d) F
  actual : value ∈ actualRectangularValues palette width width
  scalar : Fˣ
  matrix_mul_value : slot.matrix weight * value =
    (scalar : F) •
      (1 : Matrix (Fin width → Domain d)
        (Fin width → Domain d) F)
  value_mul_matrix : value * slot.matrix weight =
    (scalar : F) •
      (1 : Matrix (Fin width → Domain d)
        (Fin width → Domain d) F)

/-- Inverse gadgets for a word are glued in reverse route order. -/
def adjacentWordInverseMatrix
    {palette : Palette F d}
    (weight : Domain d → Domain d → F)
    (certificate : ∀ slot : AdjacentCableSlot width,
      slot.ProjectiveInverse palette weight) :
    List (AdjacentCableSlot width) →
      Matrix (Fin width → Domain d) (Fin width → Domain d) F
  | [] => 1
  | slot :: rest =>
      (certificate slot).value *
        adjacentWordInverseMatrix weight certificate rest

/-- The accumulated projective scalar is the product of the unit
scalars from the chosen inverse gadget of every adjacent step. -/
def adjacentWordProjectiveScalar
    {palette : Palette F d}
    (weight : Domain d → Domain d → F)
    (certificate : ∀ slot : AdjacentCableSlot width,
      slot.ProjectiveInverse palette weight) :
    List (AdjacentCableSlot width) → Fˣ
  | [] => 1
  | slot :: rest =>
      (certificate slot).scalar *
        adjacentWordProjectiveScalar weight certificate rest

/-- The reverse chosen inverse word also cancels the forward word
when placed on its other side, with the same accumulated scalar. -/
theorem adjacentWordInverse_mul_matrix
    {palette : Palette F d}
    (weight : Domain d → Domain d → F)
    (certificate : ∀ slot : AdjacentCableSlot width,
      slot.ProjectiveInverse palette weight)
    (word : List (AdjacentCableSlot width)) :
    adjacentWordInverseMatrix weight certificate word *
        adjacentWordMatrix weight word =
      ((adjacentWordProjectiveScalar weight certificate word : F) •
        (1 : Matrix (Fin width → Domain d)
          (Fin width → Domain d) F)) := by
  induction word with
  | nil =>
      simp [adjacentWordMatrix, adjacentWordInverseMatrix,
        adjacentWordProjectiveScalar]
  | cons slot rest ih =>
      simp only [adjacentWordMatrix, adjacentWordInverseMatrix,
        adjacentWordProjectiveScalar]
      calc
        ((certificate slot).value *
            adjacentWordInverseMatrix weight certificate rest) *
            (adjacentWordMatrix weight rest * slot.matrix weight) =
          (certificate slot).value *
            (adjacentWordInverseMatrix weight certificate rest *
              adjacentWordMatrix weight rest) *
              slot.matrix weight := by
            simp only [mul_assoc]
        _ = (certificate slot).value *
              ((adjacentWordProjectiveScalar weight certificate rest : F) •
                (1 : Matrix (Fin width → Domain d)
                  (Fin width → Domain d) F)) *
              slot.matrix weight := by
            rw [ih]
        _ = (adjacentWordProjectiveScalar weight certificate rest : F) •
              ((certificate slot).value * slot.matrix weight) := by
            simp
        _ = (((certificate slot).scalar *
              adjacentWordProjectiveScalar weight certificate rest : Fˣ) : F) •
                (1 : Matrix (Fin width → Domain d)
                  (Fin width → Domain d) F) := by
            rw [(certificate slot).value_mul_matrix]
            simp [smul_smul, mul_comm]

end SymPlGH.Bridge
