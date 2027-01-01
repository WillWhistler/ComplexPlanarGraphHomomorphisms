module

public import SymPlGH.Core.Finite.FiniteGroupPrefixRecord

/-!
# Face coordinates of a group-word tensor

The prefix record of a nonempty word stores all but its last prefix
and the total product. A fixed starting face label changes these
coordinates to `k_j = h₀ u_j` and `q = h₀ c h₀⁻¹`.
The inverse supplies the exact bent face function of the tensor.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G : Type} [Group G]

/-- Translate a record by `initial`: left-multiply every entry of the list by `initial`, and
    conjugate the last element to `initial * record.2 * initial⁻¹`. -/
def lensCoordinates (initial : G)
    (record : List G × G) : List G × G :=
  (record.1.map (fun value => initial * value),
    initial * record.2 * initial⁻¹)

/-- Undo `lensCoordinates`. -/
def unlensCoordinates (initial : G)
    (coordinates : List G × G) : List G × G :=
  (coordinates.1.map (fun value => initial⁻¹ * value),
    initial⁻¹ * coordinates.2 * initial)

/-- Unlensing the lens coordinates recovers the record. -/
theorem unlens_lensCoordinates
    (initial : G) (record : List G × G) :
    unlensCoordinates initial (lensCoordinates initial record) =
      record := by
  rcases record with ⟨prefixes, total⟩
  apply Prod.ext
  · simp [unlensCoordinates, lensCoordinates,
      List.map_map, Function.comp_def, mul_assoc]
  · dsimp [unlensCoordinates, lensCoordinates]
    group

/-- Lensing the unlensed coordinates recovers them. -/
theorem lens_unlensCoordinates
    (initial : G) (coordinates : List G × G) :
    lensCoordinates initial (unlensCoordinates initial coordinates) =
      coordinates := by
  rcases coordinates with ⟨prefixes, total⟩
  apply Prod.ext
  · simp [unlensCoordinates, lensCoordinates,
      List.map_map, Function.comp_def, mul_assoc]
  · dsimp [unlensCoordinates, lensCoordinates]
    group

/-- The translation of records by the initial element, as an equivalence. -/
def lensCoordinateEquiv (initial : G) :
    (List G × G) ≃ (List G × G) where
  toFun := lensCoordinates initial
  invFun := unlensCoordinates initial
  left_inv := unlens_lensCoordinates initial
  right_inv := lens_unlensCoordinates initial

/-- The record and starting-face coordinate changes as one exact
equivalence. -/
def faceRecordEquiv (initial : G) :
    (List G × G) ≃ (List G × G) :=
  recordPairEquiv.trans (lensCoordinateEquiv initial)

/-- Bent face function for a tensor on a word split before its last
letter. Its `initial` argument is the face preceding the first slot. -/
def faceRecordFunction {R : Type}
    (tensor : (List G × G) → R)
    (initial : G) (coordinates : List G × G) : R :=
  tensor ((faceRecordEquiv initial).symm coordinates)

end SymPlGH.Core
