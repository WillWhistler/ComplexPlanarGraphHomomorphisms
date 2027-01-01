module

public import SymPlGH.Core.AffinePolynomialNoetherian
public import SymPlGH.Core.Matrix.MatrixPolynomialMonoidClosure

/-!
# Polynomial translations on the matrix unit locus

Left multiplication by an invertible matrix is a polynomial
automorphism of the affine matrix-coordinate space. Its inverse is
left multiplication by the inverse matrix, and it preserves the
relative domain of invertible matrices. These are the concrete maps
needed to apply Noetherian stabilization to the unit locus of a frame.
-/

@[expose] public section

namespace SymPlGH

variable {F X : Type*} [Field F] [Fintype X] [DecidableEq X]

/-- The invertible matrix locus, expressed in affine coordinates. -/
def matrixUnitCoordinateSet : Set (X × X → F) :=
  {coordinates | IsUnit
    ((matrixCoordinatesEquiv (X := X) (F := F)).symm coordinates)}

/-- Coordinates of left multiplication by one fixed matrix are linear
polynomials in the second factor. -/
noncomputable def leftMultiplyPolynomial (A : Matrix X X F) :
    X × X → MvPolynomial (X × X) F :=
  fun ij => ∑ middle : X,
    MvPolynomial.C (A ij.1 middle) *
      MvPolynomial.X (middle, ij.2)

omit [DecidableEq X] in
/-- Evaluation of those linear coordinate polynomials is ordinary
matrix multiplication. -/
theorem polynomialTupleMap_leftMultiply
    (A B : Matrix X X F) :
    polynomialTupleMap (leftMultiplyPolynomial A)
        (matrixCoordinates B) =
      matrixCoordinates (A * B) := by
  funext ij
  simp [polynomialTupleMap, leftMultiplyPolynomial,
    matrixCoordinates, Matrix.mul_apply]

/-- A unit supplies two inverse polynomial coordinate maps. -/
theorem leftMultiplyPolynomial_inverse_left
    (u : (Matrix X X F)ˣ) (coordinates : X × X → F) :
    polynomialTupleMap
        (leftMultiplyPolynomial ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F))
        (polynomialTupleMap
          (leftMultiplyPolynomial (u : Matrix X X F)) coordinates) =
      coordinates := by
  obtain ⟨B, rfl⟩ :=
    (matrixCoordinatesEquiv (X := X) (F := F)).surjective coordinates
  change polynomialTupleMap
      (leftMultiplyPolynomial ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F))
      (polynomialTupleMap (leftMultiplyPolynomial (u : Matrix X X F))
        (matrixCoordinates B)) = matrixCoordinates B
  rw [polynomialTupleMap_leftMultiply,
    polynomialTupleMap_leftMultiply]
  simp [← Matrix.mul_assoc]

/-- Left multiplication by `u⁻¹` undoes left multiplication by `u` on coordinates. -/
theorem leftMultiplyPolynomial_inverse_right
    (u : (Matrix X X F)ˣ) (coordinates : X × X → F) :
    polynomialTupleMap
        (leftMultiplyPolynomial (u : Matrix X X F))
        (polynomialTupleMap
          (leftMultiplyPolynomial ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F))
          coordinates) =
      coordinates := by
  obtain ⟨B, rfl⟩ :=
    (matrixCoordinatesEquiv (X := X) (F := F)).surjective coordinates
  change polynomialTupleMap
      (leftMultiplyPolynomial (u : Matrix X X F))
      (polynomialTupleMap
        (leftMultiplyPolynomial ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F))
        (matrixCoordinates B)) = matrixCoordinates B
  rw [polynomialTupleMap_leftMultiply,
    polynomialTupleMap_leftMultiply]
  simp [← Matrix.mul_assoc]

/-- Left multiplication by a unit preserves the invertible locus. -/
theorem matrixUnitCoordinateSet_leftMultiply_iff
    (u : (Matrix X X F)ˣ) (coordinates : X × X → F) :
    coordinates ∈ matrixUnitCoordinateSet (X := X) (F := F) ↔
      polynomialTupleMap
          (leftMultiplyPolynomial (u : Matrix X X F)) coordinates ∈
        matrixUnitCoordinateSet := by
  obtain ⟨B, rfl⟩ :=
    (matrixCoordinatesEquiv (X := X) (F := F)).surjective coordinates
  change matrixCoordinates B ∈ matrixUnitCoordinateSet ↔
    polynomialTupleMap (leftMultiplyPolynomial (u : Matrix X X F))
      (matrixCoordinates B) ∈ matrixUnitCoordinateSet
  rw [polynomialTupleMap_leftMultiply]
  change IsUnit B ↔ IsUnit ((u : Matrix X X F) * B)
  constructor
  · intro hB
    exact u.isUnit.mul hB
  · intro hmul
    have hleft : IsUnit
        (((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F) *
          ((u : Matrix X X F) * B)) :=
      (u⁻¹).isUnit.mul hmul
    simpa [← Matrix.mul_assoc] using hleft

/-- Left translation of a relatively closed set of matrix units is
relatively closed in the unit locus. -/
theorem relativelyPolynomialClosed_leftMultiply
    (u : (Matrix X X F)ˣ) (subset : Set (X × X → F))
    (hsubset : RelativelyPolynomialClosed
      (matrixUnitCoordinateSet (X := X) (F := F)) subset) :
    RelativelyPolynomialClosed
      (matrixUnitCoordinateSet (X := X) (F := F))
      (polynomialTupleMap
        (leftMultiplyPolynomial (u : Matrix X X F)) '' subset) := by
  exact relativelyPolynomialClosed_image_of_polynomialInverse
    (matrixUnitCoordinateSet (X := X) (F := F)) subset hsubset
    (leftMultiplyPolynomial (u : Matrix X X F))
    (leftMultiplyPolynomial ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F))
    (leftMultiplyPolynomial_inverse_left u)
    (leftMultiplyPolynomial_inverse_right u)
    (matrixUnitCoordinateSet_leftMultiply_iff u)

/-- A matrix submonoid that is relatively polynomially closed inside
the invertible locus contains the inverse of each of its elements.
The proof stabilizes the descending chain `uⁿ S` and cancels the
unit `uⁿ`; it does not assert any effective degree bound. -/
theorem relativelyClosedMatrixSubmonoid_inv_mem
    (S : Submonoid (Matrix X X F))
    (hclosed : RelativelyPolynomialClosed
      (matrixUnitCoordinateSet (X := X) (F := F))
      (matrixCoordinates '' (S : Set (Matrix X X F))))
    (u : (Matrix X X F)ˣ) (hu : (u : Matrix X X F) ∈ S) :
    ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F) ∈ S := by
  let base : Set (X × X → F) :=
    matrixCoordinates '' (S : Set (Matrix X X F))
  let translated (n : ℕ) : Set (X × X → F) :=
    polynomialTupleMap
      (leftMultiplyPolynomial ((u ^ n : (Matrix X X F)ˣ) : Matrix X X F)) ''
      base
  have htranslatedClosed (n : ℕ) :
      RelativelyPolynomialClosed
        (matrixUnitCoordinateSet (X := X) (F := F))
        (translated n) :=
    relativelyPolynomialClosed_leftMultiply (u ^ n) base hclosed
  have hstep (n : ℕ) : translated (n + 1) ⊆ translated n := by
    rintro coordinates ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨matrixCoordinates ((u : Matrix X X F) * B),
      ⟨(u : Matrix X X F) * B, S.mul_mem hu hB, rfl⟩, ?_⟩
    rw [polynomialTupleMap_leftMultiply,
      polynomialTupleMap_leftMultiply]
    congr 1
    simp [pow_succ, mul_assoc]
  have hantitone : Antitone translated :=
    antitone_nat_of_succ_le hstep
  obtain ⟨n, hn⟩ :=
    relativelyPolynomialClosed_antitone_stabilizes
      (matrixUnitCoordinateSet (X := X) (F := F))
      translated htranslatedClosed hantitone
  have hpower :
      matrixCoordinates ((u ^ n : (Matrix X X F)ˣ) : Matrix X X F) ∈
        translated n := by
    refine ⟨matrixCoordinates (1 : Matrix X X F),
      ⟨1, S.one_mem, rfl⟩, ?_⟩
    rw [polynomialTupleMap_leftMultiply]
    simp
  rw [hn (n + 1) (Nat.le_succ n)] at hpower
  obtain ⟨_, ⟨B, hBmem, rfl⟩, hEq⟩ := hpower
  rw [polynomialTupleMap_leftMultiply] at hEq
  have hmatrix :
      ((u ^ n : (Matrix X X F)ˣ) : Matrix X X F) =
        ((u ^ (n + 1) : (Matrix X X F)ˣ) : Matrix X X F) * B :=
    matrixCoordinatesEquiv.injective hEq.symm
  have hright : (u : Matrix X X F) * B = 1 := by
    have hcancel := congrArg
      (fun A : Matrix X X F =>
        (((u ^ n)⁻¹ : (Matrix X X F)ˣ) : Matrix X X F) * A) hmatrix
    simpa [pow_succ, mul_assoc] using hcancel.symm
  have hBeq : B = ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F) := by
    have hcancel := congrArg
      (fun A : Matrix X X F =>
        ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F) * A) hright
    simpa [mul_assoc] using hcancel
  rw [← hBeq]
  exact hBmem

/-- Relative polynomial closure of a matrix monoid in the invertible
matrix locus. The extra unit condition excludes singular-only
components of its ambient affine closure. -/
def matrixRelativeUnitClosureSubmonoid
    (S : Submonoid (Matrix X X F)) : Submonoid (Matrix X X F) where
  carrier := {A | matrixCoordinates A ∈
      polynomialClosure
        (matrixCoordinates '' (S : Set (Matrix X X F))) ∧ IsUnit A}
  one_mem' := ⟨subset_polynomialClosure _
    ⟨1, S.one_mem, rfl⟩, isUnit_one⟩
  mul_mem' := by
    intro A B hA hB
    exact ⟨matrixPolynomialClosure_mul S hA.1 hB.1,
      hA.2.mul hB.2⟩

/-- Its coordinate image is the polynomial closure of the actual
monoid's image, intersected with the invertible locus. -/
theorem matrixRelativeUnitClosureSubmonoid_coordinates
    (S : Submonoid (Matrix X X F)) :
    matrixCoordinates ''
        (matrixRelativeUnitClosureSubmonoid S : Set (Matrix X X F)) =
      polynomialClosure
        (matrixCoordinates '' (S : Set (Matrix X X F))) ∩
      matrixUnitCoordinateSet (X := X) (F := F) := by
  ext coordinates
  constructor
  · rintro ⟨A, ⟨hclosure, hunit⟩, rfl⟩
    exact ⟨hclosure, hunit⟩
  · rintro ⟨hclosure, hunit⟩
    obtain ⟨A, rfl⟩ :=
      (matrixCoordinatesEquiv (X := X) (F := F)).surjective coordinates
    exact ⟨A, ⟨hclosure, hunit⟩, rfl⟩

/-- The unit-locus closure has the exact relative closedness needed
for Noetherian stabilization of its translates. -/
theorem matrixRelativeUnitClosureSubmonoid_relativelyClosed
    (S : Submonoid (Matrix X X F)) :
    RelativelyPolynomialClosed
      (matrixUnitCoordinateSet (X := X) (F := F))
      (matrixCoordinates ''
        (matrixRelativeUnitClosureSubmonoid S : Set (Matrix X X F))) := by
  refine ⟨polynomialClosure
      (matrixCoordinates '' (S : Set (Matrix X X F))),
    polynomialClosure_idempotent _, ?_⟩
  exact matrixRelativeUnitClosureSubmonoid_coordinates S

/-- The relative unit-locus closure is closed under inverses. -/
theorem matrixRelativeUnitClosureSubmonoid_inv_mem
    (S : Submonoid (Matrix X X F))
    (u : (Matrix X X F)ˣ)
    (hu : (u : Matrix X X F) ∈
      matrixRelativeUnitClosureSubmonoid S) :
    ((u⁻¹ : (Matrix X X F)ˣ) : Matrix X X F) ∈
      matrixRelativeUnitClosureSubmonoid S :=
  relativelyClosedMatrixSubmonoid_inv_mem
    (matrixRelativeUnitClosureSubmonoid S)
    (matrixRelativeUnitClosureSubmonoid_relativelyClosed S) u hu

/-- The invertible part of the polynomial closure of any matrix
submonoid forms a group, with no finiteness or effectiveness claim. -/
def matrixRelativeUnitClosureSubgroup
    (S : Submonoid (Matrix X X F)) :
    Subgroup (Matrix X X F)ˣ where
  carrier := {u | (u : Matrix X X F) ∈
    matrixRelativeUnitClosureSubmonoid S}
  one_mem' := (matrixRelativeUnitClosureSubmonoid S).one_mem
  mul_mem' := by
    intro u v hu hv
    exact (matrixRelativeUnitClosureSubmonoid S).mul_mem hu hv
  inv_mem' := by
    intro u hu
    exact matrixRelativeUnitClosureSubmonoid_inv_mem S u hu

/-- Every actual invertible monoid value lies in its relative
unit-locus closure subgroup. -/
theorem mem_matrixRelativeUnitClosureSubgroup_of_mem
    (S : Submonoid (Matrix X X F))
    (u : (Matrix X X F)ˣ) (hu : (u : Matrix X X F) ∈ S) :
    u ∈ matrixRelativeUnitClosureSubgroup S := by
  exact ⟨subset_polynomialClosure _ ⟨u, hu, rfl⟩, u.isUnit⟩

end SymPlGH
