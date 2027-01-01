module

public import SymPlGH.Problem.Binary.BinaryFrameFieldMap
public import SymPlGH.Problem.AllOnesFrameAbsorption
public import SymPlGH.Problem.ExactBinaryFrameClosure
public import SymPlGH.Core.AffinePolynomialInfiniteGrid

/-!
# Closure of a matrix component over complex coefficients

The affine closure of the embedded field points retains the
polynomial operations of those points. Membership of a matrix
defined over the source field reflects back to its affine closure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open MvPolynomial SymPlGH
open scoped Classical Matrix

variable {X K : Type} [Field K]

/-- The affine closure over the complex numbers of the same fielded matrices. -/
def complexMatrixClosure (f : K →+* ℂ) (S : Set (Matrix X X K)) :
    Set (Matrix X X ℂ) :=
  @closure _ (matrixFrameTopology X ℂ) ((fun A => A.map f) '' S)

/-- The complex image of a member of `S` lies in the complex closure of `S`. -/
theorem map_mem_complexMatrixClosure (f : K →+* ℂ) {S : Set (Matrix X X K)}
    {A : Matrix X X K} (member : A ∈ S) : A.map f ∈ complexMatrixClosure f S :=
  @subset_closure _ (matrixFrameTopology X ℂ) _ _ ⟨A,member,rfl⟩

/-- The coordinates of the complex closure are the polynomial closure of the complex coordinates. -/
theorem matrixCoordinates_complexMatrixClosure (f : K →+* ℂ) (S : Set (Matrix X X K)) :
    matrixCoordinates '' complexMatrixClosure f S =
      polynomialClosure ((fun A : Matrix X X K => f ∘ matrixCoordinates A) '' S) := by
  let : TopologicalSpace (Matrix X X ℂ) := matrixFrameTopology X ℂ
  let : TopologicalSpace (X × X → ℂ) := affinePolynomialTopology _ _
  let E := matrixFrameCoordinatesHomeomorph (X := X) (K := ℂ)
  change E '' closure ((fun A => A.map f) '' S) = _
  rw [E.image_closure,affinePolynomialTopology_closure_eq,Set.image_image]
  rfl

/-- For a closed family, a matrix whose complex image lies in the complex closure lies in the
    family. -/
theorem mem_of_map_mem_complexMatrixClosure (f : K →+* ℂ) {S : Set (Matrix X X K)}
    (closed : @IsClosed _ (matrixFrameTopology X K) S) {A : Matrix X X K}
    (member : A.map f ∈ complexMatrixClosure f S) : A ∈ S := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology _ _
  let E := matrixFrameCoordinatesHomeomorph (X := X) (K := K)
  have mapped := Set.mem_image_of_mem matrixCoordinates member
  rw [matrixCoordinates_complexMatrixClosure,← Set.image_image] at mapped
  have original := mem_polynomialClosure_of_coefficientMap f (S := E '' S) (x := E A) mapped
  have fixed : polynomialClosure (E '' S) = E '' S :=
    (isClosed_affinePolynomialTopology_iff _).mp (E.isClosedMap _ closed)
  rw [fixed] at original
  obtain ⟨B,belongs,read⟩ := original
  exact E.injective read ▸ belongs

/-- The complex closure of a Hadamard-closed family is Hadamard-closed. -/
theorem complexMatrixClosure_hadamard (f : K →+* ℂ) {S : Set (Matrix X X K)}
    (hadamard : ∀ A ∈ S, ∀ B ∈ S, A ⊙ B ∈ S)
    {A B : Matrix X X ℂ} (a : A ∈ complexMatrixClosure f S) (b : B ∈ complexMatrixClosure f S) :
    A ⊙ B ∈ complexMatrixClosure f S := by
  let : TopologicalSpace (Matrix X X ℂ) := matrixFrameTopology X ℂ
  apply map_mem_closure₂' matrixFrame_hadamard_left_continuous matrixFrame_hadamard_right_continuous a b
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
  refine ⟨A ⊙ B,hadamard A hA B hB,?_⟩
  ext i j
  exact map_mul f _ _

/-- The complex closure of a multiplicatively closed family is multiplicatively closed. -/
theorem complexMatrixClosure_mul [Fintype X] (f : K →+* ℂ) {S : Set (Matrix X X K)}
    (series : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {A B : Matrix X X ℂ} (a : A ∈ complexMatrixClosure f S) (b : B ∈ complexMatrixClosure f S) :
    A * B ∈ complexMatrixClosure f S := by
  let : TopologicalSpace (Matrix X X ℂ) := matrixFrameTopology X ℂ
  apply map_mem_closure₂' matrixFrame_mul_left_continuous matrixFrame_mul_right_continuous a b
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
  exact ⟨A * B,series A hA B hB,Matrix.map_mul⟩

/-- The complex matrix closure is closed under transposition. -/
theorem complexMatrixClosure_transpose (f : K →+* ℂ) {S : Set (Matrix X X K)}
    (transpose : ∀ A ∈ S, Aᵀ ∈ S)
    {A : Matrix X X ℂ} (member : A ∈ complexMatrixClosure f S) :
    Aᵀ ∈ complexMatrixClosure f S := by
  let : TopologicalSpace (Matrix X X ℂ) := matrixFrameTopology X ℂ
  apply map_mem_closure matrixFrame_transpose_continuous member
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨Aᵀ,transpose A hA,rfl⟩

/-- A scalar line in the fielded component gives the entire
complex scalar line after closing its embedded points. -/
theorem complexMatrixClosure_smul [Infinite K] (f : K →+* ℂ) {S : Set (Matrix X X K)}
    (hadamard : ∀ A ∈ S, ∀ B ∈ S, A ⊙ B ∈ S)
    (scalars : ∀ c : K, c • (frameOnes : Matrix X X K) ∈ S)
    {A : Matrix X X ℂ} (member : A ∈ complexMatrixClosure f S) (c : ℂ) :
    c • A ∈ complexMatrixClosure f S := by
  let : TopologicalSpace (Unit → ℂ) := affinePolynomialTopology Unit ℂ
  let : TopologicalSpace (Matrix X X ℂ) := matrixFrameTopology X ℂ
  let parameter : (Unit → ℂ) → Matrix X X ℂ := fun z => Matrix.of fun _ _ => z ()
  let values : Unit → Set ℂ := fun _ => Set.range f
  let source := (fun M : Matrix X X K => M.map f) '' S
  have dense : Dense (Set.univ.pi values) :=
    dense_affinePolynomialTopology_of_infinite_grid values
      (fun _ => Set.infinite_range_of_injective f.injective)
  have continuous : Continuous parameter := by
    apply continuous_induced_rng.mpr
    have read : matrixCoordinates ∘ parameter =
        polynomialTupleMap (fun _ : X × X => MvPolynomial.X ()) := by
      funext z p
      exact (eval_X ()).symm
    rw [read]
    exact polynomialTupleMap_continuous _
  have allowed : parameter (fun _ => c) ∈ complexMatrixClosure f S := by
    apply (map_mem_closure continuous (dense (fun _ => c)) :
      (∀ z ∈ Set.univ.pi values, parameter z ∈ source) → _)
    intro z hz
    obtain ⟨b,read⟩ := hz () (Set.mem_univ _)
    refine ⟨b • frameOnes,scalars b,?_⟩
    ext i j
    change f (b * 1) = z ()
    rwa [mul_one]
  exact complexMatrixClosure_hadamard f hadamard allowed member

end SymPlGH.TwoSorted
