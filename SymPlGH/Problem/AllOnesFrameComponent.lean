module

public import SymPlGH.Problem.StableIrreducibleFrame
public import SymPlGH.Core.Matrix.MatrixUnitPolynomialTopology

/-!
# The irreducible frame through the all-ones matrix

A closed matrix family stable under entrywise product has a unique
irreducible component through the entrywise identity. Entrywise and
series products of two irreducible sets are handled using continuity
in each separate matrix argument in the affine polynomial topology.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Matrix

variable {X K : Type*} [Field K]

/-- The entrywise product identity is the same at every matrix entry. -/
def frameOnes : Matrix X X K := fun _ _ => 1

private theorem matrixFrame_continuous_polynomial
    (p : X × X → MvPolynomial (X × X) K) (f : Matrix X X K → Matrix X X K)
    (evaluate : ∀ A, polynomialTupleMap p (matrixCoordinates A) = matrixCoordinates (f A)) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) f := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  apply continuous_induced_rng.mpr
  have comp := (polynomialTupleMap_continuous p).comp
    (continuous_induced_dom : Continuous (matrixCoordinates (X := X) (F := K)))
  convert comp using 1
  funext A
  exact (evaluate A).symm

/-- Left entrywise multiplication is continuous in the matrix frame topology. -/
theorem matrixFrame_hadamard_left_continuous (A : Matrix X X K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) (fun B => A ⊙ B) := by
  let p : X × X → MvPolynomial (X × X) K :=
    fun ij => MvPolynomial.C (A ij.1 ij.2) * MvPolynomial.X ij
  apply matrixFrame_continuous_polynomial p (fun B => A ⊙ B)
  intro B
  funext ij
  simp [p, polynomialTupleMap, matrixCoordinates]

/-- Right entrywise multiplication is continuous in the matrix frame topology. -/
theorem matrixFrame_hadamard_right_continuous (A : Matrix X X K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) (fun B => B ⊙ A) := by
  simpa only [Matrix.hadamard_comm _ A] using matrixFrame_hadamard_left_continuous A

/-- Left matrix multiplication is continuous in the matrix frame topology. -/
theorem matrixFrame_mul_left_continuous [Fintype X] (A : Matrix X X K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) (fun B => A * B) :=
  matrixFrame_continuous_polynomial (leftMultiplyPolynomial A) _
    (polynomialTupleMap_leftMultiply A)

/-- Right matrix multiplication is continuous in the matrix frame topology. -/
theorem matrixFrame_mul_right_continuous [Fintype X] (A : Matrix X X K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) (fun B => B * A) :=
  matrixFrame_continuous_polynomial (rightMultiplyPolynomial A) _
    (polynomialTupleMap_rightMultiply A)

/-- The image of two irreducible spaces under a map continuous in each
argument is irreducible. This formulation works for point-set polynomial
topologies with no joint continuity assumption. -/
theorem isIrreducible_range_uncurry_of_continuous_slices
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IrreducibleSpace A] [IrreducibleSpace B] (f : A → B → C)
    (left : ∀ b, Continuous (fun a => f a b)) (right : ∀ a, Continuous (f a)) :
    IsIrreducible (Set.range (Function.uncurry f)) := by
  refine ⟨Set.range_nonempty _, ?_⟩
  intro U V hU hV
  rintro ⟨u, ⟨⟨a, b⟩, rfl⟩, hu⟩ ⟨v, ⟨⟨c, d⟩, rfl⟩, hv⟩
  let U₀ : Set A := ⋃ y : B, {x | f x y ∈ U}
  let V₀ : Set A := ⋃ y : B, {x | f x y ∈ V}
  have hU₀ : IsOpen U₀ := isOpen_iUnion (fun y => hU.preimage (left y))
  have hV₀ : IsOpen V₀ := isOpen_iUnion (fun y => hV.preimage (left y))
  have u₀ : a ∈ U₀ := Set.mem_iUnion.mpr ⟨b, hu⟩
  have v₀ : c ∈ V₀ := Set.mem_iUnion.mpr ⟨d, hv⟩
  obtain ⟨a₀, _, haU, haV⟩ := (IrreducibleSpace.isIrreducible_univ A).isPreirreducible
    U₀ V₀ hU₀ hV₀ ⟨a, Set.mem_univ _, u₀⟩ ⟨c, Set.mem_univ _, v₀⟩
  obtain ⟨b₁, hb₁⟩ := Set.mem_iUnion.mp haU
  obtain ⟨b₂, hb₂⟩ := Set.mem_iUnion.mp haV
  obtain ⟨b₀, _, hbU, hbV⟩ := (IrreducibleSpace.isIrreducible_univ B).isPreirreducible
    ((f a₀) ⁻¹' U) ((f a₀) ⁻¹' V) (hU.preimage (right a₀)) (hV.preimage (right a₀))
    ⟨b₁, Set.mem_univ _, hb₁⟩ ⟨b₂, Set.mem_univ _, hb₂⟩
  exact ⟨f a₀ b₀, ⟨(a₀, b₀), rfl⟩, hbU, hbV⟩

/-- The component containing the entrywise identity, taken in the
subspace of the closed resource family. -/
def matrixAllOnesComponent (F : Set (Matrix X X K)) (ones : frameOnes ∈ F) :
    Set (Matrix X X K) := by
  letI : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  exact Subtype.val '' irreducibleComponent (⟨frameOnes, ones⟩ : F)

/-- The all-ones component of a family lies in the family. -/
theorem matrixAllOnesComponent_subset
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F) :
    matrixAllOnesComponent F ones ⊆ F := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- The all-ones matrix lies in its component. -/
theorem frameOnes_mem_matrixAllOnesComponent
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F) :
    frameOnes ∈ matrixAllOnesComponent F ones :=
  ⟨⟨frameOnes, ones⟩, @mem_irreducibleComponent F
    (TopologicalSpace.induced Subtype.val (matrixFrameTopology X K)) _, rfl⟩

/-- The all-ones component of a closed family is closed. -/
theorem matrixAllOnesComponent_isClosed
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (closed : @IsClosed _ (matrixFrameTopology X K) F) :
    @IsClosed _ (matrixFrameTopology X K) (matrixAllOnesComponent F ones) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  exact closed.isClosedMap_subtypeVal _ isClosed_irreducibleComponent

/-- The all-ones component is irreducible. -/
theorem matrixAllOnesComponent_isIrreducible
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F) :
    @IsIrreducible _ (matrixFrameTopology X K) (matrixAllOnesComponent F ones) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  exact isIrreducible_irreducibleComponent.image Subtype.val
    continuous_subtypeVal.continuousOn

/-- An irreducible subset of a family closed under entrywise product
is in its all-ones component whenever it contains all ones. -/
theorem subset_matrixAllOnesComponent
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (Z : Set (Matrix X X K)) (subsetF : Z ⊆ F)
    (irreducible : @IsIrreducible _ (matrixFrameTopology X K) Z)
    (contains : frameOnes ∈ Z) : Z ⊆ matrixAllOnesComponent F ones := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let Y := irreducibleComponent (⟨frameOnes, ones⟩ : F)
  let : IrreducibleSpace Y :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  let : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.mp irreducible
  let f (a : Y) (b : Z) : F :=
    ⟨a.val.val ⊙ b.val, hadamard _ a.val.property _ (subsetF b.property)⟩
  have left (b : Z) : Continuous (fun a => f a b) := by
    apply continuous_induced_rng.mpr
    exact (matrixFrame_hadamard_right_continuous b.val).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)
  have right (a : Y) : Continuous (f a) := by
    apply continuous_induced_rng.mpr
    exact (matrixFrame_hadamard_left_continuous a.val.val).comp continuous_subtypeVal
  let S := Set.range (Function.uncurry f)
  have Ysub : Y ⊆ S := by
    intro a ha
    refine ⟨(⟨a, ha⟩, ⟨frameOnes, contains⟩), Subtype.ext ?_⟩
    ext i j
    simp [f, frameOnes]
  have eq : S = Y := eq_irreducibleComponent
    (isIrreducible_range_uncurry_of_continuous_slices f left right).isPreirreducible Ysub
  intro b hb
  have h : (⟨b, subsetF hb⟩ : F) ∈ S := by
    refine ⟨(⟨⟨frameOnes, ones⟩, mem_irreducibleComponent⟩, ⟨b, hb⟩), Subtype.ext ?_⟩
    ext i j
    simp [f, frameOnes]
  rw [eq] at h
  exact ⟨⟨b, subsetF hb⟩, h, rfl⟩

/-- For all-ones components, monotonicity of the larger matrix
families implies monotonicity of the chosen components. -/
theorem matrixAllOnesComponent_mono {F G : Set (Matrix X X K)}
    (onesF : frameOnes ∈ F) (onesG : frameOnes ∈ G)
    (hadamardG : ∀ A ∈ G, ∀ B ∈ G, A ⊙ B ∈ G)
    (subset : F ⊆ G) :
    matrixAllOnesComponent F onesF ⊆ matrixAllOnesComponent G onesG :=
  subset_matrixAllOnesComponent G onesG hadamardG _
    ((matrixAllOnesComponent_subset F onesF).trans subset)
    (matrixAllOnesComponent_isIrreducible F onesF)
    (frameOnes_mem_matrixAllOnesComponent F onesF)

end SymPlGH.TwoSorted
