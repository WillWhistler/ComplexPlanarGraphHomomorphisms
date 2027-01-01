module

public import SymPlGH.Problem.Ordinary.OrdinaryCodeGramPowers
public import SymPlGH.Problem.Ordinary.OrdinaryRectangularTurn
public import SymPlGH.Core.RotatedGramChannel

/-!
# An ordered ordinary Choi projection

A cut rotation of the actual four-port channel reads its Choi
matrix in the original row-column order. Finite ordinary rays
force a nonzero positive Choi matrix to have a common positive
eigenvalue. The normalization is recovered in the raw field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH Matrix
open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Classical ComplexOrder

variable {C K : Type} [Fintype C] [Field K] [DecidableEq C]

local notation "Pair" => C × C
local notation "Slots" => Fin 2 → C
local notation "number" => finTwoArrowEquiv C

/-- Actual placement of a normalized map on two ordered ordinary
slots, with an exact nonzero multiplier in the source field. -/
def OrderedTensorLibrary.PairPlacement (L : OrderedTensorLibrary C K) (embed : K →+* ℂ)
    (A : Matrix Pair Pair ℂ) : Prop :=
  ∃ T : Matrix Slots Slots K, L.Rectangular T ∧
    ∃ s : K, s ≠ 0 ∧ T.map embed = embed s • A.submatrix number number

/-- Actual placement of a normalized map on two ordered ordinary
slots, with an exact nonzero multiplier in the source field. -/
def OrdinaryPairPlacement (tables : Set (Matrix C C K)) (embed : K →+* ℂ)
    (A : Matrix Pair Pair ℂ) : Prop :=
  ∃ T : Matrix Slots Slots K, IsOrdinaryRectangularValue tables T ∧
    ∃ s : K, s ≠ 0 ∧ T.map embed = embed s • A.submatrix number number

namespace OrderedTensorLibrary.PairPlacement

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

omit [DecidableEq C] in
/-- Compose two actual ordinary four-port maps through their
same physical pair. -/
theorem series {A B : Matrix (C × C) (C × C) ℂ}
    (first : L.PairPlacement embed A) (second : L.PairPlacement embed B) :
    L.PairPlacement embed (B*A) := by
  obtain ⟨G, g, s, liveS, readG⟩ := first
  obtain ⟨H, h, t, liveT, readH⟩ := second
  refine ⟨H*G, L.series g h, t*s, mul_ne_zero liveT liveS, ?_⟩
  rw [Matrix.map_mul, readH, readG, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.submatrix_mul_equiv, map_mul]

omit [DecidableEq C] in
/-- Turning the input and output cuts preserves the exact field
multiplier and gives the transposed table. -/
theorem transpose {A : Matrix (C × C) (C × C) ℂ}
    (placement : L.PairPlacement embed A) : L.PairPlacement embed Aᵀ := by
  obtain ⟨G, actual, s, live, read⟩ := placement
  refine ⟨Gᵀ, L.transpose actual, s, live, ?_⟩
  ext x y
  exact congrArg (fun M : Matrix Slots Slots ℂ => M y x) read

omit [DecidableEq C] in
/-- Move the first boundary position around the cut, preserving
the literal ports and scalar. -/
theorem adjacentChoi {A : Matrix (C × C) (C × C) ℂ}
    (placement : L.PairPlacement embed A) :
    L.PairPlacement embed (adjacentChoiOperator A) := by
  obtain ⟨G, actual, s, live, read⟩ := placement
  let f (p : Fin 4 → C) := ordinaryRectangularTensor (a := 2) (b := 2) G (p ∘ (finAddFlip : Fin (1+3) ≃ Fin (3+1)))
  have rotated : f ∈ L.values 4 :=
    L.rotateBlocks (a := 1) (b := 3) actual
  let H := ordinaryRectangularTable (a := 2) (b := 2) f
  refine ⟨H, L.rectangular_of_boundary (a := 2) (b := 2) f rotated, s, live, ?_⟩
  ext y x
  have ports : (operatorContour x y) ∘ (finAddFlip : Fin (1+3) ≃ Fin (3+1)) =
      operatorContour ![x 1, y 1] ![x 0, y 0] := by
    funext j
    fin_cases j <;> rfl
  change embed (ordinaryRectangularTensor G ((operatorContour x y) ∘
    (finAddFlip : Fin (1+3) ≃ Fin (3+1)))) =
      embed s * A (x 0, y 0) (x 1, y 1)
  rw [ports, ordinaryRectangularTensor_contour]
  exact congrArg (fun M : Matrix Slots Slots ℂ => M ![x 0, y 0] ![x 1, y 1]) read

private def pairInclusion : Matrix Slots Pair ℂ :=
  (1 : Matrix Pair Pair ℂ).submatrix number (Equiv.refl Pair)

private theorem pairInclusion_isometry :
    (pairInclusion (C := C))ᴴ * (pairInclusion (C := C)) = 1 := by
  rw [pairInclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]

private theorem pairInclusion_sandwich (A : Matrix Pair Pair ℂ) :
    (pairInclusion (C := C)) * A * (pairInclusion (C := C))ᴴ =
      A.submatrix number number := by
  rw [pairInclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  change (1 : Matrix Pair Pair ℂ).submatrix number (Equiv.refl Pair) *
    A.submatrix (Equiv.refl Pair) (Equiv.refl Pair) *
      (1 : Matrix Pair Pair ℂ).submatrix (Equiv.refl Pair) number = A.submatrix number number
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]

/-- The actual serial powers of a placed pair map have finite
rays in its original two-site matrix coordinates. -/
theorem finite_powerRays {A : Matrix (C × C) (C × C) ℂ}
    (placement : L.PairPlacement embed A)
    (finite : (projectiveRay K '' L.values 4).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (A^(k+1))).Finite := by
  obtain ⟨T, actual, s, live, read⟩ := placement
  rw [← pairInclusion_sandwich] at read
  exact actual.finite_supportedPowerRays embed _ pairInclusion_isometry A (embed s)
    ((map_ne_zero embed).mpr live) read finite

end OrderedTensorLibrary.PairPlacement

namespace OrdinaryPairPlacement

variable {tables : Set (Matrix C C K)} {embed : K →+* ℂ}

omit [DecidableEq C] in
/-- The series composite of pair placements is a pair placement. -/
theorem series {A B : Matrix (C × C) (C × C) ℂ}
    (first : OrdinaryPairPlacement tables embed A) (second : OrdinaryPairPlacement tables embed B) :
    OrdinaryPairPlacement tables embed (B*A) :=
  OrderedTensorLibrary.PairPlacement.series (L := .ordinary tables) first second

omit [DecidableEq C] in
/-- The transpose of a pair placement is a pair placement. -/
theorem transpose {A : Matrix (C × C) (C × C) ℂ}
    (placement : OrdinaryPairPlacement tables embed A) : OrdinaryPairPlacement tables embed Aᵀ :=
  OrderedTensorLibrary.PairPlacement.transpose (L := .ordinary tables) placement

omit [DecidableEq C] in
/-- The adjacent Choi operator is an ordinary pair placement. -/
theorem adjacentChoi {A : Matrix (C × C) (C × C) ℂ}
    (placement : OrdinaryPairPlacement tables embed A) :
    OrdinaryPairPlacement tables embed (adjacentChoiOperator A) :=
  OrderedTensorLibrary.PairPlacement.adjacentChoi (L := .ordinary tables) placement

/-- If the projective rays of four-pin boundary values are finite, a placed pair matrix has
    finitely many projective rays among its positive powers. -/
theorem finite_powerRays {A : Matrix (C × C) (C × C) ℂ}
    (placement : OrdinaryPairPlacement tables embed A)
    (finite : (projectiveRay K '' orderedBoundaryGraphValues tables 4).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (A^(k+1))).Finite :=
  OrderedTensorLibrary.PairPlacement.finite_powerRays (L := .ordinary tables) placement finite

end OrdinaryPairPlacement

private theorem exact_projection_multiplier {I : Type} [Fintype I]
    (embed : K →+* ℂ) (T : Matrix I I K) (Q : Matrix I I ℂ)
    (nonzero : Q ≠ 0) (projection : IsIdempotentElem Q)
    (z : ℂ) (zLive : z ≠ 0) (table : T.map embed = z • Q) :
    ∃ s : K, s ≠ 0 ∧ T.map embed = embed s • Q := by
  obtain ⟨i, j, live⟩ : ∃ i j, Q i j ≠ 0 := by
    by_contra! zero
    exact nonzero (Matrix.ext zero)
  have entry := congrArg (fun M : Matrix I I ℂ => M i j) table
  have tLive : embed (T i j) ≠ 0 := by
    change embed (T i j) = z * Q i j at entry
    rw [entry]
    exact mul_ne_zero zLive live
  have equation : (T*T).map embed = z • T.map embed := by
    rw [Matrix.map_mul, table, Matrix.smul_mul, Matrix.mul_smul, projection.eq, smul_smul]
  have h := congrArg (fun M : Matrix I I ℂ => M i j) equation
  let s := (T*T) i j / T i j
  have read : embed s = z := by
    change embed ((T*T) i j) = z * embed (T i j) at h
    change embed ((T*T) i j / T i j) = z
    rw [map_div₀, h, mul_div_cancel_right₀ _ tLive]
  exact ⟨s, (map_ne_zero embed).mp (read.symm ▸ zLive), by rwa [read]⟩

/-- The rotated positive channel is proportional to an actual
orthogonal projection in the original ordinary palette. -/
theorem OrderedTensorLibrary.exists_choiProjection
    {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}
    (A : Matrix Pair Pair ℂ) (placement : L.PairPlacement embed A)
    (kraus : ∃ (I : Type) (_ : Fintype I) (U : Matrix Pair I ℂ) (mass : ℕ),
      A = normalizedGramChannel U mass)
    (nonzero : A ≠ 0)
    (finite : (projectiveRay K '' L.values 4).Finite) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ Q : Matrix Pair Pair ℂ, Q.IsHermitian ∧ IsIdempotentElem Q ∧
      Q ≠ 0 ∧ adjacentChoiOperator A = (μ : ℂ) • Q ∧ L.PairPlacement embed Q := by
  have rotated := placement.adjacentChoi
  have rays := rotated.finite_powerRays finite
  have live : adjacentChoiOperator A ≠ 0 := by
    intro zero
    apply nonzero
    exact adjacentChoiOperator_injective (zero.trans
      (show adjacentChoiOperator (0 : Matrix Pair Pair ℂ) = 0 from rfl).symm)
  have psd : (adjacentChoiOperator A).PosSemidef := by
    obtain ⟨I, _, U, m, h⟩ := kraus
    rw [h]
    exact adjacentChoiOperator_normalizedGramChannel_posSemidef U m
  obtain ⟨μ, positive, Q, herm, projection, qLive, eq⟩ :=
    exists_projector_of_finite_psd_powerRays _ psd live rays
  obtain ⟨T, actual, s, sLive, read⟩ := rotated
  have qRead : T.map embed = (embed s * (μ : ℂ)) • Q.submatrix number number := by
    rw [read, eq]
    change embed s • ((μ : ℂ) • Q.submatrix number number) = _
    rw [smul_smul]
  have qProj : IsIdempotentElem (Q.submatrix number number) := by
    change Q.submatrix number number * Q.submatrix number number = Q.submatrix number number
    rw [Matrix.submatrix_mul_equiv, projection.eq]
  have qLive' : Q.submatrix number number ≠ 0 := by
    intro zero
    apply qLive
    ext a b
    apply congrArg (fun M : Matrix Slots Slots ℂ => M ((finTwoArrowEquiv C).symm a) ((finTwoArrowEquiv C).symm b)) at zero
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.zero_apply] using zero
  obtain ⟨u, uLive, normalized⟩ := exact_projection_multiplier embed T _
    qLive' qProj _ (mul_ne_zero ((map_ne_zero embed).mpr sLive) (Complex.ofReal_ne_zero.mpr positive.ne')) qRead
  exact ⟨μ, positive, Q, herm, projection, qLive, eq, T, actual, u, uLive, normalized⟩

end SymPlGH
