module

public import SymPlGH.Problem.AllOnesFrameComponent

/-!
# Trace absorption in a closed matrix frame

A nonzero pairing with the component through the entrywise identity
forces membership in that component when it also contains the series
identity. The proof uses the irreducibility of the scalar line and
of the two separate matrix arguments in a series sandwich.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Matrix

variable {X K : Type*} [Field K]

private theorem separates_outside_polynomialClosed {I : Type*}
    (S : Set (I → K)) (closed : polynomialClosure S = S) (x : I → K) (outside : x ∉ S) :
    ∃ p ∈ vanishingPolynomials S, MvPolynomial.eval x p ≠ 0 := by
  have h : x ∉ polynomialClosure S := by simpa only [closed] using outside
  rw [mem_polynomialClosure_iff] at h
  push Not at h
  exact h

private theorem constantCoordinates_isIrreducible {I : Type*} [Infinite K] :
    @IsIrreducible _ (affinePolynomialTopology I K)
      (Set.range (fun c : K => fun _ : I => c)) := by
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  let line := Set.range (fun c : K => fun _ : I => c)
  refine ⟨Set.range_nonempty _, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro S T closedS closedT covers
  by_contra! outside
  obtain ⟨s₀, ⟨s, rfl⟩, hs⟩ := Set.not_subset.mp outside.1
  obtain ⟨t₀, ⟨t, rfl⟩, ht⟩ := Set.not_subset.mp outside.2
  obtain ⟨p, hpS, hp⟩ := separates_outside_polynomialClosed S
    ((isClosed_affinePolynomialTopology_iff S).mp closedS) _ hs
  obtain ⟨q, hqT, hq⟩ := separates_outside_polynomialClosed T
    ((isClosed_affinePolynomialTopology_iff T).mp closedT) _ ht
  let along : MvPolynomial I K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have evaluates (r : MvPolynomial I K) (c : K) :
      (along r).eval c = MvPolynomial.eval (fun _ : I => c) r := by
    change Polynomial.evalRingHom c (along r) = _
    change Polynomial.evalRingHom c
      (MvPolynomial.eval₂Hom Polynomial.C (fun _ : I => Polynomial.X) r) = _
    rw [MvPolynomial.map_eval₂Hom]
    have coeff : (Polynomial.evalRingHom c).comp (Polynomial.C : K →+* Polynomial K) =
        RingHom.id K :=
      RingHom.ext (fun _ => Polynomial.eval_C)
    have arg : (Polynomial.evalRingHom c) (Polynomial.X : Polynomial K) = c :=
      Polynomial.eval_X
    rw [coeff, arg]
    rfl
  have pLive : along p ≠ 0 := by
    intro h
    exact hp (by rw [← evaluates p s, h, Polynomial.eval_zero])
  have qLive : along q ≠ 0 := by
    intro h
    exact hq (by rw [← evaluates q t, h, Polynomial.eval_zero])
  have pointwise (c : K) : (along p * along q).eval c = (0 : Polynomial K).eval c := by
    rcases covers (show (fun _ : I => c) ∈ line from ⟨c, rfl⟩) with a | b
    · rw [Polynomial.eval_mul, evaluates p c, hpS _ a, zero_mul, Polynomial.eval_zero]
    · rw [Polynomial.eval_mul, evaluates q c, hqT _ b, mul_zero, Polynomial.eval_zero]
  have infinitelyMany : Set.Infinite {c : K |
      (along p * along q).eval c = (0 : Polynomial K).eval c} := by
    rw [show {c : K | (along p * along q).eval c = (0 : Polynomial K).eval c} = Set.univ from
      Set.eq_univ_of_forall pointwise]
    exact Set.infinite_univ
  exact (mul_ne_zero pLive qLive) (Polynomial.eq_of_infinite_eval_eq _ _ infinitelyMany)

private theorem frameScalarLine_isIrreducible [Infinite K] :
    @IsIrreducible _ (matrixFrameTopology X K)
      (Set.range (fun c : K => c • (frameOnes : Matrix X X K))) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let f := (matrixCoordinatesEquiv (X := X) (F := K)).symm
  have continuous : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous ((matrixCoordinatesEquiv (X := X) (F := K)) ∘ f)
    simpa only [f, Equiv.self_comp_symm] using
      (continuous_id : Continuous (id : (X × X → K) → _))
  have result := (constantCoordinates_isIrreducible (I := X × X) (K := K)).image
    f continuous.continuousOn
  have imageEq :
      f '' Set.range (fun c : K => fun _ : X × X => c) =
        Set.range (fun c : K => c • (frameOnes : Matrix X X K)) := by
    rw [← Set.range_comp]
    congr 1
    funext c i j
    change c = c * 1
    rw [mul_one]
  rwa [imageEq] at result

/-- Transposition is continuous in the matrix frame topology. -/
theorem matrixFrame_transpose_continuous :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K)
      (Matrix.transpose : Matrix X X K → Matrix X X K) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let p : X × X → MvPolynomial (X × X) K := fun ij => MvPolynomial.X (ij.2, ij.1)
  apply continuous_induced_rng.mpr
  have continuous := (polynomialTupleMap_continuous p).comp
    (continuous_induced_dom : Continuous (matrixCoordinates (X := X) (F := K)))
  convert continuous using 1
  funext A ij
  simp [p, polynomialTupleMap, matrixCoordinates, Matrix.transpose_apply]

/-- Transpose keeps the irreducible component through the
entrywise identity. -/
theorem matrixAllOnesComponent_transpose
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (transpose : ∀ A ∈ F, Aᵀ ∈ F)
    {A : Matrix X X K} (mem : A ∈ matrixAllOnesComponent F ones) :
    Aᵀ ∈ matrixAllOnesComponent F ones := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let Y := matrixAllOnesComponent F ones
  let Z := Matrix.transpose '' Y
  have sub : Z ⊆ F := by
    rintro _ ⟨B, hB, rfl⟩
    exact transpose _ (matrixAllOnesComponent_subset F ones hB)
  have irred : @IsIrreducible _ (matrixFrameTopology X K) Z :=
    (matrixAllOnesComponent_isIrreducible F ones).image _
      matrixFrame_transpose_continuous.continuousOn
  have hasOnes : frameOnes ∈ Z :=
    ⟨frameOnes, frameOnes_mem_matrixAllOnesComponent F ones, rfl⟩
  exact subset_matrixAllOnesComponent F ones hadamard Z sub irred hasOnes ⟨A, mem, rfl⟩

/-- The scalar line belongs to the all-ones component of a cone. -/
theorem smul_frameOnes_mem_matrixAllOnesComponent [Infinite K]
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (cone : ∀ A ∈ F, ∀ c : K, c • A ∈ F) (c : K) :
    c • frameOnes ∈ matrixAllOnesComponent F ones := by
  let line := Set.range (fun c : K => c • (frameOnes : Matrix X X K))
  have subset : line ⊆ F := by rintro _ ⟨a, rfl⟩; exact cone _ ones a
  have unit : frameOnes ∈ line := ⟨1, one_smul _ _⟩
  exact subset_matrixAllOnesComponent F ones hadamard line subset
    frameScalarLine_isIrreducible unit ⟨c, rfl⟩

/-- In characteristic zero the all-ones component is closed
under series product. The normalized scalar copy of all ones
makes the product image contain the chosen base point. -/
theorem matrixAllOnesComponent_mul [Fintype X] [Nonempty X] [CharZero K]
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (series : ∀ A ∈ F, ∀ B ∈ F, A * B ∈ F)
    (cone : ∀ A ∈ F, ∀ c : K, c • A ∈ F)
    {A B : Matrix X X K} (memA : A ∈ matrixAllOnesComponent F ones)
    (memB : B ∈ matrixAllOnesComponent F ones) :
    A * B ∈ matrixAllOnesComponent F ones := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let Y := matrixAllOnesComponent F ones
  let : IrreducibleSpace Y :=
    isIrreducible_iff_irreducibleSpace.mp (matrixAllOnesComponent_isIrreducible F ones)
  let product (a b : Y) := a.val * b.val
  let Z := Set.range (Function.uncurry product)
  have sub : Z ⊆ F := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact series _ (matrixAllOnesComponent_subset F ones a.property)
      _ (matrixAllOnesComponent_subset F ones b.property)
  have irred : IsIrreducible Z := isIrreducible_range_uncurry_of_continuous_slices product
    (fun b => (matrixFrame_mul_right_continuous b.val).comp continuous_subtypeVal)
    (fun a => (matrixFrame_mul_left_continuous a.val).comp continuous_subtypeVal)
  have nonzero : (Fintype.card X : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hasOnes : frameOnes ∈ Z := by
    refine ⟨(⟨frameOnes, frameOnes_mem_matrixAllOnesComponent F ones⟩,
      ⟨(Fintype.card X : K)⁻¹ • frameOnes,
        smul_frameOnes_mem_matrixAllOnesComponent F ones hadamard cone _⟩), ?_⟩
    ext i j
    simp [product, Function.uncurry, Matrix.mul_apply, frameOnes, nsmul_eq_mul, nonzero]
  exact subset_matrixAllOnesComponent F ones hadamard Z sub irred hasOnes
    ⟨(⟨A, memA⟩, ⟨B, memB⟩), rfl⟩

variable [Fintype X] [DecidableEq X] [Infinite K]

omit [DecidableEq X] [Infinite K] in
private theorem frameOnes_mul_mul_frameOnes (Z : Matrix X X K) :
    frameOnes * Z * frameOnes = (∑ i, ∑ j, Z i j) • frameOnes := by
  ext x y
  simp only [Matrix.mul_apply, frameOnes, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_comm

private theorem matrixAllOnesComponent_absorb_of_sum_ne_zero
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (cone : ∀ A ∈ F, ∀ c : K, c • A ∈ F)
    (series : ∀ A ∈ F, ∀ B ∈ F, A * B ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (identity : (1 : Matrix X X K) ∈ matrixAllOnesComponent F ones)
    (Z : Matrix X X K) (hZ : Z ∈ F) (sumNe : (∑ i, ∑ j, Z i j) ≠ 0) :
    Z ∈ matrixAllOnesComponent F ones := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let Y := matrixAllOnesComponent F ones
  have Ysub : Y ⊆ F := matrixAllOnesComponent_subset F ones
  have JY : frameOnes ∈ Y := frameOnes_mem_matrixAllOnesComponent F ones
  let c : K := ∑ i, ∑ j, Z i j
  have lineSub : Set.range (fun z : K => z • (frameOnes : Matrix X X K)) ⊆ F := by
    rintro _ ⟨z, rfl⟩
    exact cone _ ones z
  have lineContains : frameOnes ∈ Set.range (fun z : K => z • (frameOnes : Matrix X X K)) :=
    ⟨1, one_smul _ _⟩
  have lineInY := subset_matrixAllOnesComponent F ones hadamard _ lineSub
    frameScalarLine_isIrreducible lineContains
  let : IrreducibleSpace Y := isIrreducible_iff_irreducibleSpace.mp
    (matrixAllOnesComponent_isIrreducible F ones)
  let sand (A B : Y) : Matrix X X K := A.val * Z * B.val
  have left (B : Y) : Continuous (fun A => sand A B) :=
    (matrixFrame_mul_right_continuous B.val).comp
      ((matrixFrame_mul_right_continuous Z).comp continuous_subtypeVal)
  have right (A : Y) : Continuous (sand A) :=
    (matrixFrame_mul_left_continuous (A.val * Z)).comp continuous_subtypeVal
  have hsub : Set.range (Function.uncurry sand) ⊆ F := by
    rintro _ ⟨⟨A, B⟩, rfl⟩
    exact series _ (series _ (Ysub A.property) _ hZ) _ (Ysub B.property)
  have J : frameOnes ∈ Set.range (Function.uncurry sand) := by
    refine ⟨(⟨c⁻¹ • frameOnes, lineInY ⟨c⁻¹, rfl⟩⟩, ⟨frameOnes, JY⟩), ?_⟩
    change (c⁻¹ • (frameOnes : Matrix X X K)) * Z * frameOnes = frameOnes
    rw [Matrix.smul_mul, Matrix.smul_mul, frameOnes_mul_mul_frameOnes]
    change c⁻¹ • (c • (frameOnes : Matrix X X K)) = _
    rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ sumNe, one_smul]
  apply subset_matrixAllOnesComponent F ones hadamard _ hsub
    (isIrreducible_range_uncurry_of_continuous_slices sand left right) J
  refine ⟨(⟨1, identity⟩, ⟨1, identity⟩), ?_⟩
  change (1 : Matrix X X K) * Z * 1 = Z
  simp

omit [DecidableEq X] [Infinite K] in
private theorem matrixFrame_pairingZero_isClosed (Z : Matrix X X K) :
    @IsClosed _ (matrixFrameTopology X K) {A : Matrix X X K | (∑ i, ∑ j, A i j * Z i j) = 0} := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let p : MvPolynomial (X × X) K := ∑ i, ∑ j,
    MvPolynomial.X (i, j) * MvPolynomial.C (Z i j)
  have isClosed : IsClosed {a : X × X → K | MvPolynomial.eval a p = 0} :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_zeroLocus p)
  have preimage := isClosed.preimage
    (continuous_induced_dom : Continuous (matrixCoordinates (X := X) (F := K)))
  simpa [p, matrixCoordinates] using preimage

/-- Pairing nontrivially with a member of the component containing
both identities forces membership in that component. -/
theorem matrixAllOnesComponent_absorb_of_pairing_ne_zero
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (closed : @IsClosed _ (matrixFrameTopology X K) F)
    (cone : ∀ A ∈ F, ∀ c : K, c • A ∈ F)
    (series : ∀ A ∈ F, ∀ B ∈ F, A * B ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (identity : (1 : Matrix X X K) ∈ matrixAllOnesComponent F ones)
    (Z : Matrix X X K) (hZ : Z ∈ F)
    (L : Matrix X X K) (hL : L ∈ matrixAllOnesComponent F ones)
    (pairing : (∑ i, ∑ j, L i j * Z i j) ≠ 0) :
    Z ∈ matrixAllOnesComponent F ones := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let Y := matrixAllOnesComponent F ones
  have Ysub : Y ⊆ F := matrixAllOnesComponent_subset F ones
  let accepted : Set (Matrix X X K) := {A | A ⊙ Z ∈ Y}
  let zero_pair : Set (Matrix X X K) := {A | (∑ i, ∑ j, A i j * Z i j) = 0}
  have acceptedClosed : IsClosed accepted :=
    (matrixAllOnesComponent_isClosed F ones closed).preimage
      (matrixFrame_hadamard_right_continuous Z)
  have zeroPairClosed : IsClosed zero_pair := matrixFrame_pairingZero_isClosed Z
  have cover : Y ⊆ accepted ∪ zero_pair := by
    intro A hA
    by_cases zero : A ∈ zero_pair
    · exact Or.inr zero
    · exact Or.inl (matrixAllOnesComponent_absorb_of_sum_ne_zero F ones cone series
        hadamard identity (A ⊙ Z) (hadamard _ (Ysub hA) _ hZ) zero)
  have choice := (isPreirreducible_iff_isClosed_union_isClosed.mp
    (matrixAllOnesComponent_isIrreducible F ones).isPreirreducible)
    accepted zero_pair acceptedClosed zeroPairClosed cover
  have testOutside : L ∉ zero_pair := pairing
  have chosen := choice.resolve_right (fun all => testOutside (all hL))
  have membership := chosen (frameOnes_mem_matrixAllOnesComponent F ones)
  change frameOnes ⊙ Z ∈ Y at membership
  convert membership using 1
  ext i j
  simp [frameOnes]

/-- A nonzero trace is the pairing with the series identity. -/
theorem matrixAllOnesComponent_absorb_of_trace_ne_zero
    (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (closed : @IsClosed _ (matrixFrameTopology X K) F)
    (cone : ∀ A ∈ F, ∀ c : K, c • A ∈ F)
    (series : ∀ A ∈ F, ∀ B ∈ F, A * B ∈ F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (identity : (1 : Matrix X X K) ∈ matrixAllOnesComponent F ones)
    (Z : Matrix X X K) (hZ : Z ∈ F) (traceNe : Z.trace ≠ 0) :
    Z ∈ matrixAllOnesComponent F ones := by
  apply matrixAllOnesComponent_absorb_of_pairing_ne_zero F ones closed cone series hadamard
    identity Z hZ 1 identity
  have paired : (∑ i, ∑ j, (1 : Matrix X X K) i j * Z i j) = Z.trace := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  exact paired ▸ traceNe

end SymPlGH.TwoSorted
