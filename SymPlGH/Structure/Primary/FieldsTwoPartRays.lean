module

public import SymPlGH.Structure.Primary.FieldChainRays
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor
public import SymPlGH.Core.DoubleHadamardFactorOrthogonality

@[expose] public section

attribute [local simp] Function.swap

/-!
# The four-cycle rays of the moments

Lemma 10.5 from Lemma 10.3. On the row side the moment of degree `d` is the mark
`degreeResidue d` of the normalized palette, and `fourCycleRays_of_palette` applies to the
palette directly. On the column side it applies to the transposed palette, whose unmarked
rays at the binary row word are the unmarked rays of the palette at the binary column word
with the shores exchanged (`finite_unmarkedRays_transpose`). Together they give
`TwoPartRays` (`twoPartRays_of_palette`) and hence the `twoPart` law of `MomentLaws`
(`twoPart_of_palette`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData PlanarHom
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators Matrix

/-- **Finiteness of unmarked rays survives the shore exchange.** -/
theorem finite_unmarkedRays_transpose {l r n : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (word reversed : Fin n → Bool) (flip : ∀ i, reversed i = !word i)
    (finite : (ResidueBoundaryGadget.unmarkedRays R word).Finite) :
    (ResidueBoundaryGadget.unmarkedRays R.transpose reversed).Finite := by
  let transport (ray : Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :
      Submodule P.field.K ((Fin n → Fin r ⊕ Fin l) → P.field.K) :=
    ray.map (ResidueBoundaryGadget.swapTensorLinear P n)
  refine (finite.image transport).subset ?_
  rintro _ ⟨_, ⟨H, bare, live, rfl⟩, rfl⟩
  have back (i : Fin n) : word i = !reversed i := by rw [flip, Bool.not_not]
  let G : ResidueBoundaryGadget R word := H.swapShores back
  have tensors : ResidueBoundaryGadget.swapTensorLinear P n G.tensor = H.tensor := by
    funext colour
    exact H.swapShores_tensor back colour
  have nonzero : G.tensor ≠ 0 := fun zero => live (by
    rw [← tensors, zero, map_zero]
    rfl)
  have unmarked : G.UnmarkedTerminals := by
    constructor
    · rintro v ⟨i, hi⟩
      have swapped : (H.ports i).swap = Sum.inl v := hi
      exact bare.2 v ⟨i, by have h := congrArg Sum.swap swapped; rwa [Sum.swap_swap] at h⟩
    · rintro v ⟨i, hi⟩
      have swapped : (H.ports i).swap = Sum.inr v := hi
      exact bare.1 v ⟨i, by have h := congrArg Sum.swap swapped; rwa [Sum.swap_swap] at h⟩
  refine ⟨projectiveRay P.field.K G.tensor, ⟨G.tensor, ⟨G, unmarked, nonzero, rfl⟩, rfl⟩, ?_⟩
  change (projectiveRay P.field.K G.tensor).map (ResidueBoundaryGadget.swapTensorLinear P n) = _
  rw [projectiveRay_map, tensors]
  rfl

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]
  (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))

/-- The left fields are the normalized left moments. -/
theorem leftField_moment (d : ℕ) (i : Fin q) :
    D.normalizedCompletedPresentation.leftFields.get
      (Fin.cast D.normalizedCompleted_leftFields_length.symm (D.degreeResidue d)) i =
      D.normalizedMomentAt false d i := by
  change (List.ofFn D.normalizedLeftMoment).get
    (Fin.cast D.normalizedCompleted_leftFields_length.symm (D.degreeResidue d)) i =
    D.normalizedLeftMoment (D.degreeResidue d) i
  rw [List.get_ofFn]
  rfl

/-- The transposed left fields are the normalized right moments. -/
theorem transpose_leftField_moment (d : ℕ) (i : Fin q)
    (h : D.period = D.normalizedCompletedPresentation.transpose.leftFields.length) :
    D.normalizedCompletedPresentation.transpose.leftFields.get (Fin.cast h (D.degreeResidue d)) i =
      D.normalizedMomentAt true d i := by
  change (List.ofFn D.normalizedRightMoment).get (Fin.cast h (D.degreeResidue d)) i =
    D.normalizedRightMoment (D.degreeResidue d) i
  rw [List.get_ofFn]
  rfl

/-- **The four-cycle rays of all moments** from finite unmarked rays of the normalized
palette (for Lemma 10.5). -/
theorem twoPartRays_of_palette {A : Matrix (Fin m) (Fin m) F.K} {C : Matrix (Fin n) (Fin n) F.K}
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ i j, A i j ^ oddPeriod = 1) (Croot : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadamard : (C.map F.complexEmbedding).IsHadamard)
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (divides : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    TwoPartRays D row column oddRows oddColumns oddPeriod := by
  have : NeZero oddPeriod := ⟨oddPeriodOdd.pos.ne'⟩
  have hco : Nat.Coprime oddPeriod (2 ^ t) := Nat.Coprime.pow_right t (Nat.coprime_two_right.mpr oddPeriodOdd)
  have orders : D.gradeOrder ∣ oddPeriod * 2 ^ t := D.gradeOrder_dvd_period.trans divides
  constructor
  · intro d x
    have rays := fourCycleRays_of_palette D.normalizedCompletedPresentation D.normalizedCompletedPalette hco
      orders orders (Fin.cast D.normalizedCompleted_leftFields_length.symm (D.degreeResidue d))
      A C row column F.complexEmbedding (rowChart oddRows oddColumns) oddRows split Aroot Croot hadamard
      (fun a b => by simp only [rowChart, Equiv.symm_apply_apply]; exact read a b)
      (fun i => by rw [leftField_moment]; exact roots false d i) (finite 2 _) x
    convert rays using 1
    funext a
    simp only [chainWeight]
    rw [leftField_moment]
    rfl
  · intro d x
    let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
    have h : D.period = D.normalizedCompletedPresentation.transpose.leftFields.length :=
      D.normalizedCompleted_rightFields_length.symm
    have rays := fourCycleRays_of_palette D.normalizedCompletedPresentation.transpose
      D.normalizedCompletedPalette.transpose hco orders orders (Fin.cast h (D.degreeResidue d))
      Aᵀ Cᵀ column row F.complexEmbedding (columnChart oddRows oddColumns) oddColumns
      (fun i j => split j i) (fun i j => Aroot j i) (fun i j => Croot j i)
      hadamard.transpose
      (fun a b => by simp only [columnChart, Equiv.symm_apply_apply]; exact read b a)
      (fun i => by rw [transpose_leftField_moment D d i h]; exact roots true d i)
      (finite_unmarkedRays_transpose _ (fun _ : Fin 2 => false) _ (fun _ => rfl) (finite 2 _)) x
    convert rays using 1
    funext a
    simp only [chainWeight]
    congr 2
    exact (transpose_leftField_moment D d _ h).symm

/-- Roots of unity are unitary. -/
theorem mem_unitary_of_pow_eq_one {z : ℂ} {k : ℕ} (positive : 0 < k) (power : z ^ k = 1) :
    z ∈ unitary ℂ := by
  have norm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one power positive.ne'
  have unit : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm]
    simp
  exact Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans unit, unit⟩

/-- The odd factor of a split Hadamard block with root-of-unity factors is Hadamard. -/
theorem outer_isHadamard_of_split {A : Matrix (Fin m) (Fin m) F.K} {C : Matrix (Fin n) (Fin n) F.K}
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (positive : 0 < q)
    (coreHadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ i j, A i j ^ oddPeriod = 1) (Croot : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1) :
    Matrix.IsHadamard (fun i j => F.complexEmbedding (A i j)) := by
  let ι := F.complexEmbedding
  have : Nonempty (Fin m) := ⟨(row ⟨0, positive⟩).1⟩
  have : Nonempty (Fin n) := ⟨(row ⟨0, positive⟩).2⟩
  have full : (SymPlGH.CopyPartition.doubleHadamardTable (fun _ : Fin n => fun a b => ι (A a b))
      (fun _ : Fin m => fun x y => ι (C x y))).IsHadamard := by
    have := (Matrix.isHadamard_submatrix_equiv_iff row.symm column.symm).mpr coreHadamard
    convert this using 1
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [SymPlGH.CopyPartition.doubleHadamardTable, split, ι]
  exact (SymPlGH.CopyPartition.doubleHadamard_factors _ _ full
    (fun _ a b => mem_unitary_of_pow_eq_one oddPeriodOdd.pos (by rw [← map_pow, Aroot, map_one]))
    (fun _ x y => mem_unitary_of_pow_eq_one (Nat.two_pow_pos t)
      (by rw [← map_pow, Croot, map_one]))).1 (Classical.arbitrary _)

/-- **The `twoPart` law of Lemma 10.5** from finite unmarked rays of the
normalized palette and the support laws of Lemma 10.2. -/
theorem twoPart_of_palette_core {A : Matrix (Fin m) (Fin m) F.K} {C : Matrix (Fin n) (Fin n) F.K}
    {oddPeriod t : ℕ} (positive : 0 < q) (oddPeriodOdd : Odd oddPeriod)
    (coreHadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (split : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (Aroot : ∀ i j, A i j ^ oddPeriod = 1) (Croot : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadamard : (C.map F.complexEmbedding).IsHadamard) (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (divides : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite)
    (leftCoset : ∀ d b, CosetSupport oddRows (fun a => D.normalizedMomentAt false d (row.symm (a, b))))
    (rightCoset : ∀ d b, CosetSupport oddColumns (fun a => D.normalizedMomentAt true d (column.symm (a, b)))) :
    ∀ (side : Bool) (d : ℕ) (b : Fin n) (a a' : Fin m),
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 →
      D.normalizedMomentAt side d ((if side then column else row).symm (a', b)) ≠ 0 →
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ^ oddPeriod =
        D.normalizedMomentAt side d ((if side then column else row).symm (a', b)) ^ oddPeriod :=
  twoPart_of_rays D row column oddRows oddColumns oddPeriodOdd
    (outer_isHadamard_of_split D row column oddPeriodOdd positive coreHadamard split Aroot Croot)
    read odd roots leftCoset rightCoset
    (twoPartRays_of_palette D row column oddRows oddColumns oddPeriodOdd split Aroot Croot hadamard read
      divides roots finite)

end SymPlGH.Structure.Primary
