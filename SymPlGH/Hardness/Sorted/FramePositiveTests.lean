module

public import SymPlGH.Problem.Mixed.MixedTiedPositiveChart
public import SymPlGH.Problem.Mixed.MixedTiedBinaryFrame
public import SymPlGH.Structure.Frame.Theorem

@[expose] public section

attribute [local simp] Function.swap

/-!
# Tied binary frames of a closed frame from positive tests

Theorem 21.8, in the form used for the classes of Cycles: the
classification of the all-ones component (`TiedBinaryFrame`) holds for
any closed set `D` of binaries over the exact field that contains the
all-ones table and is stable under entrywise products, products,
transposition and scalars, given the uniform half Ising point in its
component (`half`) and the positive tests (`chart`: a positive symmetric
rational table in the component is a positive multiple of a product
Ising table). The mixed versions are the case of the mixed cofacial frame.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.GHStatement SymPlGH
open PlanarHom.Boolean (Cube tensor)
open scoped Classical Matrix

variable {d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- The same physical cube of the positive symmetric rational
tests reads every positive matrix in the all-ones component of any
closed frame containing the all-ones table and stable under the frame
operations, with one independent log parameter per tie group. -/
theorem exists_tiedLogChart_of_positiveTests
    (F : ExactFieldPresentation) (D : Set (CubeMatrix d F.K)) (hOne : frameOnes ∈ D)
    (closed : @IsClosed _ (matrixFrameTopology (Cube d) F.K) D)
    (entrywise : ∀ A ∈ D, ∀ B ∈ D, A ⊙ B ∈ D) (series : ∀ A ∈ D, ∀ B ∈ D, A * B ∈ D)
    (trans : ∀ A ∈ D, Aᵀ ∈ D) (cone : ∀ A ∈ D, ∀ c : F.K, c • A ∈ D)
    (half : uniformHalfIsingKernel F.K d ∈ matrixAllOnesComponent D hOne)
    (chart : ∀ Q : CubeMatrix d ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent D hOne →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y) :
    ∃ (g : ℕ) (group : Fin d → Fin g), ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈
        complexMatrixClosure F.complexEmbedding (matrixAllOnesComponent D hOne) ↔
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β := by
  let _ : NumberField F.K := F.numberField
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  let : TopologicalSpace (CubeMatrix d ℂ) := matrixFrameTopology (Cube d) ℂ
  let Y := matrixAllOnesComponent D hOne
  let φ := F.complexEmbedding
  let Z := complexMatrixClosure φ Y
  have one : frameOnes ∈ Y := frameOnes_mem_matrixAllOnesComponent D hOne
  have parallelY : ∀ A ∈ Y, ∀ B ∈ Y, A ⊙ B ∈ Y :=
    fun _ a _ b => matrixAllOnesComponent_hadamard D hOne entrywise a b
  have seriesY : ∀ A ∈ Y, ∀ B ∈ Y, A * B ∈ Y :=
    fun _ a _ b => matrixAllOnesComponent_mul D hOne entrywise series cone a b
  have transY : ∀ A ∈ Y, Aᵀ ∈ Y :=
    fun _ a => matrixAllOnesComponent_transpose D hOne entrywise trans a
  have scaleY (c : F.K) : c • frameOnes ∈ Y :=
    smul_frameOnes_mem_matrixAllOnesComponent D hOne entrywise cone c
  have dense : @closure _ (matrixFrameTopology (Cube d) F.K)
      {A ∈ Y | IsPositiveRationalMatrix A} = Y :=
    closure_positiveRationalMatrices_allOnesComponent D D hOne closed entrywise
      (fun _ member => member) (@subset_closure _ (matrixFrameTopology (Cube d) F.K) _)
  have oneZ : frameOnes ∈ Z := by
    have read : (frameOnes : CubeMatrix d F.K).map φ = frameOnes := by
      ext i j
      exact map_one φ
    exact read ▸ map_mem_complexMatrixClosure φ one
  have strict : ∃ u : Fin d → ℝ, (∀ i, u i ≠ 0) ∧ expIsingTable u ∈ matrixCoordinates '' Z := by
    refine ⟨fun _ => Real.log (1 / 2),fun _ => (Real.log_neg (by norm_num) (by norm_num)).ne,
      (uniformHalfIsingKernel F.K d).map φ,map_mem_complexMatrixClosure φ half,?_⟩
    funext p
    have read : Real.exp ∘ (fun _ : Fin d => Real.log (1 / 2)) = fun _ => (1 / 2 : ℝ) :=
      funext (fun _ => Real.exp_log (by norm_num))
    rw [expIsingTable,read]
    exact uniformHalfIsingKernel_embed F p.1 p.2
  exact exists_tiedLogChart_of_positiveSymmetricChart Z isClosed_closure oneZ
    (fun _ a _ b => complexMatrixClosure_hadamard φ parallelY a b)
    (fun _ a _ b => complexMatrixClosure_mul φ seriesY a b)
    (fun _ a => complexMatrixClosure_transpose φ transY a)
    (fun _ a c => complexMatrixClosure_smul φ parallelY scaleY a c) strict
    (positiveRealSymmetricTensor_of_fieldClosedTests φ Y dense parallelY transY chart)

/-- **The tied binary frame of a closed frame** from the uniform half
point and the positive tests. -/
theorem exists_tiedBinaryFrame_of_positiveTests
    (F : ExactFieldPresentation) (D : Set (CubeMatrix d F.K)) (hOne : frameOnes ∈ D)
    (closed : @IsClosed _ (matrixFrameTopology (Cube d) F.K) D)
    (entrywise : ∀ A ∈ D, ∀ B ∈ D, A ⊙ B ∈ D) (series : ∀ A ∈ D, ∀ B ∈ D, A * B ∈ D)
    (trans : ∀ A ∈ D, Aᵀ ∈ D) (cone : ∀ A ∈ D, ∀ c : F.K, c • A ∈ D)
    (half : uniformHalfIsingKernel F.K d ∈ matrixAllOnesComponent D hOne)
    (chart : ∀ Q : CubeMatrix d ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent D hOne →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y) :
    ∃ (g : ℕ) (group : Fin d → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧ frame.matrices = D := by
  let : NumberField F.K := F.numberField
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  obtain ⟨g,ties,shape⟩ := exists_tiedLogChart_of_positiveTests F D hOne closed entrywise series
    trans cone half chart
  let S := Set.range ties
  let I := Fintype.equivFin S
  let group (i : Fin d) := I ⟨ties i,Set.mem_range_self i⟩
  have onto : Function.Surjective group := by
    intro j
    obtain ⟨a,read⟩ := I.surjective j
    obtain ⟨i,hi⟩ := a.property
    refine ⟨i,?_⟩
    rw [← read]
    exact congrArg I (Subtype.ext hi)
  have agrees (i j : Fin d) : group i = group j ↔ ties i = ties j :=
    ⟨fun h => congrArg Subtype.val (I.injective h),fun h => congrArg I (Subtype.ext h)⟩
  have fieldShape : ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈
        complexMatrixClosure F.complexEmbedding (matrixAllOnesComponent D hOne) ↔
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β := by
    intro A
    simpa only [agrees] using shape A
  let Y := matrixAllOnesComponent D hOne
  have dense : closure {A ∈ Y | IsPositiveRationalMatrix A} = Y :=
    closure_positiveRationalMatrices_allOnesComponent D D hOne closed entrywise
      (fun _ h => h) subset_closure
  let frame : TiedBinaryFrame group F.K := {
    matrices := D
    ones := hOne
    closed := closed
    cone := cone
    series := series
    entrywise := entrywise
    component := exactComponent_iff_tiedFourier_of_positiveLogChart F.complexEmbedding Y
      (matrixAllOnesComponent_isClosed D hOne closed) dense group fieldShape
  }
  exact ⟨_,group,frame,onto,rfl⟩

/-- **The uniform half point from a strict Ising point** of a closed
frame (Lemma 21.6 input step), for any closed frame with the frame
operations. -/
theorem uniformHalf_mem_component_of_strictPoint
    (F : ExactFieldPresentation) (D : Set (CubeMatrix d F.K)) (hOne : frameOnes ∈ D)
    (closed : @IsClosed _ (matrixFrameTopology (Cube d) F.K) D)
    (entrywise : ∀ A ∈ D, ∀ B ∈ D, A ⊙ B ∈ D) (seriesD : ∀ A ∈ D, ∀ B ∈ D, A * B ∈ D)
    (cone : ∀ A ∈ D, ∀ c : F.K, c • A ∈ D)
    (T : CubeMatrix d F.K) (member : T ∈ D)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    uniformHalfIsingKernel F.K d ∈ matrixAllOnesComponent D hOne := by
  let f := F.complexEmbedding
  let Z := complexMatrixClosure f D
  let S : Set (Cube d × Cube d → ℂ) := matrixCoordinates '' Z
  have closedS : polynomialClosure S = S := by
    change polynomialClosure (matrixCoordinates '' Z) = matrixCoordinates '' Z
    rw [matrixCoordinates_complexMatrixClosure]
    exact polynomialClosure_idempotent _
  have back {p : Cube d × Cube d → ℂ} (hp : p ∈ polynomialClosure S) :
      Matrix.of (fun x y => p (x, y)) ∈ Z := by
    rw [closedS] at hp
    obtain ⟨M, hM, rfl⟩ := hp
    exact hM
  have forth {M : CubeMatrix d ℂ} (hM : M ∈ Z) : matrixCoordinates M ∈ polynomialClosure S := by
    rw [closedS]
    exact ⟨M, hM, rfl⟩
  have onesZ : (frameOnes : CubeMatrix d F.K).map f ∈ Z := map_mem_complexMatrixClosure f hOne
  have ones : (1 : Cube d × Cube d → ℂ) ∈ polynomialClosure S := by
    have h := forth onesZ
    have e : matrixCoordinates ((frameOnes : CubeMatrix d F.K).map f) = 1 := by
      funext p
      simp [matrixCoordinates, frameOnes]
    rwa [e] at h
  have parallel : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S,
      A * B ∈ polynomialClosure S := by
    intro A hA B hB
    have h := forth (complexMatrixClosure_hadamard f entrywise (back hA) (back hB))
    convert h using 1
    funext p
    simp [matrixCoordinates, Matrix.hadamard]
  have series : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S,
      gridTableSeries A B ∈ polynomialClosure S := by
    intro A hA B hB
    have h := forth (complexMatrixClosure_mul f seriesD (back hA) (back hB))
    convert h using 1
    funext p
    simp [gridTableSeries, matrixCoordinates, Matrix.mul_apply]
  have scales : ∀ A ∈ polynomialClosure S, ∀ c : ℂ, c ≠ 0 →
      (fun p => c * A p) ∈ polynomialClosure S := by
    intro A hA c _
    have h := forth (complexMatrixClosure_smul f entrywise (fun c => cone _ hOne c) (back hA) c)
    convert h using 1
    funext p
    simp [matrixCoordinates]
  let u : Fin d → ℝ := fun j => Real.log (r j)
  have uRead : expIsingTable u = matrixCoordinates (T.map f) := by
    funext p
    have recovery : Real.exp ∘ u = r := funext fun j => Real.exp_log (strict j).1
    simp only [expIsingTable, recovery, matrixCoordinates, Matrix.map_apply]
    exact (read p.1 p.2).symm
  have uMem : expIsingTable u ∈ polynomialClosure S := by
    rw [uRead]
    exact forth (map_mem_complexMatrixClosure f member)
  obtain ⟨_, group, tied⟩ := exists_ties_for_expIsingClosure_core S ones parallel series scales u uMem
    (fun j => (Real.log_neg (strict j).1 (strict j).2).ne)
  let β : Fin d → ℝ := fun _ => Real.log (1 / 2)
  have halfMem := (tied β).mpr (fun _ _ _ => rfl)
  have halfRead : Matrix.of (fun x y => expIsingTable β (x, y)) =
      (uniformHalfIsingKernel F.K d).map f := by
    ext x y
    have recovery : Real.exp ∘ β = fun _ => 1 / 2 :=
      funext fun _ => Real.exp_log (by norm_num)
    simp only [Matrix.of_apply, expIsingTable, recovery, Matrix.map_apply]
    exact (uniformHalfIsingKernel_embed F x y).symm
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  have inW : uniformHalfIsingKernel F.K d ∈ D := by
    apply mem_of_map_mem_complexMatrixClosure f closed
    rw [← halfRead]
    exact back halfMem
  exact matrixAllOnesComponent_mem_of_positive_entries D hOne
    closed entrywise _ inW f _ (PlanarHom.Boolean.tensor_pos (fun _ => by norm_num))
    (uniformHalfIsingKernel_embed F)

end SymPlGH.IsingProbes
