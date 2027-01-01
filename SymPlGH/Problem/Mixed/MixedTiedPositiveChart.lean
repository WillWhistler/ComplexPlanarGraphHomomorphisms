module

public import SymPlGH.Problem.Tied.TiedCubePositiveChart
public import SymPlGH.Problem.Paid.PaidStrictMixedPositiveTests

/-!
# The positive tied chart of the mixed cofacial component

The exact-field rational tests extend to the complex closure
of the same component. The uniformly contracting return has
active logarithmic parameters at every physical axis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.GHStatement SymPlGH
open PlanarHom.Boolean (Cube tensor)
open scoped Classical Matrix

variable {d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- The same physical cube of the positive symmetric rational
tests reads every positive matrix in the mixed component,
with one independent log parameter per tie group. -/
theorem exists_tiedLogChart_of_mixedPositiveTests
    (F : ExactFieldPresentation) (neutral : Set (CubeMatrix d F.K))
    (ternary : Set ((Fin 3 → Cube d) → F.K))
    (half : uniformHalfIsingKernel F.K d ∈
      matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary))
    (chart : ∀ Q : CubeMatrix d ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈
        matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary) →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y) :
    ∃ (g : ℕ) (group : Fin d → Fin g), ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈
        complexMatrixClosure F.complexEmbedding
          (matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary)) ↔
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β := by
  let _ : NumberField F.K := F.numberField
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  let : TopologicalSpace (CubeMatrix d ℂ) := matrixFrameTopology (Cube d) ℂ
  let D := mixedFrame neutral ternary
  let Y := matrixAllOnesComponent D (mixedFrame_ones neutral ternary)
  let φ := F.complexEmbedding
  let Z := complexMatrixClosure φ Y
  have entrywise : ∀ A ∈ D, ∀ B ∈ D, A ⊙ B ∈ D :=
    fun _ a _ b => mixedFrame_hadamard neutral ternary a b
  have series : ∀ A ∈ D, ∀ B ∈ D, A * B ∈ D :=
    fun _ a _ b => mixedFrame_mul neutral ternary a b
  have trans : ∀ A ∈ D, Aᵀ ∈ D := fun _ a => mixedFrame_transpose neutral ternary a
  have cone : ∀ A ∈ D, ∀ c : F.K, c • A ∈ D := fun _ a c => mixedFrame_smul neutral ternary a c
  have hOne := mixedFrame_ones neutral ternary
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
    closure_positiveRationalMatrices_allOnesComponent D
      {A | PlacedBinaryValue neutral ternary A} hOne isClosed_closure entrywise
      (@subset_closure _ (matrixFrameTopology (Cube d) F.K) _)
      (fun _ member => member)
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

end SymPlGH.IsingProbes
