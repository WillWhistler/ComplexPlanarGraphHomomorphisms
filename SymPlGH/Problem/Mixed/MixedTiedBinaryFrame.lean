module

public import SymPlGH.Problem.Tied.TiedLogFieldedComponent
public import SymPlGH.Problem.ReflectedClassStrictPositiveTests

@[expose] public section

attribute [local simp] Function.swap

/-!
# Tied binary frames from a paid strict class return

The frame consists of the original exact mixed gadget values
after taking polynomial closure. Its component decomposition
uses the common physical cube and all tied products, including
singular Fourier diagonals.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor)
open scoped Classical Matrix

variable {d : ℕ}
local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- If the uniform half Ising kernel lies in the all-ones component of the mixed frame, and every
    positive symmetric rational matrix in that component is a positive multiple of a rank-one
    tensor, then the mixed frame is the matrix set of a tied binary frame for some surjective
    grouping of the coordinates. -/
theorem exists_tiedBinaryFrame_of_mixedPositiveTests
    (F : ExactFieldPresentation) (neutral : Set (CubeMatrix d F.K))
    (ternary : Set ((Fin 3 → Cube d) → F.K))
    (half : uniformHalfIsingKernel F.K d ∈
      matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary))
    (chart : ∀ Q : CubeMatrix d ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈
        matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary) →
      ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y) :
    ∃ (g : ℕ) (group : Fin d → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧ frame.matrices = mixedFrame neutral ternary := by
  let : NumberField F.K := F.numberField
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  obtain ⟨g,ties,shape⟩ := exists_tiedLogChart_of_mixedPositiveTests F neutral ternary half chart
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
        complexMatrixClosure F.complexEmbedding
          (matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary)) ↔
      ∃ c β, (∀ i j, group i = group j → β i = β j) ∧ A = cubeDisagreementLog c β := by
    intro A
    simpa only [agrees] using shape A
  let X := mixedFrame neutral ternary
  let J := mixedFrame_ones neutral ternary
  let Y := matrixAllOnesComponent X J
  have hadamard : ∀ A ∈ X, ∀ B ∈ X, A ⊙ B ∈ X :=
    fun _ a _ b => mixedFrame_hadamard neutral ternary a b
  have closed : IsClosed X := isClosed_closure
  have dense : closure {A ∈ Y | IsPositiveRationalMatrix A} = Y :=
    closure_positiveRationalMatrices_allOnesComponent X
      {A | PlacedBinaryValue neutral ternary A} J closed hadamard subset_closure (fun _ h => h)
  let frame : TiedBinaryFrame group F.K := {
    matrices := X
    ones := J
    closed := closed
    cone := fun _ a c => mixedFrame_smul neutral ternary a c
    series := fun _ a _ b => mixedFrame_mul neutral ternary a b
    entrywise := hadamard
    component := exactComponent_iff_tiedFourier_of_positiveLogChart F.complexEmbedding Y
      (matrixAllOnesComponent_isClosed X J closed) dense group fieldShape
  }
  exact ⟨_,group,frame,onto,rfl⟩

end SymPlGH.IsingProbes
