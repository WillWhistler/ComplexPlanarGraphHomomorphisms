module

public import SymPlGH.Paper.NoMirrorGadgetFrame
public import SymPlGH.Hardness.Sorted.FrameClassify

/-!
# The gadget binaries and the all-ones component of their frame

The binary gadget values of a palette without conjugate mirrors
(`frameActual`); their frame is the closure of them
(`frameZero_subset_closure_actual`), and its all-ones component lies in the
all-ones component of the mixed frame of finitely many of them
(`exists_mixed_allOnes`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.NoMirror

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.PumpOne
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.IsingProbes SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor)
open PlanarHom.Structures Cycles SymPlGH
open scoped Classical Matrix

variable {e : ℕ}


local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- The binary gadget values of a palette, as exact tables. -/
def frameActual (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    Set (CubeMatrix e F.K) :=
  {A | binCoord A ∈ tiedFreeReps F pal 2}

theorem frameActual_subset (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    frameActual F pal ⊆ frameZero F pal :=
  fun _ h => subset_polynomialClosure _ h

/-- **The frame of the gadget binaries is the closure of the gadget binaries.** -/
theorem frameZero_subset_closure_actual (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    frameZero F pal ⊆ @closure _ (matrixFrameTopology (Cube e) F.K) (frameActual F pal) := by
  intro A hA
  let coord : Cube e × Cube e → MvPolynomial (List (Cube e)) F.K :=
    fun p => MvPolynomial.X [p.1, p.2]
  have hmap : ∀ B : CubeMatrix e F.K, polynomialTupleMap coord (binCoord B) = matrixCoordinates B := by
    intro B; funext p; simp [polynomialTupleMap, coord, binCoord, matrixCoordinates]
  have hreps : tiedFreeReps F pal 2 = binCoord '' frameActual F pal := by
    ext c
    constructor
    · intro hc
      obtain ⟨f, hf, hcf⟩ := id hc
      refine ⟨(Matrix.of fun x y => c [x, y] : CubeMatrix e F.K), ?_, binCoord_of_rep hcf⟩
      show binCoord (Matrix.of fun x y => c [x, y] : CubeMatrix e F.K) ∈ tiedFreeReps F pal 2
      rw [binCoord_of_rep hcf]; exact ⟨f, hf, hcf⟩
    · rintro ⟨B, hB, rfl⟩; exact hB
  have step := polynomialTupleMap_closure_image coord (tiedFreeReps F pal 2) ⟨_, hA, rfl⟩
  rw [hmap, hreps, Set.image_image] at step
  simp only [hmap] at step
  let tM : TopologicalSpace (CubeMatrix e F.K) := matrixFrameTopology (Cube e) F.K
  let tA : TopologicalSpace (Cube e × Cube e → F.K) := affinePolynomialTopology (Cube e × Cube e) F.K
  have ind : Topology.IsInducing (matrixCoordinates : CubeMatrix e F.K → Cube e × Cube e → F.K) :=
    ⟨rfl⟩
  rw [ind.closure_eq_preimage_closure_image, Set.mem_preimage, affinePolynomialTopology_closure_eq]
  exact step


/-- **The all-ones component of the frame of the gadget binaries lies in the all-ones
component of the mixed frame of finitely many gadget binaries.** -/
theorem exists_mixed_allOnes (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    ∃ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) ∧
      matrixAllOnesComponent (frameZero F pal) frameZero_ones ⊆
        matrixAllOnesComponent
          (mixedFrame {A | ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ M l = A}
            (Set.range (Code.cycleTable M (Fin.elim0 : Fin 0 → Fin 3 → Fin b))))
          (mixedFrame_ones _ _) := by
  let _ : NumberField F.K := F.numberField
  obtain ⟨N, -, T, hY, -⟩ := exists_finite_hadamard_generators_allOnesComponent
    (frameZero F pal) (frameActual F pal) frameZero_ones frameZero_isClosed
    (fun _ a _ b => frameZero_hadamard a b) (frameActual_subset F pal)
    (frameZero_subset_closure_actual F pal)
  let idx : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let M : Fin (Fintype.card T) → CubeMatrix e F.K :=
    fun l => Matrix.of fun x y => (((idx l).val.val (x, y) : F.Kˣ) : F.K)
  have hM : ∀ l, M l ∈ frameActual F pal ∧
      M l ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones := by
    intro l
    obtain ⟨A, ⟨hAY, hAR⟩, hA⟩ := (idx l).val.property
    have : M l = A := by
      ext x y
      have := congrFun hA (x, y)
      simpa [M, unitTupleValues, matrixCoordinates] using this.symm
    rw [this]; exact ⟨hAR, hAY⟩
  refine ⟨_, M, fun l => (hM l).1, ?_⟩
  set G := mixedFrame {A | ∃ l, (fun _ : Fin (Fintype.card T) => (0 : ℤ)) l = 0 ∧ M l = A}
    (Set.range (Code.cycleTable M (Fin.elim0 : Fin 0 → Fin 3 → Fin (Fintype.card T)))) with hG
  apply subset_matrixAllOnesComponent G (mixedFrame_ones _ _) (fun _ a _ b => mixedFrame_hadamard _ _ a b)
  · intro A hA
    have hc := (hY A).mp hA
    -- the generators are placed values
    have gens : finiteHadamardPowers (fun a : T => unitTupleValues (a.val.val ^ N)) ⊆
        matrixCoordinates '' {B | PlacedBinaryValue
          {A | ∃ l, (fun _ : Fin (Fintype.card T) => (0 : ℤ)) l = 0 ∧ M l = A}
          (Set.range (Code.cycleTable M (Fin.elim0 : Fin 0 → Fin 3 → Fin (Fintype.card T)))) B} := by
      rintro _ ⟨pw, rfl⟩
      refine ⟨_, placed_prod_pow M (fun _ => 0) (fun _ => rfl) _ (fun l => N * pw (idx l)), ?_⟩
      funext i
      simp only [matrixCoordinates, Matrix.of_apply, M, unitTupleValues]
      rw [← idx.prod_comp]
      simp [pow_mul]
    have hc' := polynomialClosure_mono gens hc
    let tM : TopologicalSpace (CubeMatrix e F.K) := matrixFrameTopology (Cube e) F.K
    let tA : TopologicalSpace (Cube e × Cube e → F.K) :=
      affinePolynomialTopology (Cube e × Cube e) F.K
    have ind : Topology.IsInducing (matrixCoordinates : CubeMatrix e F.K → Cube e × Cube e → F.K) :=
      ⟨rfl⟩
    rw [hG]
    show A ∈ @closure _ tM _
    rw [ind.closure_eq_preimage_closure_image, Set.mem_preimage,
      affinePolynomialTopology_closure_eq]
    exact hc'
  · exact matrixAllOnesComponent_isIrreducible _ _
  · exact frameOnes_mem_matrixAllOnesComponent _ _

end SymPlGH.Hardness.Sorted.Cycles.NoMirror
