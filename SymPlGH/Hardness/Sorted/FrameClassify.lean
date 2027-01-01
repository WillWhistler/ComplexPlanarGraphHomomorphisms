module

public import SymPlGH.Hardness.Sorted.FrameChart
public import SymPlGH.Hardness.Sorted.CyclesFrameClass
public import SymPlGH.Hardness.Sorted.PaletteAccess
public import SymPlGH.Structure.Frame.Theorem
public import SymPlGH.Problem.Actual.ActualBinaryProjectivePowers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The positive points of the tied-free frame are in the nonnegative class

Lemma 21.5 (Lemma 21.5 through the public oracle) at the frame of
the tied-free binaries of a palette (`frameZero F pal`, the frame of
`PlaneClass.ofFrame`), as used by Theorem 28.6. The frame is the polynomial
closure of the tied-free binaries (`frameZero_subset_closure_actual`); its
all-ones component is generated, up to closure, by finitely many
Hadamard powers of finitely many of them
(`exists_finite_hadamard_generators_allOnesComponent`), so it lies in the
all-ones component of the mixed cofacial frame of these finitely many
binaries as neutral labels with no ternary labels
(`exists_mixed_allOnes`). With access of the balanced plane graphs
over every finite family of tied-free binaries to a nonhard host
(`PaletteAccess`), the classification of positive points of a
mixed frame (`classify_positive_mixedPoint`) applies
(`classify_frameZero`), and with `chart_of_classify` this gives the
positive tests of the frame (`chart_frameZero`).
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.IsingProbes SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor)
open PlanarHom.Structures Cycles SymPlGH
open scoped Classical Matrix

variable {e : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- The tied-free binaries of a palette, as exact tables. -/
def frameActual (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    Set (CubeMatrix e F.K) :=
  {A | binCoord A ∈ tiedFreeReps F pal 2}

/-- Every frame-actual matrix lies in the frame zero set. -/
theorem frameActual_subset (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    frameActual F pal ⊆ frameZero F pal :=
  fun _ h => subset_polynomialClosure _ h

/-- **The tied-free frame is the closure of the tied-free binaries.** -/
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

/-- Hadamard products of powers of labels are placed values of the
mixed frame of these labels. -/
theorem placed_prod_pow {b : ℕ} {X K : Type} [Fintype X] [Field K] (M : Fin b → Matrix X X K)
    (charge : Fin b → ℤ) (h0 : ∀ l, charge l = 0) (ternary : Set ((Fin 3 → X) → K))
    (p : Fin b → ℕ) :
    PlacedBinaryValue (setOf (fun A : Matrix X X K => ∃ l, charge l = 0 ∧ M l = A)) ternary
      (Matrix.of fun x y => ∏ l, M l x y ^ p l) := by
  have key : ∀ s : Finset (Fin b), PlacedBinaryValue
      (setOf (fun A : Matrix X X K => ∃ l, charge l = 0 ∧ M l = A)) ternary
      (Matrix.of fun x y => ∏ l ∈ s, M l x y ^ p l) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact PlacedBinaryValue.ones
    | insert l s hl ih =>
      have single : ∀ n : ℕ, PlacedBinaryValue
          (setOf (fun A : Matrix X X K => ∃ l, charge l = 0 ∧ M l = A)) ternary
          (Matrix.of fun x y => M l x y ^ n) := by
        intro n
        induction n with
        | zero =>
          simp only [pow_zero]
          exact PlacedBinaryValue.ones
        | succ n ihn =>
          have base := PlacedBinaryValue.of_binary (ternary := ternary)
            (PlanarBinaryGraphValue.of_mem (tables := setOf fun A : Matrix X X K =>
              ∃ l, charge l = 0 ∧ M l = A) ⟨l, h0 l, rfl⟩)
          have := ihn.hadamard base
          convert this using 1
          ext x y
          simp [pow_succ]
      have := (single (p l)).hadamard ih
      convert this using 1
      ext x y
      simp [Finset.prod_insert hl]
  simpa using key Finset.univ

/-- **The all-ones component of the tied-free frame lies in the all-ones
component of the mixed frame of finitely many tied-free binaries.** -/
theorem exists_mixed_allOnes (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) :
    ∃ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) ∧
      matrixAllOnesComponent (frameZero F pal) frameZero_ones ⊆
        matrixAllOnesComponent
          (mixedFrame (setOf fun A => ∃ l, (fun _ : Fin b => (0 : ℤ)) l = 0 ∧ M l = A)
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
  set G := mixedFrame (setOf fun A => ∃ l, (fun _ : Fin (Fintype.card T) => (0 : ℤ)) l = 0 ∧ M l = A)
    (Set.range (Code.cycleTable M (Fin.elim0 : Fin 0 → Fin 3 → Fin (Fintype.card T)))) with hG
  apply subset_matrixAllOnesComponent G (mixedFrame_ones _ _) (fun _ a _ b => mixedFrame_hadamard _ _ a b)
  · intro A hA
    have hc := (hY A).mp hA
    -- the generators are placed values
    have gens : finiteHadamardPowers (fun a : T => unitTupleValues (a.val.val ^ N)) ⊆
        matrixCoordinates '' {B | PlacedBinaryValue
          (setOf fun A => ∃ l, (fun _ : Fin (Fintype.card T) => (0 : ℤ)) l = 0 ∧ M l = A)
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

/-- **The positive points of the tied-free frame are in the nonnegative
class** (Lemma 21.5), given access of the balanced plane graphs over every
finite family of tied-free binaries to a nonhard host. -/
theorem classify_frameZero {h : ℕ} (host : Presentation h) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) →
      Sorted.PaletteAccess host F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      NonnegativeClass (Q.map (Rat.castHom ℝ)) := by
  intro Q pos symm member
  obtain ⟨b, M, hM, hsub⟩ := exists_mixed_allOnes F pal
  obtain ⟨query⟩ := access b M hM
  exact SymPlGH.Structure.Frame.classify_positive_mixedPoint_core host F M (fun _ => 0)
    (Fin.elim0 : Fin 0 → Fin 3 → Fin b) notHard (fun l => l.elim0) query Q pos symm (hsub member)

/-- **The positive tests of the tied-free frame** (Lemma 21.5, the `chart` input
of `threadedInClass_of_frame`). -/
theorem chart_frameZero {h : ℕ} (host : Presentation h) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones)
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ frameActual F pal) →
      Sorted.PaletteAccess host F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * tensor σ x y :=
  chart_of_classify F (frameZero F pal) frameZero_ones (fun _ a _ b => frameZero_hadamard a b) half
    (classify_frameZero host notHard F pal access)

end SymPlGH.Hardness.Sorted.PumpOne
