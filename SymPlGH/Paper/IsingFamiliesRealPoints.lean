module

public import SymPlGH.Structure.Frame.Theorem
public import SymPlGH.Problem.Mixed.MixedTiedPositiveChart
public import SymPlGH.Problem.Ordinary.OrdinaryCubeSymmetricLog

@[expose] public section

attribute [local simp] Function.swap

/-!
# Symmetric positive real points of the component through `J` (Lemmas 21.5 and 21.6)

Setting: a nonhard balanced plane palette on the cube `Fin d → Bool`, and a
binary `T` of the closure of the cofacial binaries whose complex reading is a
strict Ising product `∏ j, r j ^ (x j ⊕ y j)` with `0 < r j < 1` in the given
bits (the hypothesis on an Ising product). The set `Y` is the complex closure
of the component through `J`.

* `positiveSymmetricTensor_of_realPoint`: Lemma 21.5 for real points: every
  symmetric positive real point of `Y` is `c ∏ j, η j ^ δ j` with `c > 0` and
  positive `η j`.
* `symmetricLog_eq_cubeDisagreementLog`: the display `(21-symlog)`: every
  symmetric real matrix `A` with `exp A ∈ Y` (entrywise) is
  `c + ∑ j, β j δ j`.
* `exists_groups_positiveSymmetricRealPoints`: with Lemma 21.6, the symmetric
  positive real points of `Y` are exactly the matrices `c ∏ j, η j ^ δ j` with
  `c > 0`, positive `η j`, and the `η j` equal on each group.
-/

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.MixedTriangles SymPlGH.TwoSorted
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube tensor tensor_pos W)
open PlanarHom.Structures PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH SymPlGH.Reduction.Exact SymPlGH.Structure.Frame
open scoped Classical Matrix BigOperators

variable {d b t h : ℕ}

local instance (G : ExactFieldPresentation) : CharZero G.K := G.charZero

/-- An Ising tensor is the product of its parameters over the disagreeing bits. -/
theorem tensor_eq_prod_disagreement (ρ : Fin d → ℝ) (x y : Cube d) :
    tensor ρ x y = ∏ i ∈ Finset.univ.filter (fun i => x i ≠ y i), ρ i := by
  rw [tensor, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases same : x i = y i <;> simp [W, same]

/-- The logarithm of a positive Ising tensor is the disagreement log of the
logarithms of its parameters. -/
theorem log_smul_tensor (c : ℝ) (σ : Fin d → ℝ) (hc : 0 < c) (hσ : ∀ i, 0 < σ i)
    (x y : Cube d) :
    Real.log (c * tensor σ x y) =
      cubeDisagreementLog (Real.log c) (fun i => Real.log (σ i)) x y := by
  rw [Real.log_mul hc.ne' (tensor_pos hσ x y).ne', tensor_eq_prod_disagreement,
    Real.log_prod (fun i _ => (hσ i).ne')]
  simp only [cubeDisagreementLog, Matrix.of_apply, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : x i = y i <;> simp [same]

/-- The exponential of a disagreement log is a positive Ising tensor. -/
theorem exp_cubeDisagreementLog (c : ℝ) (β : Fin d → ℝ) (x y : Cube d) :
    Real.exp (cubeDisagreementLog c β x y) =
      Real.exp c * tensor (fun i => Real.exp (β i)) x y := by
  have key := log_smul_tensor (Real.exp c) (fun i => Real.exp (β i)) (Real.exp_pos c)
    (fun i => Real.exp_pos (β i)) x y
  simp only [Real.log_exp] at key
  rw [← key, Real.exp_log (mul_pos (Real.exp_pos c) (tensor_pos (fun i => Real.exp_pos _) x y))]

section Main

variable (host : Presentation h) (F : ExactFieldPresentation) (M : Fin b → CubeMatrix d F.K)
variable (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b)

set_option quotPrecheck false in
local notation "Neutral" => {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
local notation "Ternary" => Set.range (Code.cycleTable M sides)
local notation "Frame" => mixedFrame Neutral Ternary
local notation "Component" => matrixAllOnesComponent Frame (mixedFrame_ones Neutral Ternary)

/-- **Lemma 21.5 for real points.** Under the hypothesis on an Ising
product, every symmetric positive real point of the complex closure of the
component through `J` is a positive multiple of an Ising tensor with positive
parameters in the given bits. -/
theorem positiveSymmetricTensor_of_realPoint
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (T : CubeMatrix d F.K) (member : T ∈ Frame)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ))
    (A : Matrix (Cube d) (Cube d) ℝ) (positive : ∀ x y, 0 < A x y) (symmetric : Aᵀ = A)
    (inY : A.map Complex.ofReal ∈ complexMatrixClosure F.complexEmbedding Component) :
    ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
      ∀ x y, A x y = c * tensor σ x y := by
  let _ : NumberField F.K := F.numberField
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  have half := uniformHalf_mem_component_of_strictClosurePoint F Neutral Ternary T member r strict read
  have hOne := mixedFrame_ones Neutral Ternary
  have entrywise : ∀ A ∈ Frame, ∀ B ∈ Frame, A ⊙ B ∈ Frame :=
    fun _ a _ b => mixedFrame_hadamard Neutral Ternary a b
  have dense : @closure _ (matrixFrameTopology (Cube d) F.K)
      {A ∈ Component | IsPositiveRationalMatrix A} = Component :=
    closure_positiveRationalMatrices_allOnesComponent Frame
      {A | PlacedBinaryValue Neutral Ternary A} hOne isClosed_closure entrywise
      (@subset_closure _ (matrixFrameTopology (Cube d) F.K) _)
      (fun _ member => member)
  exact positiveRealSymmetricTensor_of_fieldClosedTests F.complexEmbedding Component dense
    (fun _ a _ b => matrixAllOnesComponent_hadamard Frame hOne entrywise a b)
    (fun _ a => matrixAllOnesComponent_transpose Frame hOne entrywise
      (fun _ a => mixedFrame_transpose Neutral Ternary a) a)
    (fun Q pos symm inside =>
      positiveSymmetricTensor_of_half host F M charge sides nonhard common access half Q pos symm inside)
    A positive symmetric inY

/-- **The display (21-symlog).** Under the hypothesis on an Ising product,
every symmetric real matrix `A` whose entrywise exponential lies in the complex
closure of the component through `J` is `c + ∑ j, β j δ j` with real `c` and
`β j`. -/
theorem symmetricLog_eq_cubeDisagreementLog
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (T : CubeMatrix d F.K) (member : T ∈ Frame)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ))
    (A : Matrix (Cube d) (Cube d) ℝ) (symmetric : Aᵀ = A)
    (inY : (Matrix.of fun x y => (Real.exp (A x y) : ℂ)) ∈
      complexMatrixClosure F.complexEmbedding Component) :
    ∃ (c : ℝ) (β : Fin d → ℝ), A = cubeDisagreementLog c β := by
  let E : Matrix (Cube d) (Cube d) ℝ := Matrix.of fun x y => Real.exp (A x y)
  have mapE : E.map Complex.ofReal = Matrix.of fun x y => (Real.exp (A x y) : ℂ) := rfl
  have symmE : Eᵀ = E := by
    ext x y
    change Real.exp (A y x) = Real.exp (A x y)
    rw [show A y x = A x y from congrFun (congrFun symmetric x) y]
  obtain ⟨σ, c, hc, hσ, form⟩ := positiveSymmetricTensor_of_realPoint host F M charge sides
    nonhard common access T member r strict read E (fun x y => Real.exp_pos _) symmE (mapE ▸ inY)
  refine ⟨Real.log c, fun i => Real.log (σ i), ?_⟩
  ext x y
  rw [← log_smul_tensor c σ hc hσ, ← form x y]
  exact (Real.log_exp (A x y)).symm

/-- **Lemma 21.6 with (21-symlog).** Under the hypothesis on an Ising
product there is a partition of the bits into groups such that the symmetric
positive real points of the complex closure of the component through `J` are
exactly the matrices `c ∏ j, η j ^ δ j` with `c > 0` and positive `η j` that are
equal on each group. -/
theorem exists_groups_positiveSymmetricRealPoints
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (T : CubeMatrix d F.K) (member : T ∈ Frame)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin d → Fin g), ∀ A : Matrix (Cube d) (Cube d) ℝ,
      (∀ x y, 0 < A x y) → Aᵀ = A →
      (A.map Complex.ofReal ∈ complexMatrixClosure F.complexEmbedding Component ↔
        ∃ (c : ℝ) (η : Fin d → ℝ), 0 < c ∧ (∀ i, 0 < η i) ∧
          (∀ i j, group i = group j → η i = η j) ∧ ∀ x y, A x y = c * tensor η x y) := by
  have half := uniformHalf_mem_component_of_strictClosurePoint F Neutral Ternary T member r strict read
  obtain ⟨g, group, chart⟩ := exists_tiedLogChart_of_mixedPositiveTests F Neutral Ternary half
    (fun Q pos symm inside =>
      positiveSymmetricTensor_of_half host F M charge sides nonhard common access half Q pos symm inside)
  refine ⟨g, group, fun A positive _ => ?_⟩
  let L : Matrix (Cube d) (Cube d) ℝ := Matrix.of fun x y => Real.log (A x y)
  have expL : (Matrix.of fun x y => (Real.exp (L x y) : ℂ)) = A.map Complex.ofReal := by
    ext x y
    change ((Real.exp (Real.log (A x y)) : ℝ) : ℂ) = (A x y : ℂ)
    rw [Real.exp_log (positive x y)]
  rw [← expL, chart L]
  constructor
  · rintro ⟨c, β, tied, hL⟩
    refine ⟨Real.exp c, fun i => Real.exp (β i), Real.exp_pos c, fun i => Real.exp_pos _,
      fun i j same => by simp only [tied i j same], fun x y => ?_⟩
    rw [← exp_cubeDisagreementLog, ← hL]
    exact (Real.exp_log (positive x y)).symm
  · rintro ⟨c, η, hc, hη, tied, form⟩
    refine ⟨Real.log c, fun i => Real.log (η i), fun i j same => by simp only [tied i j same], ?_⟩
    ext x y
    rw [← log_smul_tensor c η hc hη, ← form x y]
    rfl

end Main

end SymPlGH.Paper.IsingFamilies
