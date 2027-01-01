module

public import SymPlGH.Paper.Section15StepsLiftsProductLaws

/-!
# The column of Step 3 lifted to a place (Lemma 15.72, Step 8; rule (L2))

For a lift `Y` of an object `X` of grade zero with a product `m : X ⊗ X → X`, the lift `Y₂` of `X ⊗ X` identified with
`Y ⊗_𝒩 Y` by `U` (rule (L2)), the lift `m^♮` of `m`, and the lift `D^♮` of a map `D : X → X` whose product with the
identity lifts to `Y₂` through `U` (`U (1 ⊗ D)^♮ = (1 ⊗ D^♮) U`, rule (L2) for products of maps), the column of the
bundled product `m̲ = m^♮ U^*` is the lift of the column of `m`:

* `isLiftOf_smul_lift`: lifting is linear in scalars;
* `liftedProduct_column`: **`m (1 ⊗ D) m^* = r · 1` gives `m̲ (1 ⊗ D^♮) m̲^* = r · 1`**.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the relations of Step 3 hold for the bundled maps); Lemma 15.63
(Step 3); rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo) (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo') (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo)) ((Xo × Xo) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **Lifting is linear in scalars**: a lift of `f` gives the lift `c f^♮` of `c f`. -/
theorem isLiftOf_smul_lift {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (c : ℂ) (h : IsLiftOf Y Y' f fl) : IsLiftOf Y Y' (c • f) (c • fl) := by
  obtain ⟨hb, h1, h2⟩ := h
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).2]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h1, Matrix.kronecker_smul, Matrix.smul_mul]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, h2, Matrix.kronecker_smul, Matrix.smul_mul]

variable {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo) cX₂}
  {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ} {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ}

/-- **The column of the bundled product** (Lemma 15.72, Step 8; rule (L2)): for the lift `D^♮` of `D` and the lift
`(1 ⊗ D)^♮` of `1 ⊗ D` on `Y₂` with `U (1 ⊗ D)^♮ = (1 ⊗ D^♮) U`, the column `m (1 ⊗ D) m^* = r · 1` of `m` gives the
column `m̲ (1 ⊗ D^♮) m̲^* = r · 1` of the bundled product `m̲ = m^♮ U^*`. -/
theorem liftedProduct_column (hpc : IsPlace M sort pc)
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml)
    {Dm : Matrix Xo Xo ℂ} {Dl : Matrix Y.Λ.L Y.Λ.L ℂ} {Fl : Matrix Y₂.Λ.L Y₂.Λ.L ℂ}
    (hFl : IsLiftOf Y₂ Y₂ ((1 : Matrix Xo Xo ℂ) ⊗ₖ Dm) Fl)
    (hUF : U * Fl = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Dl) * U) (r : ℂ)
    (h : m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Dm) * mᴴ = r • 1) :
    ml * Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Dl) * (ml * Uᴴ)ᴴ = r • 1 := by
  have hc := isLiftOf_comp_lift (isLiftOf_comp_lift (isLiftOf_adjoint hpc hml) hFl) hml
  rw [← Matrix.mul_assoc, h] at hc
  have e := isLiftOf_unique hpc hc (isLiftOf_smul_lift r (isLiftOf_one_lift Y))
  calc ml * Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Dl) * (ml * Uᴴ)ᴴ =
        ml * Uᴴ * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Dl) * U) * mlᴴ := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = ml * (Uᴴ * U) * (Fl * mlᴴ) := by rw [← hUF]; simp only [Matrix.mul_assoc]
    _ = r • 1 := by rw [hU.1, Matrix.mul_one, e]

end SymPlGH.Paper.Section15Steps
