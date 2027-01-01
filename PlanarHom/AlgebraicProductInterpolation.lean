/-
Adapted from `planar-homomorphisms-lean/PlanarHom/AlgebraicProductInterpolation.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.AlgebraicProductOverfield
public import PlanarHom.RealLanguageCore

/-! # Real-algebraic joint product interpolation (Lemma 3.1)

The fixed source-language definitions are in `RealLanguageCore`. This module
adds the exact restricted evaluations and polynomial-time oracle reductions.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.AlgebraicProductInterpolation
open Complexity Complexity.MixedCode FixedAlgebraicField AlgebraicMixedLanguage
open FiniteLanguageAliases ProductCompatibility
namespace RealLanguage
variable {q bt ut dt : ℕ} (L : RealLanguage q bt ut)

theorem evaluateRestricted_coe (g : MixedCode) (hg : g.Valid bt ut)
    (D : Fin dt → Set (Fin q)) (δ : Fin g.vertices → Fin dt) :
    L.field.val (PrescribedDomains.evaluateRestricted g hg L.matricesK L.unariesK L.weightsK D δ) =
      PrescribedDomains.evaluateRestricted g hg L.matrices L.unaries L.weights D δ :=
  PrescribedDomains.map_evaluateRestricted L.field.val.toRingHom g hg _ _ _ D δ

def domainProblem (D : Fin dt → Set (Fin q)) (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) : PromiseProblem :=
  domainEvaluationProblem L.basis L.matricesK L.unariesK L.weightsK D B T

def binaryTargetProblem (N : Matrix (Fin q) (Fin q) ℝ) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) :
    PromiseProblem :=
  let A := fun p : Fin q × Fin q => N p.1 p.2
  let φ := sourceInclusion L.field A
  evaluationProblem (extensionBasis L.field A (fun p => hN p.1 p.2))
    (appendOne (fun l i j => φ (L.matricesK l i j)) (fun i j => targetValue L.field A (i,j)))
    (fun l i => φ (L.unariesK l i)) (fun i => φ (L.weightsK i))

def unaryTargetProblem (N : Fin q → ℝ) (hN : ∀ i, IsAlgebraic ℚ (N i)) : PromiseProblem :=
  let φ := sourceInclusion L.field N
  evaluationProblem (extensionBasis L.field N hN) (fun l i j => φ (L.matricesK l i j))
    (appendOne (fun l i => φ (L.unariesK l i)) (targetValue L.field N)) (fun i => φ (L.weightsK i))

def domainBinaryTargetProblem (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (N : Matrix (Fin q) (Fin q) ℝ) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) (old : Fin bt) :
    PromiseProblem :=
  let A := fun p : Fin q × Fin q => N p.1 p.2
  let φ := sourceInclusion L.field A
  domainEvaluationProblem (extensionBasis L.field A (fun p => hN p.1 p.2))
    (appendOne (fun l i j => φ (L.matricesK l i j)) (fun i j => targetValue L.field A (i,j)))
    (fun l i => φ (L.unariesK l i)) (fun i => φ (L.weightsK i)) D (appendOne B (B old)) T

def domainUnaryTargetProblem (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (N : Fin q → ℝ) (hN : ∀ i, IsAlgebraic ℚ (N i)) (old : Fin ut) : PromiseProblem :=
  let φ := sourceInclusion L.field N
  domainEvaluationProblem (extensionBasis L.field N hN) (fun l i j => φ (L.matricesK l i j))
    (appendOne (fun l i => φ (L.unariesK l i)) (targetValue L.field N)) (fun i => φ (L.weightsK i))
    D B (appendOne T (T old))

/-- The appended binary language is exactly the stated real language. -/
theorem binaryTarget_evaluate_coe (N : Matrix (Fin q) (Fin q) ℝ)
    (g : MixedCode) (hg : g.Valid (bt+1) ut) :
    let A := fun p : Fin q × Fin q => N p.1 p.2
    let φ := sourceInclusion L.field A
    (extensionField L.field A).val (g.evaluate hg
      (appendOne (fun l i j => φ (L.matricesK l i j)) (fun i j => targetValue L.field A (i,j)))
      (fun l i => φ (L.unariesK l i)) (fun i => φ (L.weightsK i))) =
      g.evaluate hg (appendOne L.matrices N) L.unaries L.weights := by
  dsimp only
  let A := fun p : Fin q × Fin q => N p.1 p.2
  let φ := sourceInclusion L.field A
  have hm : (fun l i j => ((appendOne (fun l i j => φ (L.matricesK l i j))
      (fun i j => targetValue L.field A (i,j)) l i j) : ℝ)) = appendOne L.matrices N := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · rw [appendOne_old, appendOne_old]
      rfl
    · simp only [appendOne, Fin.addCases_right]
      rfl
  have h := map_evaluate (extensionField L.field A).val.toRingHom g hg
      (appendOne (fun l i j => φ (L.matricesK l i j)) (fun i j => targetValue L.field A (i,j)))
      (fun l i => φ (L.unariesK l i)) (fun i => φ (L.weightsK i))
  change _ = g.evaluate hg (fun l i j => ((appendOne (fun l i j => φ (L.matricesK l i j))
    (fun i j => targetValue L.field A (i,j)) l i j) : ℝ)) L.unaries L.weights at h
  rw [hm] at h
  exact h

/-- Every source unary remains present beside the literal real target unary. -/
theorem unaryTarget_evaluate_coe (N : Fin q → ℝ) (g : MixedCode) (hg : g.Valid bt (ut+1)) :
    let φ := sourceInclusion L.field N
    (extensionField L.field N).val (g.evaluate hg (fun l i j => φ (L.matricesK l i j))
      (appendOne (fun l i => φ (L.unariesK l i)) (targetValue L.field N))
      (fun i => φ (L.weightsK i))) =
      g.evaluate hg L.matrices (appendOne L.unaries N) L.weights := by
  dsimp only
  let φ := sourceInclusion L.field N
  have hu : (fun l i => ((appendOne (fun l i => φ (L.unariesK l i))
      (targetValue L.field N) l i) : ℝ)) = appendOne L.unaries N := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · rw [appendOne_old, appendOne_old]
      rfl
    · simp only [appendOne, Fin.addCases_right]
      rfl
  have h := map_evaluate (extensionField L.field N).val.toRingHom g hg
      (fun l i j => φ (L.matricesK l i j))
      (appendOne (fun l i => φ (L.unariesK l i)) (targetValue L.field N)) (fun i => φ (L.weightsK i))
  change _ = g.evaluate hg L.matrices (fun l i => ((appendOne (fun l i => φ (L.unariesK l i))
    (targetValue L.field N) l i) : ℝ)) L.weights at h
  rw [hu] at h
  exact h

/-- Exact real restricted-assignment semantics of the appended binary problem. -/
theorem binaryTarget_evaluateRestricted_coe (N : Matrix (Fin q) (Fin q) ℝ)
    (g : MixedCode) (hg : g.Valid (bt+1) ut)
    (D : Fin dt → Set (Fin q)) (δ : Fin g.vertices → Fin dt) :
    let A := fun p : Fin q × Fin q => N p.1 p.2
    let φ := sourceInclusion L.field A
    (extensionField L.field A).val (PrescribedDomains.evaluateRestricted g hg
      (appendOne (fun l i j => φ (L.matricesK l i j)) (fun i j => targetValue L.field A (i,j)))
      (fun l i => φ (L.unariesK l i)) (fun i => φ (L.weightsK i)) D δ) =
      PrescribedDomains.evaluateRestricted g hg (appendOne L.matrices N) L.unaries L.weights D δ := by
  dsimp only
  let A := fun p : Fin q × Fin q => N p.1 p.2
  let φ := sourceInclusion L.field A
  have hm : (fun l i j => ((appendOne (fun l i j => φ (L.matricesK l i j))
      (fun i j => targetValue L.field A (i,j)) l i j) : ℝ)) = appendOne L.matrices N := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · rw [appendOne_old, appendOne_old]
      rfl
    · simp only [appendOne, Fin.addCases_right]
      rfl
  have h := PrescribedDomains.map_evaluateRestricted (extensionField L.field A).val.toRingHom g hg
      (appendOne (fun l i j => φ (L.matricesK l i j)) (fun i j => targetValue L.field A (i,j)))
      (fun l i => φ (L.unariesK l i)) (fun i => φ (L.weightsK i)) D δ
  change _ = PrescribedDomains.evaluateRestricted g hg (fun l i j => ((appendOne (fun l i j => φ (L.matricesK l i j))
    (fun i j => targetValue L.field A (i,j)) l i j) : ℝ)) L.unaries L.weights D δ at h
  rw [hm] at h
  exact h

/-- Exact real restricted-assignment semantics of the appended unary problem. -/
theorem unaryTarget_evaluateRestricted_coe (N : Fin q → ℝ) (g : MixedCode) (hg : g.Valid bt (ut+1))
    (D : Fin dt → Set (Fin q)) (δ : Fin g.vertices → Fin dt) :
    let φ := sourceInclusion L.field N
    (extensionField L.field N).val (PrescribedDomains.evaluateRestricted g hg (fun l i j => φ (L.matricesK l i j))
      (appendOne (fun l i => φ (L.unariesK l i)) (targetValue L.field N))
      (fun i => φ (L.weightsK i)) D δ) =
      PrescribedDomains.evaluateRestricted g hg L.matrices (appendOne L.unaries N) L.weights D δ := by
  dsimp only
  let φ := sourceInclusion L.field N
  have hu : (fun l i => ((appendOne (fun l i => φ (L.unariesK l i))
      (targetValue L.field N) l i) : ℝ)) = appendOne L.unaries N := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · rw [appendOne_old, appendOne_old]
      rfl
    · simp only [appendOne, Fin.addCases_right]
      rfl
  have h := PrescribedDomains.map_evaluateRestricted (extensionField L.field N).val.toRingHom g hg
      (fun l i j => φ (L.matricesK l i j))
      (appendOne (fun l i => φ (L.unariesK l i)) (targetValue L.field N)) (fun i => φ (L.weightsK i)) D δ
  change _ = PrescribedDomains.evaluateRestricted g hg L.matrices (fun l i => ((appendOne (fun l i => φ (L.unariesK l i))
    (targetValue L.field N) l i) : ℝ)) L.weights D δ at h
  rw [hu] at h
  exact h

/-- Binary joint product interpolation for actual real-algebraic matrices.
The supplied availability may target any fixed base promise problem. -/
def lemma31_binary (N : Matrix (Fin q) (Fin q) ℝ) (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (old : Fin bt) (hzero : ∀ i j, L.matrices old i j = 0 → N i j = 0)
    (hproducts : HasProductMaps (fun p : Fin q × Fin q => L.matrices old p.1 p.2) (fun p => N p.1 p.2))
    (base : PromiseProblem) (available : PromisePolyTimeTuringReduction L.problem base) :
    PromisePolyTimeTuringReduction (L.binaryTargetProblem N hN) base :=
  (binaryOverfieldReduction L.basis L.matricesK L.unariesK L.weightsK N hN old hzero hproducts).trans available

/-- The unary assertion of Lemma 3.1, with all old unary labels retained. -/
def lemma31_unary (N : Fin q → ℝ) (hN : ∀ i, IsAlgebraic ℚ (N i))
    (old : Fin ut) (hzero : ∀ i, L.unaries old i = 0 → N i = 0)
    (hproducts : HasProductMaps (L.unaries old) N)
    (base : PromiseProblem) (available : PromisePolyTimeTuringReduction L.problem base) :
    PromisePolyTimeTuringReduction (L.unaryTargetProblem N hN) base :=
  (unaryOverfieldReduction L.basis L.matricesK L.unariesK L.weightsK N hN old hzero hproducts).trans available

/-- Source-faithful binary joint availability with original prescribed domains,
ordered endpoint typing, and unrestricted ordinary planar raw inputs. -/
def lemma31_domain_binary (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (N : Matrix (Fin q) (Fin q) ℝ) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) (old : Fin bt)
    (hzero : ∀ i j, L.matrices old i j = 0 → N i j = 0)
    (hproducts : HasProductMaps (fun p : Fin q × Fin q => L.matrices old p.1 p.2) (fun p => N p.1 p.2))
    (base : PromiseProblem) (available : PromisePolyTimeTuringReduction (L.domainProblem D B T) base) :
    PromisePolyTimeTuringReduction (L.domainBinaryTargetProblem D B T N hN old) base :=
  (domainBinaryOverfieldReduction L.basis L.matricesK L.unariesK L.weightsK D B T N hN old hzero hproducts).trans available

/-- Source-faithful unary joint availability, including actual reserved-offset
relabeling rather than a new freely usable indicator language. -/
def lemma31_domain_unary (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (N : Fin q → ℝ) (hN : ∀ i, IsAlgebraic ℚ (N i)) (old : Fin ut)
    (hzero : ∀ i, L.unaries old i = 0 → N i = 0) (hproducts : HasProductMaps (L.unaries old) N)
    (base : PromiseProblem) (available : PromisePolyTimeTuringReduction (L.domainProblem D B T) base) :
    PromisePolyTimeTuringReduction (L.domainUnaryTargetProblem D B T N hN old) base :=
  (domainUnaryOverfieldReduction L.basis L.matricesK L.unariesK L.weightsK D B T N hN old hzero hproducts).trans available

end RealLanguage
end PlanarHom.AlgebraicProductInterpolation
