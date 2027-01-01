/-
Extracted from `planar-homomorphisms-lean/PlanarHom/AlgebraicProductInterpolation.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.AlgebraicMixedAlphabet
public import PlanarHom.MixedEvaluationProblem

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.AlgebraicProductInterpolation
open Complexity Complexity.MixedCode FixedAlgebraicField AlgebraicMixedLanguage

/-- Fixed real-algebraic source data. The number of occurrences is not bounded. -/
structure RealLanguage (q bt ut : ℕ) where
  matrices : Fin bt → Matrix (Fin q) (Fin q) ℝ
  unaries : Fin ut → Fin q → ℝ
  weights : Fin q → ℝ
  matrices_algebraic : ∀ l i j, IsAlgebraic ℚ (matrices l i j)
  unaries_algebraic : ∀ l i, IsAlgebraic ℚ (unaries l i)
  weights_algebraic : ∀ i, IsAlgebraic ℚ (weights i)

namespace RealLanguage
variable {q bt ut dt : ℕ} (L : RealLanguage q bt ut)

def sourceAlphabet := alphabet L.matrices L.unaries L.weights (fun i : Fin 0 => Fin.elim0 i)
def field : IntermediateField ℚ ℝ := commonField L.sourceAlphabet

theorem sourceAlphabet_algebraic : ∀ i, IsAlgebraic ℚ (L.sourceAlphabet i) :=
  alphabet_isAlgebraic _ _ _ _ L.matrices_algebraic L.unaries_algebraic L.weights_algebraic
    (fun i => Fin.elim0 i)

instance fieldFiniteDimensional : FiniteDimensional ℚ L.field :=
  commonField_finiteDimensional _ L.sourceAlphabet_algebraic

def basis : Module.Basis (Fin (Module.finrank ℚ L.field)) ℚ L.field :=
  commonBasis _ L.sourceAlphabet_algebraic

def matricesK (l : Fin bt) (i j : Fin q) : L.field :=
  liftAlphabet L.sourceAlphabet (.inl (l,i,j))
def unariesK (l : Fin ut) (i : Fin q) : L.field :=
  liftAlphabet L.sourceAlphabet (.inr (.inl (l,i)))
def weightsK (i : Fin q) : L.field :=
  liftAlphabet L.sourceAlphabet (.inr (.inr (.inl i)))

@[simp] theorem matricesK_coe (l : Fin bt) (i j : Fin q) :
    (L.matricesK l i j : ℝ) = L.matrices l i j := rfl
@[simp] theorem unariesK_coe (l : Fin ut) (i : Fin q) :
    (L.unariesK l i : ℝ) = L.unaries l i := rfl
@[simp] theorem weightsK_coe (i : Fin q) : (L.weightsK i : ℝ) = L.weights i := rfl

/-- The oracle's exact canonical field answers represent the original real sum. -/
theorem evaluate_coe (g : MixedCode) (hg : g.Valid bt ut) :
    L.field.val (g.evaluate hg L.matricesK L.unariesK L.weightsK) =
      g.evaluate hg L.matrices L.unaries L.weights :=
  map_evaluate L.field.val.toRingHom g hg _ _ _

def problem : PromiseProblem := evaluationProblem L.basis L.matricesK L.unariesK L.weightsK

end RealLanguage
end PlanarHom.AlgebraicProductInterpolation
