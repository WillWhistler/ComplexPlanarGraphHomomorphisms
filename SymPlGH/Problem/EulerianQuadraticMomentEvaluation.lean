module

public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity
public import SymPlGH.Problem.NumberFieldRoots
public import SymPlGH.Problem.Reverse.ReverseFaceMomentValue
public import SymPlGH.Problem.Binary.BinaryUnaryCSPFiniteFrame
public import SymPlGH.Problem.AdaptivePublicInputParser
public import PlanarHom.MixedRelabelSemantics

/-!
# Evaluate the original freely marked Eulerian quadratic palette
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.ConjugateInterpolation

open PlanarCounting.Statement PlanarHom.Complexity PlanarHom.FiniteLabelLookupMachines
open SymPlGH SymPlGH.Core SymPlGH.Problem SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (FiniteDegreeWeightPalette binaryUnaryLanguage)
open scoped Classical

variable {q u : ℕ} (P : SymPlGH.GHStatement.Presentation q) (fields : Fin u → Fin q → P.field.K)

private abbrev Erased := {g : MixedCode // g.PlanarValid 1 (u+1)}

variable {A : Type*} [AddCommGroup A] [Fintype A] (colour : Fin q ≃ A)

private def endpoints : (Fin 2 → A) →+ (A × A) where
  toFun x := (x 0,x 1)
  map_zero' := rfl
  map_add' _ _ := rfl

end SymPlGH.ConjugateInterpolation
