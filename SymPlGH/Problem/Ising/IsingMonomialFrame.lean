module

public import SymPlGH.Problem.Ising.IsingBinaryFrame
public import PlanarHom.CubeDirections
public import SymPlGH.Core.Finite.FiniteTupleKronecker
/-!
# Supported translations in the untied binary frame

The monomial's Gram reads its squared weights. The entrywise square
of a diagonal dressing reads the monomial correlation. Together
these operations determine the support box and the translation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH
open scoped Classical BigOperators Matrix

variable {d : ℕ} {K : Type*} [Field K]

/-- Cancelling a Boolean word in a translated equality. -/
private theorem xor_eq_iff (u v w : Cube d) :
    PlanarHom.Boolean.xor u v = w ↔ PlanarHom.Boolean.xor u w = v := by
  constructor <;> intro read <;> funext i
  all_goals
    have point := congrFun read i
    simp only [PlanarHom.Boolean.xor] at point ⊢
    cases hu : u i <;> cases hv : v i <;> cases hw : w i <;> simp_all

namespace UntiedBinaryFrame

variable (F : UntiedBinaryFrame d K) [NeZero (2 : K)] [Infinite K]

end UntiedBinaryFrame

end SymPlGH.IsingProbes
