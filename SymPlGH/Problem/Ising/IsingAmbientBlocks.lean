module

public import PlanarHom.GraphComponentConnectivity
public import PlanarHom.MixedEvaluationSemantics
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Connected evaluations of a common two-colour block palette

Every nonzero assignment of a connected instance stays in one colour block
when all ordered binary symbols vanish between different blocks.
-/

@[expose] public section

namespace SymPlGH.IsingAmbient

open PlanarHom.Complexity
open scoped BigOperators

variable {I R : Type} [CommSemiring R] {b : ℕ}

/-- The product of the ordered binary occurrences of a mixed code. -/
def binaryWeight {C : Type} (g : MixedCode)
    (M : Fin b → Matrix C C R) (assignment : Fin g.vertices → C) : R :=
  (g.edges.map (MixedCode.binaryValue g.vertices b M assignment)).prod

/-- The evaluation of a valid code is the sum of the binary weights of the assignments. -/
theorem evaluate_eq_sum_binaryWeight {C : Type} [Fintype C] (g : MixedCode)
    (hg : g.Valid b 0) (M : Fin b → Matrix C C R) :
    g.evaluate hg M Fin.elim0 (fun _ => 1) = ∑ assignment, binaryWeight g M assignment := by
  have noUnaries : g.unaries = [] := by
    cases unaries : g.unaries with
    | nil => rfl
    | cons head tail => exact ((hg.2 head (by simp [unaries])).2.not_ge (Nat.zero_le _)).elim
  simp [MixedCode.evaluate, binaryWeight, noUnaries]

end SymPlGH.IsingAmbient
