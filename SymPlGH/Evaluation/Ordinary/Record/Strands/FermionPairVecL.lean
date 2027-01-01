module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralVecUnits
public import SymPlGH.Evaluation.Ordinary.FermionPairParts

/-!
# Actions on the fibre over the pairs by a vector of exponent zero

See Lemma 17.16. On the fibre over the pairs, the left action of a vector of
the exponent `0` part at `(b, b)` through an action `N ⊗ X → X` acts on each exponent of the fibre of `X` at `(b, c)`
as the regular left action of that part: the move of the fermion is the identity on the first label of a pair
(`pair_vecL_even`). So it is the lift to the pairs of any family agreeing with the regular left actions. A right
action by such a vector acts on the exponent `0` by the vector and on the exponent `1` by its move
(`pair_vecR_even`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **Left multiplication by a vector of exponent zero is the lift of the regular left multiplications.** -/
theorem pair_vecL_even {N X : Word L} (act : F.homSpan (.tensor N X) X) {b : J₀}
    (x₀ : R.Idx N (b, false) (b, false) → ℂ) (H : ∀ a c : J₀ × Bool, Matrix (R.Idx X a c) (R.Idx X a c) ℂ)
    (c : J₀) (hH : ∀ u : Bool, R.toRegularFibre.vecL (fun a c => R.toRegularFibre.map act a c) x₀ (c, u) =
      H (b, false) (c, u)) :
    R.pairFibre.vecL (fun a c => R.pairFibre.map act a c) (R.pairMk x₀ 0) c = R.liftPair H b c := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  funext ⟨u, o⟩
  rw [R.liftPair_apply_mulVec H b c v u o, ← hH u, RegularFibre.vecL_mulVec, RegularFibre.vecL_mulVec]
  have h1 := congrFun (R.fermionMap_mulVec act b c (R.fermionJ N X b c *ᵥ relTensorVec b (R.pairMk x₀ 0) v) u) o
  have h2 := R.fermionJ_mulVec' N X b b c (R.pairMk x₀ 0) v u
  refine h1.trans ?_
  rw [h2, Fintype.sum_bool, pairMk_true, pairMk_false, relTensorVec_zero_left, mulVec_zero, zero_add]
  simp only [moveBy, one_mulVec]

/-- **Right multiplication by a vector of exponent zero is the lift of the regular right multiplications**, by the
vector on the exponent `0` and by its move on the exponent `1`. -/
theorem pair_vecR_even {N X : Word L} (act : F.homSpan (.tensor X N) X) {c : J₀}
    (x₀ : R.Idx N (c, false) (c, false) → ℂ) (H : ∀ a c : J₀ × Bool, Matrix (R.Idx X a c) (R.Idx X a c) ℂ)
    (a : J₀) (hH₀ : R.toRegularFibre.vecR (fun a c => R.toRegularFibre.map act a c) x₀ (a, false) =
      H (a, false) (c, false))
    (hH₁ : R.toRegularFibre.vecR (fun a c => R.toRegularFibre.map act a c) (R.move N (c, false) (c, false) *ᵥ x₀)
      (a, false) = H (a, false) (c, true)) :
    R.pairFibre.vecR (fun a c => R.pairFibre.map act a c) (R.pairMk x₀ 0) a = R.liftPair H a c := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  funext ⟨u, o⟩
  rw [R.liftPair_apply_mulVec H a c v u o, RegularFibre.vecR_mulVec]
  have h1 := congrFun (R.fermionMap_mulVec act a c (R.fermionJ X N a c *ᵥ relTensorVec c v (R.pairMk x₀ 0)) u) o
  have h2 := R.fermionJ_mulVec' X N a c c v (R.pairMk x₀ 0) u
  refine h1.trans ?_
  rw [h2, Fintype.sum_bool]
  cases u
  · rw [← hH₀, RegularFibre.vecR_mulVec, R.moveBy_true' (N := N), R.moveBlock_false' (N := N), pairMk_true,
      mulVec_zero, relTensorVec_zero_right, mulVec_zero, zero_add, R.moveBy_false' (N := N), pairMk_false]
  · rw [← hH₁, RegularFibre.vecR_mulVec, R.moveBy_true' (N := N), R.moveBlock_true' (N := N), pairMk_false,
      R.moveBy_false' (N := N), pairMk_true, relTensorVec_zero_right, mulVec_zero, add_zero]
    rfl

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
