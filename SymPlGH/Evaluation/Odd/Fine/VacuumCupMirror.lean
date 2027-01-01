module

public import SymPlGH.Evaluation.Odd.Fine.VacuumCupInvariant
public import SymPlGH.Decision.Spaces.Pair.ChartCupMirror

@[expose] public section

attribute [local simp] Function.swap

/-!
# Vacua invariant on the first leg for the cups of twisted products and of opened COPY algebras
# (Lemmas 15.16 and 15.17)

Lemma 15.17 (the cup is symmetric),
Lemma 15.16.

The mirrors of the invariance lemmas of the vacua, with the projection on the first leg of the cup
(`CupInvariantL`):

* `Fine.cupInvariantL_twist`, `Fine.cupInvariantL_twistedCup`: the cup of a twisted product;
* `Fine.copy_cup_symmL`: for a symmetric idempotent matrix `f`, `(f ⊗ 1) COPY 1 = (f ⊗ f) COPY 1`;
* `Fine.carrierCup_cupInvariantL`: a matrix cup identity opens to the invariance of the opened cup;
* `Chains.cupInvariantL_unitLeft`, `Chains.cupInvariantL_chartRange_layers`: the action of a central idempotent and
  the range of a chart through an isometric and a coisometric layer.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Matrix SymPlGH.Decision.Spaces.Pair SymPlGH.CopyPartition
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Fine

section TwistCup

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end TwistCup

section CopyCup

variable {X : Type} [Fintype X] [DecidableEq X]

end CopyCup

section CarrierCup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) {X : Type} [Fintype X] [DecidableEq X]

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Chains

end CarrierCup

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Chains

section Assembly

open SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end Assembly

end SymPlGH.Evaluation.Odd.Chains
