module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseFixedFieldEvaluator
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback

/-!
# The phase sum of the type Q bits

See Lemma 17.27. The bits solving an affine system are an offset plus the
combinations of a basis of the kernel, so the sum of a mod-four quadratic phase over the solutions is the phase at the
offset times the coordinate sum of the pulled-back phase (`affinePhaseSum_eq_coordinateValue`). That coordinate sum is
the value of the costed evaluator on its table. When the right attachments of every closed path form the coboundary
of a region, the right-attachment sum is the same at every solution (`rightAttach_indep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Core SymPlGH.Bridge
open LinearMap (BilinForm)
open scoped BigOperators

section PhaseSum

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W] {C : BilinForm (ZMod 2) V}
  {K : Type*} [CommRing K]

end PhaseSum

section RightAttach

variable {S P Vt : Type*} [Fintype S] [Fintype P] [Fintype Vt]

end RightAttach

section Attach

variable {V P : Type*} [Fintype P] {K : Type*} [CommRing K]

/-- **The right-attachment signs factor out of the phase sum** (Lemma 17.27, Clifford summands): when every
right-attachment form is the same at every solution (`hconst`, from `rightAttach_indep`), the phase sum with the signs
of the paths at `t` is the product of the signs at one solution `x₀` and the phase sum without them. -/
theorem phaseSum_attach (ι : K) (hι : ι ^ 2 = -1) (Q : V → ZMod 4) (sol : Finset V) (x₀ : V) (att : P → V → ZMod 2)
    (hconst : ∀ p, ∀ d ∈ sol, att p d = att p x₀) (t : P → ZMod 2) :
    (∑ d ∈ sol, fourthPhase ι (Q d + evenLift (∑ p, t p * att p d))) =
      fourthPhase ι (evenLift (∑ p, t p * att p x₀)) * ∑ d ∈ sol, fourthPhase ι (Q d) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : (∑ p, t p * att p d) = ∑ p, t p * att p x₀ :=
    Finset.sum_congr rfl fun p _ => by rw [hconst p d hd]
  rw [e, fourthPhase_add ι hι, mul_comm]

end Attach

end SymPlGH.Evaluation.Ordinary
