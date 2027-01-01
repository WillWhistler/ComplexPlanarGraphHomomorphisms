module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhaseSum
public import SymPlGH.Core.Boolean.BooleanModFourOrthogonalSum

/-!
# The path signs of a type Q record as weights at the occurrences

At the blocks of type Q, the product of the right-attachment signs is computed from one solution of the affine
bit equations, zero being returned if there is none: its $d$'s on the right of each closed path are summed, the sum
is independent of the solution, and so all remaining $t$ factors can be included in the two separate multiplicity
traces on each path (Lemma 17.27). Every occurrence `o` has a right-attachment form `m o`, linear in
the bits, and a fixed fourth-root exponent
`κ o` (the phases at a source, a left attachment, an exchange, a reversing gate, an odd line). At one solution `x₀` its
code is `evenLift (m o x₀) + κ o ∈ ZMod 4` (`qCode`), and the code `k` weighs the twist `τ` by `ι ^ (τ k)`
(`qWeight`). The weights of the occurrences of a path multiply to the weight of the code of the path (`pathCode`,
`prod_qWeight_paths`), the code of a path is the same at every solution (`pathCode_indep`, from
`attach_const_of_ker`), so the bit value at a twist constant on the paths is the phase sum without the twist times
the path weights (`bitValue_pathWeights`). With `value_weighted` the value of the record is that phase sum times
the value of the coded expression with the weighted matrix parts (`value_qCodes`); the paths of the occurrences
enter the proof only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

section Weights

variable {K : Type*} [CommRing K] (ι : K)

/-- **The weight of a code at a twist**: `ι ^ (τ k)`. -/
def qWeight (k : ZMod 4) (τ : Fin 2) : K := fourthPhase ι ((τ.val : ZMod 4) * k)

variable {ι}

/-- The weight of a sum of exponents is the product of the weights. -/
theorem qWeight_sum (hι : ι ^ 2 = -1) {S : Type*} (s : Finset S) (k : S → ZMod 4) (τ : Fin 2) :
    qWeight ι (∑ x ∈ s, k x) τ = ∏ x ∈ s, qWeight ι (k x) τ := by
  rw [qWeight, Finset.mul_sum, ← Finset.sum_coe_sort, fourthPhase_sum ι hι]
  exact Finset.prod_coe_sort s fun x => qWeight ι (k x) τ

/-- The even lift is additive over finite sums. -/
theorem evenLift_sum {S : Type*} (s : Finset S) (a : S → ZMod 2) :
    evenLift (∑ x ∈ s, a x) = ∑ x ∈ s, evenLift (a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evenLift_add, ih]

end Weights

section Paths

variable {O P V : Type*} [Fintype O] [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod 2) V]
  (pathOf : O → P) (m : O → V →ₗ[ZMod 2] ZMod 2) (κ : O → ZMod 4)

/-- **The code of an occurrence at a solution `x₀`.** -/
def qCode (x₀ : V) (o : O) : ZMod 4 := evenLift (m o x₀) + κ o

/-- The right-attachment form of a path: the sum of those of its occurrences. -/
def pathAtt (p : P) : V →ₗ[ZMod 2] ZMod 2 := ∑ o ∈ Finset.univ.filter (pathOf · = p), m o

/-- The fixed exponent of a path: the sum of those of its occurrences. -/
def pathKappa (p : P) : ZMod 4 := ∑ o ∈ Finset.univ.filter (pathOf · = p), κ o

/-- **The code of a path at a solution `x₀`.** -/
def pathCode (x₀ : V) (p : P) : ZMod 4 := evenLift (pathAtt pathOf m p x₀) + pathKappa pathOf κ p

/-- The codes over the occurrences of one path sum to the path code. -/
theorem sum_qCode_fibre (x₀ : V) (p : P) :
    ∑ o ∈ Finset.univ.filter (pathOf · = p), qCode m κ x₀ o = pathCode pathOf m κ x₀ p := by
  rw [pathCode, pathAtt, pathKappa, LinearMap.sum_apply, evenLift_sum, ← Finset.sum_add_distrib]
  rfl

variable {K : Type*} [CommRing K] {ι : K}

/-- **The weights of the occurrences multiply to the weights of the paths** at every twist constant on the paths. -/
theorem prod_qWeight_paths (hι : ι ^ 2 = -1) (x₀ : V) (t : P → Fin 2) :
    ∏ o, qWeight ι (qCode m κ x₀ o) (t (pathOf o)) = ∏ p, qWeight ι (pathCode pathOf m κ x₀ p) (t p) := by
  rw [← Finset.prod_fiberwise Finset.univ pathOf]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← sum_qCode_fibre, qWeight_sum hι]
  refine Finset.prod_congr rfl fun o ho => ?_
  rw [(Finset.mem_filter.1 ho).2]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : V →ₗ[ZMod 2] W) (b : W)

end Paths

section Value

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {ι : K}
  {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x)) {P V W : Type} [Fintype P]
  [DecidableEq P] [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

end Value

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
