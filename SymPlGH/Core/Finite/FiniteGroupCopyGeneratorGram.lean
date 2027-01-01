module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Gram table of a finite cyclic-generator presentation

A possibly redundant list of cyclic generators gives a surjective
additive map from its coefficient group onto the semantic kernel.
Pulling back a quadratic phase gives its exact finite Gram table.
The coefficient sum counts each semantic kernel element once for
each point in the additive kernel of the generator map.

This is the algebraic step, before Smith
orthogonalization. It supplies no algorithm for producing the
generator map or evaluating its Gram entries.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {A B : Type*} [AddCommGroup A] [Fintype A]
  [AddCommGroup B] [Fintype B]

/-- The canonical unit vector in a finite cyclic coefficient group. -/
def groupCopyCyclicUnit (modulus count : ℕ)
    (index : Fin count) : Fin count → ZMod modulus :=
  fun other => if index = other then 1 else 0

/-- The finite polarization table on the supplied generator rows. -/
noncomputable def groupCopyGeneratorGram
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (modulus count : ℕ)
    (generatorMap : (Fin count → ZMod modulus) →+ L) :
    Fin count → Fin count → ℂ :=
  fun i j => groupCopyPolarization L phase
    (generatorMap (groupCopyCyclicUnit modulus count i))
    (generatorMap (groupCopyCyclicUnit modulus count j))

private theorem groupCopyCyclic_decompose
    (modulus count : ℕ) [NeZero modulus]
    (coefficients : Fin count → ZMod modulus) :
    coefficients = ∑ i : Fin count,
      (coefficients i).val • groupCopyCyclicUnit modulus count i := by
  calc
    coefficients = ∑ i : Fin count,
        (coefficients i) • groupCopyCyclicUnit modulus count i :=
          pi_eq_sum_univ coefficients
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← ZMod.natCast_zmod_val (coefficients i)]
      funext coordinate
      simp [groupCopyCyclicUnit, ZMod.cast_id]

private theorem groupCopyPolarization_zero_left
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase) (right : L) :
    groupCopyPolarization L phase 0 right = 1 := by
  simp [groupCopyPolarization, hphase.at_zero,
    hphase.ne_zero right]

private theorem groupCopyPolarization_zero_right
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase) (left : L) :
    groupCopyPolarization L phase left 0 = 1 := by
  simp [groupCopyPolarization, hphase.at_zero,
    hphase.ne_zero left]

private theorem groupCopyPolarization_sum_left
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    {I : Type*} [DecidableEq I]
    (indices : Finset I) (f : I → L) (right : L) :
    groupCopyPolarization L phase (∑ i ∈ indices, f i) right =
      ∏ i ∈ indices, groupCopyPolarization L phase (f i) right := by
  induction indices using Finset.induction_on with
  | empty => simp [groupCopyPolarization_zero_left hphase]
  | @insert i s hnot ih =>
      simp [hnot, hphase.polar_add_left, ih]

private theorem groupCopyPolarization_sum_right
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    {I : Type*} [DecidableEq I]
    (indices : Finset I) (left : L) (f : I → L) :
    groupCopyPolarization L phase left (∑ i ∈ indices, f i) =
      ∏ i ∈ indices, groupCopyPolarization L phase left (f i) := by
  induction indices using Finset.induction_on with
  | empty => simp [groupCopyPolarization_zero_right hphase]
  | @insert i s hnot ih =>
      simp [hnot, hphase.polar_add_right, ih]

private theorem groupCopyPolarization_nsmul_left
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (left right : L) :
    groupCopyPolarization L phase (n • left) right =
      groupCopyPolarization L phase left right ^ n := by
  induction n with
  | zero => simp [groupCopyPolarization_zero_left hphase]
  | succ n ih =>
      rw [succ_nsmul, hphase.polar_add_left, ih, pow_succ]

private theorem groupCopyPolarization_nsmul_right
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (left right : L) :
    groupCopyPolarization L phase left (n • right) =
      groupCopyPolarization L phase left right ^ n := by
  induction n with
  | zero => simp [groupCopyPolarization_zero_right hphase]
  | succ n ih =>
      rw [succ_nsmul, hphase.polar_add_right, ih, pow_succ]

/-- The complete polarization of a pulled quadratic phase is the
product of the finite Gram entries with the canonical cyclic
coefficient exponents. This includes all even-primary phases. -/
theorem groupCopyGeneratorGram_polar_formula
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus count : ℕ) [NeZero modulus]
    (generatorMap : (Fin count → ZMod modulus) →+ L)
    (left right : Fin count → ZMod modulus) :
    groupCopyPolarization L phase
        (generatorMap left) (generatorMap right) =
      ∏ i : Fin count, ∏ j : Fin count,
        groupCopyGeneratorGram L phase modulus count
          generatorMap i j ^
          ((left i).val * (right j).val) := by
  let unit : Fin count → (Fin count → ZMod modulus) :=
    groupCopyCyclicUnit modulus count
  have hleft : generatorMap left =
      ∑ i : Fin count, (left i).val • generatorMap (unit i) := by
    conv_lhs => rw [groupCopyCyclic_decompose modulus count left]
    simp only [map_sum, map_nsmul]
    rfl
  have hright : generatorMap right =
      ∑ j : Fin count, (right j).val • generatorMap (unit j) := by
    conv_lhs => rw [groupCopyCyclic_decompose modulus count right]
    simp only [map_sum, map_nsmul]
    rfl
  rw [hleft, groupCopyPolarization_sum_left hphase Finset.univ]
  apply Finset.prod_congr rfl
  intro i _
  rw [hright, groupCopyPolarization_sum_right hphase Finset.univ]
  apply Finset.prod_congr rfl
  intro j _
  rw [groupCopyPolarization_nsmul_left hphase,
    groupCopyPolarization_nsmul_right hphase]
  change (groupCopyGeneratorGram L phase modulus count
      generatorMap i j ^ (right j).val) ^ (left i).val =
    groupCopyGeneratorGram L phase modulus count
      generatorMap i j ^ ((left i).val * (right j).val)
  rw [← pow_mul, Nat.mul_comm]

end SymPlGH.Core
