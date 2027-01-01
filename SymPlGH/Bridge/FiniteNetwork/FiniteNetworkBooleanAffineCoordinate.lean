module

public import Mathlib.LinearAlgebra.Pi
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Coordinates of a Boolean affine map

An affine map on a finite `ZMod 2` cube is determined by its value at
zero and at the one-hot coordinate vectors. This lemma isolates the
algebra used by the modular coset printer.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped BigOperators

private theorem zmod_two_eq_zero_or_one
    (value : ZMod 2) : value = 0 ∨ value = 1 := by
  have hcast := ZMod.natCast_zmod_val value
  have hlt : value.val < 2 := value.val_lt
  have hvalue : value.val = 0 ∨ value.val = 1 := by omega
  rcases hvalue with hzero | hone
  · left
    simpa [hzero] using hcast.symm
  · right
    simpa [hone] using hcast.symm

/-- A three-point affine identity determines every coordinate from
the zero point and the one-hot points. -/
theorem booleanAffine_coordinate
    (count : ℕ)
    (f : (Fin count → ZMod 2) → ZMod 2)
    (haffine : ∀ x y z,
      f (x + y + z) = f x + f y + f z)
    (x : Fin count → ZMod 2) :
    f x = f 0 +
      ∑ index : Fin count,
        x index *
          (f (Pi.single index (1 : ZMod 2)) + f 0) := by
  let g : (Fin count → ZMod 2) → ZMod 2 :=
    fun value => f value + f 0
  have hzero : g 0 = 0 := by
    simp [g, CharTwo.add_self_eq_zero]
  have hadd (a b : Fin count → ZMod 2) :
      g (a + b) = g a + g b := by
    have h : f (a + b) = f a + f b + f 0 := by
      simpa using haffine a b 0
    dsimp [g]
    rw [h]
    simp [CharTwo.add_self_eq_zero,
      add_assoc, add_left_comm, add_comm]
  have hsum (s : Finset (Fin count))
      (v : Fin count → Fin count → ZMod 2) :
      g (∑ i ∈ s, v i) = ∑ i ∈ s, g (v i) := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert i s hi ih =>
        simp [hi, hadd, ih]
  have hsingle (i : Fin count) :
      g (Pi.single i (x i)) =
        x i * g (Pi.single i (1 : ZMod 2)) := by
    rcases zmod_two_eq_zero_or_one (x i) with hi | hi
    · simp [hi, hzero]
    · simp [hi]
  have hdecomp :
      (∑ i : Fin count, Pi.single i (x i)) = x := by
    exact Finset.univ_sum_single x
  have hresult :
      g x = ∑ i : Fin count,
        x i * g (Pi.single i (1 : ZMod 2)) := by
    calc
      g x = g (∑ i : Fin count, Pi.single i (x i)) := by
        rw [hdecomp]
      _ = ∑ i : Fin count, g (Pi.single i (x i)) := by
        exact hsum Finset.univ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact hsingle i
  dsimp [g] at hresult
  have h := congrArg (fun value : ZMod 2 => value + f 0)
    hresult
  simpa [CharTwo.add_self_eq_zero, add_assoc,
    add_left_comm, add_comm,
    Finset.sum_add_distrib] using h

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
