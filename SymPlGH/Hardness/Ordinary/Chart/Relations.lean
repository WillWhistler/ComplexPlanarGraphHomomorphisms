module

public import SymPlGH.Problem.HadamardUniformDualSaturation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.FunLike.Fintype

/-!
# The twin and support relations of a matrix, and counting classes

Section 34 (twin and support relations,
uniform relations). Relations are `Setoid`s on a finite colour set `ι`;
class sizes are read through `SymPlGH.Core.matrixAverageClass` and uniform
sizes through `SymPlGH.TwoSorted.ClassAverageWidth`. The twin relation of
a matrix relates equal rows (`twinRel`), its support relation the colours
joined by a path of nonzero entries (`supportRel`, the components counted
by `supportCount`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators
open Classical

variable {ι : Type} [Fintype ι]

/-- The support relation of a matrix: colours joined by a path of nonzero
entries (the components of `SimpleGraph.fromRel (M · · ≠ 0)`). -/
def supportRel {R : Type} [Zero R] (M : Matrix ι ι R) : Setoid ι :=
  (SimpleGraph.fromRel fun a b => M a b ≠ 0).reachableSetoid

/-- The `0/1` indicator matrix of a relation. -/
def indicator (X : Setoid ι) : Matrix ι ι ℝ := fun a b => if X a b then 1 else 0

/-- Every class of a relation on a finite set is nonempty. -/
theorem card_class_pos (X : Setoid ι) (a : ι) : 0 < (matrixAverageClass X a).card :=
  Finset.card_pos.mpr ⟨a, (mem_matrixAverageClass X).mpr (X.refl a)⟩

/-- A uniform relation of width `k` has `card ι / k` classes. -/
theorem card_quotient_mul {X : Setoid ι} {k : ℕ} (hX : ClassAverageWidth X k) :
    Fintype.card (Quotient X) * k = Fintype.card ι := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (Quotient X))) (f := fun a => (Quotient.mk X a))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  rw [h]
  calc Fintype.card (Quotient X) * k = ∑ _c : Quotient X, k := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.inductionOn with
  | h a =>
    rw [← hX a]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, mem_matrixAverageClass]
    exact ⟨fun h => X.symm h, fun h => X.symm h⟩

end SymPlGH.Hardness.Ordinary.Chart
