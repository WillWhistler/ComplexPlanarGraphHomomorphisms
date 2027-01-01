module

public import SymPlGH.Problem.NormalizedProportionalQuotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Assembling the quotient rank across support components

The representative Gram is zero between support components.
Nonsingularity of every principal component implies nonsingularity
of the whole quotient and therefore the claimed rank of the original
rectangular block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Classical

private theorem det_ne_zero_of_separated_fibres {I D K : Type*}
    [Fintype I] [DecidableEq I] [Field K] (A : Matrix I I K) (part : I → D)
    (zero : ∀ i j, part i ≠ part j → A i j = 0)
    (blockInjective : ∀ a : D, Function.Injective (A.submatrix
      (fun i : {i : I // part i = a} => i.val)
      (fun i : {i : I // part i = a} => i.val)).mulVec) :
    A.det ≠ 0 := by
  classical
  apply ((Matrix.isUnit_iff_isUnit_det A).mp ?_).ne_zero
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w equal
  funext i
  let B := {j : I // part j = part i}
  let N : Matrix B B K := A.submatrix Subtype.val Subtype.val
  have injective : Function.Injective N.mulVec := blockInjective (part i)
  have evaluate (u : I → K) : N *ᵥ (fun y : B => u y.val) = fun y : B => (A *ᵥ u) y.val := by
    funext j
    change (∑ y : B, A j.val y.val * u y.val) = ∑ y : I, A j.val y * u y
    calc
      _ = ∑ y ∈ Finset.univ.filter (fun y => part y = part i), A j.val y * u y :=
        (Finset.sum_subtype _ (fun y => by simp) _).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro y _ omitted
        have diff : part j.val ≠ part y := by
          intro same
          apply omitted
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm.trans j.property⟩
        rw [zero _ _ diff, zero_mul]
  have restrictions : (fun y : B => v y.val) = fun y : B => w y.val := by
    apply injective
    rw [evaluate v, evaluate w, equal]
  exact congrFun restrictions ⟨i, rfl⟩

/-- The nonsingular representative support blocks give full row
quotient rank for the original rectangular interaction. -/
theorem rank_eq_proportionalRowClass_card_of_componentInjectivity
    {X Y D : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℂ)
    (live : ∀ x, ∃ y, A x y ≠ 0)
    (part : ProportionalRowClass A → D)
    (zero : ∀ i j, part i ≠ part j → representativeRowGram A i j = 0)
    (blockInjective : ∀ a : D, Function.Injective ((representativeRowGram A).submatrix
      (fun i : {i : ProportionalRowClass A // part i = a} => i.val)
      (fun i : {i : ProportionalRowClass A // part i = a} => i.val)).mulVec) :
    A.rank = Fintype.card (ProportionalRowClass A) := by
  let N : Matrix (ProportionalRowClass A) (ProportionalRowClass A) ℂ :=
    representativeRowGram A
  have detLive : N.det ≠ 0 :=
    det_ne_zero_of_separated_fibres (I := ProportionalRowClass A) (D := D) (K := ℂ)
      N part zero blockInjective
  exact (representativeRowGram_rank A live).symm.trans (Matrix.rank_of_det_ne_zero detLive)

end SymPlGH.TwoSorted
