module

public import SymPlGH.Evaluation.Odd.Fine.PassingComponentBelow
public import SymPlGH.Evaluation.Odd.Fine.CutUnitReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# A corner of a refined reference passing given carriers (Lemma 15.17, step 15.p.4)

At a reference refined by new codes (the fine codes with the code of the centre adjoined, Lemma 15.17), the cut is
opened at a corner of the refined reference that passes the refined strand carriers and is minimal among the
projections passing them. This file proves the existence of such a corner for any family of codes, any slot
resolution and any family of carriers:

* `exists_carrierComponent_le`: below a nonzero projection `h` passing the compressed passages of the carriers there
  is a corner `V` of the reference, of positive rank, with `V Vᴴ h = V Vᴴ`, passing the carriers, below which every
  passing projection is `0` or `V Vᴴ`;
* `exists_carrierComponent`: the same below the unit, for a reference of positive dimension.

The corner algebra of such a corner has positive dimension (`cornerRefFrobenius_k_pos`), which is what the opened
letters, the word bridge and the carried cut at the corner need.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {J : Type} {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
  (P : ∀ j, F.Carrier (Y j))

/-- The projection `V Vᴴ` of coordinates of rank zero is zero. -/
theorem rank_pos_of_mul_conjTranspose_ne_zero {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (h : V * Vᴴ ≠ 0) :
    0 < r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact absurd (by ext i j; simp [Matrix.mul_apply]) h
  · exact hr

/-- **A minimal passing corner below a passing projection** (Lemma 15.17): for a family of carriers of a family of
codes, below a nonzero projection `h` of the reference passing their compressed passages there is a corner `V` of
the reference of positive rank, with `V Vᴴ h = V Vᴴ`, such that `V Vᴴ` passes the carriers and every projection
passing them is `0` or `V Vᴴ` below `V Vᴴ`. Its corner algebra has positive dimension. -/
theorem exists_carrierComponent_le {h : Matrix (Fin k) (Fin k) ℂ}
    (hh : PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (fun j => F.compPass (P j) sort R.ι) h) (hh0 : h ≠ 0) :
    ∃ (r : ℕ) (V : Matrix (Fin k) (Fin r) ℂ) (hV : CornerData R.refAlg V) (_ : V * Vᴴ ∈ R.refAlg),
      0 < r ∧ 0 < (cornerRefFrobenius hV).k ∧ V * Vᴴ * h = V * Vᴴ ∧
      PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (fun j => F.compPass (P j) sort R.ι) (V * Vᴴ) ∧
      (∀ z, PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (fun j => F.compPass (P j) sort R.ι) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) := by
  obtain ⟨z, hz, hz0, hzh, hmin⟩ :=
    exists_passingComponent_le (fun j => (R.compPass_unitary' (P j)).2) hh hh0
  obtain ⟨r, V, hV, hVz⟩ := exists_cornerData hz.idem hz.adj hz.central
  have hp : V * Vᴴ ∈ R.refAlg := hVz ▸ hz.mem
  have hne : V * Vᴴ ≠ 0 := hVz ▸ hz0
  exact ⟨r, V, hV, hp, rank_pos_of_mul_conjTranspose_ne_zero hne,
    cornerRefFrobenius_k_pos_of_ne R hV hp hne, hVz ▸ hzh, hVz ▸ hz, fun z' hz' => hVz ▸ hmin z' hz'⟩

/-- **A minimal passing corner of the reference** (Lemma 15.17): for a family of carriers of a family of codes and a
reference of positive dimension, there is a corner `V` of the reference of positive rank such that `V Vᴴ` passes the
compressed passages of the carriers and every projection passing them is `0` or `V Vᴴ` below `V Vᴴ`. Its corner
algebra has positive dimension. -/
theorem exists_carrierComponent [NeZero k] :
    ∃ (r : ℕ) (V : Matrix (Fin k) (Fin r) ℂ) (hV : CornerData R.refAlg V) (_ : V * Vᴴ ∈ R.refAlg),
      0 < r ∧ 0 < (cornerRefFrobenius hV).k ∧
      PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (fun j => F.compPass (P j) sort R.ι) (V * Vᴴ) ∧
      (∀ z, PassingProj (F.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
        (fun j => F.compPass (P j) sort R.ι) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) := by
  obtain ⟨r, V, hV, hp, hr, hk, -, hpass, hmin⟩ := exists_carrierComponent_le R P
    (passingProj_one (laws := R.specialDaggerFrobenius) fun j => (R.compPass_unitary' (P j)).1) one_ne_zero
  exact ⟨r, V, hV, hp, hr, hk, hpass, hmin⟩

end SymPlGH.Paper.Section15
