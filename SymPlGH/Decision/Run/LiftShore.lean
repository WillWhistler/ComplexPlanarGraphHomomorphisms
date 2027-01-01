module

public import SymPlGH.Decision.Run.LiftCode
public import SymPlGH.Structure.Lift.SortedReduction

/-!
# The computed lift data of a sorted shore

Lemma 20.5 on one shore of the sorted lift (`SortedLift.Shore`):
when the moduli of the entries are the rationals of a code, the levels, the
common denominator, the multiplicities and the bases of the shore are the
computed ones (`levQ_eq`, `den_eq`, `nu_eq`, `base_eq`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Structure SymPlGH.Structure.SortedLift

namespace Lift

/-- Folding addition of `g y` over `range n` from `a` gives `a` plus the sum. -/
theorem foldl_add_eq_sum (g : ℕ → ℚ) (n : ℕ) (a : ℚ) :
    (List.range n).foldl (fun acc y => acc + g y) a = a + ∑ y ∈ Finset.range n, g y := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [add_assoc]

variable {l r : ℕ} (S : Shore l r) (m : List (List (ℕ × ℕ)))
  (hm : ∀ (x : Fin l) (y : Fin r), S.ρ x y = LiftRat.qPair (modAt m x y))

include hm in
/-- The computed levels of the shore are the rational levels. -/
theorem levQ_eq (x : Fin l) : S.L x = LiftRat.levQ m r x := by
  rw [LiftRat.levQ, foldl_add_eq_sum, zero_add, ← Fin.sum_univ_eq_sum_range
    (fun y => LiftRat.qPair (modAt m x y) * LiftRat.qPair (modAt m x y))]
  unfold Shore.L
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hm, sq]

include hm in
/-- The levels of the shore are the images of the rational levels. -/
theorem levels_eq : S.levels = (Finset.range l).image (LiftRat.levQ m r) := by
  ext v
  simp only [Shore.levels, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.isLt, (levQ_eq S m hm x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, levQ_eq S m hm ⟨x, hx⟩⟩

include hm in
/-- The denominator of the shore is the common denominator `denQ`. -/
theorem den_eq : S.den = LiftRat.denQ m l r := by
  rw [LiftRat.denQ_eq, LiftRat.denOf_eq, ← levels_eq S m hm, Shore.den]
  unfold Shore.value
  rw [← Finset.prod_coe_sort S.levels]
  exact Fintype.prod_equiv S.levels.equivFin.symm _ _ fun _ => rfl

include hm in
/-- The multiplicity of row `x` at `k` is the multiplicity of its level. -/
theorem nu_eq (k : ℕ) (x : Fin l) : LiftRat.nuOf m l r k x = S.νAt k (S.levIdx x) := by
  unfold LiftRat.nuOf LiftRat.natLev Shore.νAt Shore.natLevel
  rw [S.value_levIdx, levQ_eq S m hm, den_eq S m hm]
  congr 2
  have : 0 ≤ (LiftRat.levQ m r x).num := by
    rw [← levQ_eq S m hm]; exact (Rat.num_pos.mpr (S.L_pos x)).le
  omega

/-- The representative of row zero is row zero. -/
theorem rowRep_zero (A : Fin l → Fin r → ℂ) (h : 0 < l) : rowRep A ⟨0, h⟩ = ⟨0, h⟩ := by
  classical
  have := Finset.min'_le (Finset.univ.filter (RowsProportional A ⟨0, h⟩)) ⟨0, h⟩
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rowsProportional_refl A _⟩)
  exact Fin.ext (Nat.le_zero.1 (Fin.le_def.1 this))

/-- **The base from a row proportional to row `0` at the same level.** -/
theorem base_eq (x x' : Fin l) (hp : RowsProportional S.A x' ⟨0, S.posL⟩) (hL : S.L x' = S.L x) :
    S.base x = S.ρ x' S.y0 / S.ρ ⟨0, S.posL⟩ S.y0 := by
  have ho0 : S.o x' = ⟨0, S.posL⟩ := by
    rw [(S.o_eq_iff _ _).mpr hp]
    exact rowRep_zero S.A S.posL
  have hβ : S.β (S.atLevel x) = S.β x' := by
    refine S.β_eq_of (by rw [S.atLevel_L, hL]) ?_
    rw [S.o_atLevel, ho0]
    exact rowRep_zero S.A S.posL
  rw [Shore.base, hβ, Shore.β, ho0]

end Lift

end SymPlGH.Decision.Run
