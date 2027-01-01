module

public import SymPlGH.Paper.Section46WeightedSpin

/-!
# Radial weights for the twinned Paley double
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

/-- Four parallel edges test whether their ends belong to opposite shores. -/
theorem paley_fourth (x y : Example.Colour 12) :
    (TensorPowerRank.paleyTwinnedDouble x y)^4 = if x.1 = y.1 then 0 else 1 := by
  have hH := SymPlGH.Paper.RealHadamard.paley_isRealHadamard
  simp only [TensorPowerRank.paleyTwinnedDouble, Matrix.map_apply, Example.twinnedDouble]
  split_ifs
  · norm_num
  · rcases hH.entry x.2.1 y.2.1 with e | e <;>
      rcases neg_one_pow_eq_or ℤ (x.2.2.toNat + y.2.2.toNat) with s | s <;>
      norm_num [e, s]
  · rcases hH.entry y.2.1 x.2.1 with e | e <;>
      rcases neg_one_pow_eq_or ℤ (x.2.2.toNat + y.2.2.toNat) with s | s <;>
      norm_num [e, s]

private theorem sum_paley_fourth (y : Example.Colour 12) :
    (∑ x : Example.Colour 12, (TensorPowerRank.paleyTwinnedDouble x y)^4) = 24 := by
  simp only [paley_fourth]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases y with ⟨b, y⟩
  cases b <;> norm_num [Fintype.card_prod]

private theorem radial_cons {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (M : Matrix X X ℂ) (a : X) (x : Fin (k+1) → X) :
    radial M (Fin.cons a x : Fin (k+2) → X) = (M a (x 0))^4 * radial M x := by
  unfold radial
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ]

/-- The first colour has two possible shores. Every position has 24 colours
on its prescribed shore once the shores alternate. -/
theorem sum_radial_paley (k : ℕ) :
    ∑ x : Fin (k+1) → Example.Colour 12, radial TensorPowerRank.paleyTwinnedDouble x =
      2 * (24 : ℂ) ^ (k+1) := by
  induction k with
  | zero =>
    norm_num [radial, Fintype.card_fun, Example.Colour, Fintype.card_prod]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+2) => Example.Colour 12)).sum_comp,
      Fintype.sum_prod_type]
    change (∑ a : Example.Colour 12, ∑ x : Fin (k+1) → Example.Colour 12,
      radial TensorPowerRank.paleyTwinnedDouble (Fin.cons a x : Fin (k+2) → Example.Colour 12)) = _
    rw [Finset.sum_comm]
    simp only [radial_cons, ← Finset.sum_mul, sum_paley_fourth]
    rw [← Finset.mul_sum, ih, pow_succ _ (k+1)]
    ring

end SymPlGH.Paper.MatchgateCycles.Weighted
