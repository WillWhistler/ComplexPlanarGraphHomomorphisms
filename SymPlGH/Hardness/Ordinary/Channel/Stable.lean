module

public import SymPlGH.Hardness.Ordinary.Channel.Iterate

/-!
# The stabilised support and its dual

Lemma 33.5. The supports
of the iterates `R_{i+1} = Δ²(R_i)` increase (`support_mono`), so some
iterate is **stable**: `Δ²(R)` has the support of `R` (`exists_stable`).
At a stable stage with support `F` and `D = D(F)`:

* `F` and `D` are uniform with available indicators (T66(a), T65);
* `|F| · |D| = q` and `D(D) = F` (T66(c) on both sides of the stable step).

Helpers: the width of an equivalence with an available indicator
(`width_of_indicator`), and counting subtypes by class sizes.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι)

/-- The iterates `R_{i+1} = Δ²(R_i)`. -/
def iterate (R₀ : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => R₀
  | k + 1 => realOppositeDiamond Lv.H (realOppositeDiamond Lv.H (iterate R₀ k))

/-- Every iterate of a stage is a stage. -/
theorem stage_iterate {R₀ : Matrix ι ι ℝ} (h : Stage Lv R₀) : ∀ k, Stage Lv (iterate Lv R₀ k)
  | 0 => h
  | k + 1 => stage_step Lv (stage_iterate h k)

/-- The support of a matrix as a finset of pairs. -/
def suppPairs (R : Matrix ι ι ℝ) : Finset (ι × ι) := Finset.univ.filter fun p => R p.1 p.2 ≠ 0

/-- **Some iterate is stable** (T67(b): "at most `q − 1` inclusions are strict"). -/
theorem exists_stable {R₀ : Matrix ι ι ℝ} (h : Stage Lv R₀) :
    ∃ R, Stage Lv R ∧ ∀ a b, (R a b ≠ 0 ↔
      realOppositeDiamond Lv.H (realOppositeDiamond Lv.H R) a b ≠ 0) := by
  have sub : ∀ k, suppPairs (iterate Lv R₀ k) ⊆ suppPairs (iterate Lv R₀ (k + 1)) := by
    intro k p hp
    simp only [suppPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact support_mono Lv (stage_iterate Lv h k) hp
  by_contra hno
  push Not at hno
  have strict : ∀ k, suppPairs (iterate Lv R₀ k) ⊂ suppPairs (iterate Lv R₀ (k + 1)) := by
    intro k
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub k, fun heq => ?_⟩
    obtain ⟨a, b, hab⟩ := hno _ (stage_iterate Lv h k)
    have mem : ∀ p, p ∈ suppPairs (iterate Lv R₀ k) ↔ p ∈ suppPairs (iterate Lv R₀ (k + 1)) :=
      fun p => by rw [heq]
    have := mem (a, b)
    simp only [suppPairs, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact support_mono Lv (stage_iterate Lv h k) h1 h2
    · exact this.mpr h2 h1
  have grow : ∀ k, k ≤ (suppPairs (iterate Lv R₀ k)).card := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact lt_of_le_of_lt ih (Finset.card_lt_card (strict k))
  have := grow (Fintype.card (ι × ι) + 1)
  have le := Finset.card_le_univ (suppPairs (iterate Lv R₀ (Fintype.card (ι × ι) + 1)))
  omega

/-! ### Widths -/

/-- A row sum of a relation indicator is the size of the class. -/
theorem sum_indicator (X : Setoid ι) (a : ι) :
    ∑ b, indicator X a b = (matrixAverageClass X a).card := by
  simp only [indicator, Matrix.of_apply]
  rw [Finset.sum_boole]
  rfl

/-- **An equivalence with an available indicator is uniform** (T65 at the pendant). -/
theorem width_of_indicator [Nonempty ι] {X : Setoid ι} (h : Lv.Av (indicator X)) :
    ∃ w, 0 < w ∧ ClassAverageWidth X w := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  have pos : ∀ a, 0 < (matrixAverageClass X a).card := fun a =>
    Finset.card_pos.mpr ⟨a, (mem_matrixAverageClass X).mpr (X.refl a)⟩
  refine ⟨(matrixAverageClass X a₀).card, pos a₀, fun a => ?_⟩
  have := Lv.rowUnary h (fun a b => by simp only [indicator, Matrix.of_apply]; split_ifs <;> norm_num)
    (fun a => by rw [sum_indicator]; exact_mod_cast pos a) a a₀
  rw [sum_indicator, sum_indicator] at this
  exact_mod_cast this

/-- Counting a subtype by a class. -/
theorem natCard_eq_class {X : Setoid ι} {p : ι → Prop} {a : ι} (h : ∀ b, p b ↔ X.r a b) :
    Nat.card {b // p b} = (matrixAverageClass X a).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_matrixAverageClass, h]

end SymPlGH.Hardness.Ordinary.Channel
