module

public import SymPlGH.Paper.Choices.TransportData
public import SymPlGH.Paper.Formula.Ordinary

/-!
# Levels and endpoint factors under the comparison of purifications

Section 47, on the rows; the columns are the rows of the transpose.

* Every proportional class of a table passing the profile law contains
  every level (`exists_proportional_level`), so the sum of a function of the
  level over a class is the same for all classes (`classSum_level_eq`).
* The endpoint factor of the lift normalized at one colour is
  `√(l_{x₀}/l_x)`, a ratio of moduli within one class, hence in the group
  of the comparison (`isPurified_levelRatio`).
* At a presentation of the lift, the sum of a function of the level over
  the rows with a given word does not depend on the word
  (`wordSum_level_eq`): each word carries the same number of classes, one
  per core label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators ComplexConjugate

variable {l r : ℕ}

section Levels

variable {A : Fin l → Fin r → ℂ}

/-- Every proportional class contains a row of every occurring level. -/
theorem exists_proportional_level (law : RowProfileLaw A) (x o : Fin l) :
    ∃ z, RowsProportional A z o ∧ rowLevel A z = rowLevel A x := by
  classical
  have h := levelCount_eq_of_profileLaw law o x (rowLevel A x)
  have pos : 0 < levelCount A x (rowLevel A x) := by
    unfold levelCount
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl A x, rfl⟩⟩
  rw [← h] at pos
  unfold levelCount at pos
  obtain ⟨z, hz⟩ := Finset.card_pos.mp pos
  exact ⟨z, (Finset.mem_filter.mp hz).2⟩

open Classical in
/-- The sum of a function of the level over a proportional class is the same
for all classes. -/
theorem classSum_level_eq {M : Type*} [AddCommMonoid M] (law : RowProfileLaw A) (f : ℝ → M)
    (x x' : Fin l) :
    (∑ z, if RowsProportional A z x then f (rowLevel A z) else 0) =
      ∑ z, if RowsProportional A z x' then f (rowLevel A z) else 0 := by
  classical
  have key : ∀ o, (∑ z, if RowsProportional A z o then f (rowLevel A z) else 0) =
      ∑ v ∈ Finset.univ.image (rowLevel A), levelCount A o v • f v := by
    intro o
    rw [← Finset.sum_fiberwise_of_maps_to (g := rowLevel A) (t := Finset.univ.image (rowLevel A))
      (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_filter]
    calc (∑ z, if rowLevel A z = v then (if RowsProportional A z o then f (rowLevel A z) else 0)
          else 0)
        = ∑ z, if RowsProportional A z o ∧ rowLevel A z = v then f v else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h1 : rowLevel A z = v <;> by_cases h2 : RowsProportional A z o <;>
            simp [h1, h2]
      _ = levelCount A o v • f v := by
          rw [← Finset.sum_filter, Finset.sum_const]
          rfl
  rw [key x, key x']
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [levelCount_eq_of_profileLaw law x x' v]

/-- The ratio `t_x / t_{x₀}` of endpoint factors with `t_x² l_x` constant. -/
theorem endpoint_ratio (live : ∀ x y, A x y ≠ 0) (hr : 0 < r) (t : Fin l → ℝ)
    (pos : ∀ x, 0 < t x) (norm : ∀ x x', t x ^ 2 * rowLevel A x = t x' ^ 2 * rowLevel A x')
    (x x₀ : Fin l) : t x / t x₀ = Real.sqrt (rowLevel A x₀ / rowLevel A x) := by
  have lx := rowLevel_pos live hr x
  have l0 := rowLevel_pos live hr x₀
  have hsq : (t x / t x₀) ^ 2 = rowLevel A x₀ / rowLevel A x := by
    have h := norm x x₀
    have t0 := pos x₀
    rw [div_pow, div_eq_div_iff (by positivity) lx.ne']
    linarith
  rw [← hsq, Real.sqrt_sq (div_pos (pos x) (pos x₀)).le]

end Levels

section Purified

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {B : Fin l → Fin r → ℂ}

/-- `√(l_{x₀}/l_x)` is in the group of the comparison: by the profile law
the class of `x₀` has a row `z` at the level of `x`, and the ratio is
`|B(x₀, y)| / |B(z, y)|`. -/
theorem isPurified_levelRatio (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hB : ∀ x y, IsPurified π (B x y)) (live : ∀ x y, B x y ≠ 0) (hr : 0 < r)
    (law : RowProfileLaw B) (x x₀ : Fin l) :
    IsPurified π ((Real.sqrt (rowLevel B x₀ / rowLevel B x) : ℝ) : ℂ) := by
  obtain ⟨z, ⟨c, hc, hrow⟩, hz⟩ := exists_proportional_level law x x₀
  set y : Fin r := ⟨0, hr⟩
  have l0 := rowLevel_pos live hr x₀
  have lev : rowLevel B z = Complex.normSq c * rowLevel B x₀ := by
    unfold rowLevel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hrow y, map_mul]
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have root : Real.sqrt (rowLevel B x₀ / rowLevel B x) = ‖B x₀ y‖ / ‖B z y‖ := by
    rw [← hz, lev, hrow y, norm_mul, Complex.normSq_eq_norm_sq,
      div_mul_cancel_right₀ l0.ne', Real.sqrt_inv, Real.sqrt_sq hcn.le]
    have hb : 0 < ‖B x₀ y‖ := norm_pos_iff.mpr (live _ _)
    field_simp
  rw [root, Complex.ofReal_div]
  exact isPurified_div π (isPurified_norm pos (hB _ _)) (isPurified_norm pos (hB _ _))

end Purified

section WordSums

variable {m n : ℕ} {A : Fin l → Fin r → ℂ} {E : Fin m → Fin l} {E' : Fin n → Fin r}
  {w : Fin l → ℂ} {w' : Fin r → ℂ}

/-- Copies in a presentation carry the labels of the rows they copy: two copies
have the same labels exactly when their originals are proportional. -/
theorem labels_iff_proportional (G : GridPresentation (copyTable A E E' w w'))
    (onto' : Function.Surjective E') (hw : ∀ x, w x ≠ 0) (hw' : ∀ y, w' y ≠ 0) (i i' : Fin m) :
    (G.leftCore i = G.leftCore i' ∧ G.leftWord i = G.leftWord i') ↔
      RowsProportional A (E i) (E i') := by
  rw [← G.rowsProportional_iff, rowsProportional_copyTable_iff A E E' w w' onto' hw hw']

/-- The sum of a function of the level over the rows whose copies carry a
given word is the same for every word: it is the number of core labels times
the common class sum. -/
theorem wordSum_level_eq (G : GridPresentation (copyTable A E E' w w'))
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (hw : ∀ x, w x ≠ 0) (hw' : ∀ y, w' y ≠ 0) (law : RowProfileLaw A) {M : Type*}
    [AddCommMonoid M] (f : ℝ → M) (s s' : G.Axis → Bool) :
    (∑ x, if G.leftWord (Function.surjInv onto x) = s then f (rowLevel A x) else 0) =
      ∑ x, if G.leftWord (Function.surjInv onto x) = s' then f (rowLevel A x) else 0 := by
  classical
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    simp
  set ι := Function.surjInv onto
  have hι : ∀ x, E (ι x) = x := Function.surjInv_eq onto
  set x₀ : Fin l := ⟨0, hl⟩
  set cs := ∑ z, if RowsProportional A z x₀ then f (rowLevel A z) else 0
  have claim : ∀ s : G.Axis → Bool,
      (∑ x, if G.leftWord (ι x) = s then f (rowLevel A x) else 0) =
        Fintype.card G.Core • cs := by
    intro s
    have split : ∀ x, (if G.leftWord (ι x) = s then f (rowLevel A x) else 0) =
        ∑ a : G.Core, if G.leftCore (ι x) = a ∧ G.leftWord (ι x) = s then f (rowLevel A x)
          else 0 := by
      intro x
      by_cases hs : G.leftWord (ι x) = s
      · simp only [hs, and_true, ↓reduceIte]
        rw [Finset.sum_ite_eq]
        simp
      · simp [hs]
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_comm]
    rw [show Fintype.card G.Core • cs = ∑ _a : G.Core, cs by
      rw [Finset.sum_const, Finset.card_univ]]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨i, hia, his⟩ := G.left_onto a s
    have iff : ∀ x, (G.leftCore (ι x) = a ∧ G.leftWord (ι x) = s) ↔
        RowsProportional A x (E i) := by
      intro x
      have h := labels_iff_proportional G onto' hw hw' (ι x) i
      rw [hι, hia, his] at h
      exact h
    rw [Finset.sum_congr rfl fun x _ => if_congr (iff x) rfl rfl]
    exact classSum_level_eq law f (E i) x₀
  rw [claim s, claim s']

end WordSums

end SymPlGH.Paper.Choices
