module

public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead

/-!
# The unit law of a chart read at one point, and charts cut at the output (Lemma 15.17)

Lemma 15.17 (the legs of the chart), Lemmas 15.17 and 15.16 (the
chart carries the unit), Lemma 15.17 (the reading at the points is diagonal in the points).

For a reading `K` at the points of a reference:

* `PtRead.sum_rd_unit_mul_rd`: the column at a point `t` of a state `u` weights the block of a map `χ` at `t` into
  the column of `u ≫ χ` at `t`;
* `PtRead.rd_comp_comp_eq_zero`: a composite `f ≫ g ≫ h` whose middle map reads as zero at every point other than
  `t₀` reads as zero at those points;
* `PtRead.chart_unit_read`, `PtRead.chart_unit_read_off`: the unit law `Σ_b η_b χ_(t₀)(pt x' z | b) = c [σ z = x']`
  of a chart from the reading of `u ≫ χ`, and its vanishing at the other points when the chart is cut at the output.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

namespace PtRead

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- **The column of a state at a point weights the block of a map at that point into the column of the composite**:
`Σ_b u_t(b) χ_t(w | b) = (u ≫ χ)_t(w)`, the reading of `χ` being diagonal in the points. -/
theorem sum_rd_unit_mul_rd {U H Z : C} {u : U ⟶ H} {χ : H ⟶ Z} (hu : K.act u) (hχ : K.act χ) (t : K.Pt)
    (w : K.ι Z) (o : K.ι U) :
    ∑ b, K.rd u (t, b) (t, o) * K.rd χ (t, w) (t, b) = K.rd (u ≫ χ) (t, w) (t, o) := by
  rw [K.rd_comp hu hχ, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun b _ => by
      rw [K.rd_diag hχ (t, w) (s, b) (Ne.symm hs), zero_mul]) (fun h => absurd (Finset.mem_univ t) h)]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **A composite whose middle map vanishes off a point vanishes off that point**: if `g` reads as zero at every
point `s ≠ t₀`, so does `f ≫ g ≫ h`, the reading of `h` being diagonal in the points. -/
theorem rd_comp_comp_eq_zero {A B B' Z : C} {f : A ⟶ B} {g : B ⟶ B'} {h : B' ⟶ Z} (hf : K.act f) (hg : K.act g)
    (hh : K.act h) (t₀ : K.Pt) (hg0 : ∀ s, s ≠ t₀ → ∀ v z, K.rd g (s, v) z = 0) (s : K.Pt) (hs : s ≠ t₀)
    (w : K.ι Z) (a : K.Pt × K.ι A) : K.rd (f ≫ g ≫ h) (s, w) a = 0 := by
  rw [K.rd_comp hf (K.act_comp hg hh), K.rd_comp hg hh, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  obtain ⟨s', v⟩ := y
  by_cases e : s' = s
  · subst e
    rw [hg0 s' hs v x, mul_zero, zero_mul]
  · rw [K.rd_diag hh (s, w) (s', v) (Ne.symm e), zero_mul, zero_mul]

/-- **The unit law of a chart read at a point** (Lemmas 15.16 and 15.17): if `u ≫ χ` reads at `t₀` as `c` times the
pairing `[σ z = x']` of the coordinates of the two letters, the column `η` of `u` at `t₀` weights the block of `χ` at
`t₀` into `c [σ z = x']`. -/
theorem chart_unit_read {U H W Wv : C} {u : U ⟶ H} {χ : H ⟶ W ⊗ Wv} (hu : K.act u) (hχ : K.act χ) (t₀ : K.Pt)
    (o : K.ι U) (σ : K.ι Wv ≃ K.ι W) (c : ℂ)
    (hU : ∀ x' z, K.rd (u ≫ χ) (t₀, K.pt W Wv x' z) (t₀, o) = if σ z = x' then c else 0) (x' : K.ι W)
    (z : K.ι Wv) :
    ∑ b, K.rd u (t₀, b) (t₀, o) * K.rd χ (t₀, K.pt W Wv x' z) (t₀, b) = if σ z = x' then c else 0 :=
  (K.sum_rd_unit_mul_rd hu hχ t₀ _ o).trans (hU x' z)

/-- **A chart cut at the output by a map vanishing off a point reads as zero off that point**: for
`χ = χ ≫ (a ≫ g ≫ a')` with `g` zero off `t₀`, every weighted sum of the block of `χ` at `s ≠ t₀` vanishes. -/
theorem chart_unit_read_off {H Z Z' : C} {χ : H ⟶ Z} {a : Z ⟶ Z'} {g : Z' ⟶ Z'} {a' : Z' ⟶ Z} (hχ : K.act χ)
    (ha : K.act a) (hg : K.act g) (ha' : K.act a') (t₀ : K.Pt) (hg0 : ∀ s, s ≠ t₀ → ∀ v z, K.rd g (s, v) z = 0)
    (hcut : χ = χ ≫ a ≫ g ≫ a') (η : K.ι H → ℂ) (s : K.Pt) (hs : s ≠ t₀) (w : K.ι Z) :
    ∑ b, η b * K.rd χ (s, w) (s, b) = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  have e : K.rd χ (s, w) (s, b) = 0 := by
    rw [hcut, ← Category.assoc]
    exact K.rd_comp_comp_eq_zero (K.act_comp hχ ha) hg ha' t₀ hg0 s hs w (s, b)
  rw [e, mul_zero]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
