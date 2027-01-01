module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegMul

/-!
# The module law of a left action read at the point where it is cut (Lemma 15.17)

Lemma 15.17 (the left leg acts by the left action on `S`), Lemma 15.17 (one position at both
ends of a letter).

A left action `l : H W → W` with the module law `(μ ▷ W) l = α (H ◁ l) l`, read as zero at every point but `t₀`, has
at `t₀` the module law twisted by the passage of `t₀` through `H` (`cutLAct_mul_twisted`):
`Σ_(b₁) Q(b₁, b) L_(b₁) L_(b') = Σ_d μ_(t₀)(d | b, b') L_d`, `L_b = cutLAct l t₀ b` and `Q = passCut H t₀ t₀`: the
second factor acts at the points reached by passing `H`, and only `t₀` survives the cut. When `Q` fixes the first
factor, `Σ_(b₁) Q(b₁, b) L_(b₁) = L_b`, this is the module law at `t₀` (`cutLAct_mul_of_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- A left whiskered map read at the point `t₀` where the map is cut: only `t₀` is reached. -/
theorem rd_whiskerLeft_cut {H Y Y' : C} (hH : K.wire H) {f : Y ⟶ Y'} (hf : K.act f) (t₀ : K.Pt)
    (hcut : ∀ s, s ≠ t₀ → ∀ y' y, K.rd f (s, y') (s, y) = 0) (b₁ b : K.ι H) (y' : K.ι Y') (y : K.ι Y) :
    K.rd (H ◁ f) (t₀, K.pt H Y' b₁ y') (t₀, K.pt H Y b y) = K.passCut H t₀ t₀ b₁ b * K.rd f (t₀, y') (t₀, y) := by
  rw [K.rd_whiskerLeft hH hf]
  simp only [K.tens_pt, passCut, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun s' _ => by
    by_cases hss : s = s'
    · subst hss; rw [hcut s hs]; ring
    · rw [K.rd_diag hf _ _ hss]; ring) (by simp)]
  rw [Finset.sum_eq_single t₀ (fun s' _ hs => by rw [K.rd_diag hf _ _ (Ne.symm hs)]; ring) (by simp)]
  ring

/-- **The module law of a left action at the point where it is cut, twisted by the passage of the point through `H`**
(Lemma 15.17): `Σ_(b₁) Q(b₁, b) L_(b₁) L_(b') = Σ_d μ_(t₀)(d | b, b') L_d`, `Q = passCut H t₀ t₀`. -/
theorem cutLAct_mul_twisted {H W : C} (hH : K.wire H) (hW : K.wire W) {l : H ⊗ W ⟶ W} {μ : H ⊗ H ⟶ H}
    (hl : K.act l) (hμ : K.act μ) (hlaw : (μ ▷ W) ≫ l = (α_ H H W).hom ≫ (H ◁ l) ≫ l) (t₀ : K.Pt)
    (hcut : ∀ s, s ≠ t₀ → ∀ x' u, K.rd l (s, x') (s, u) = 0) (b b' : K.ι H) :
    ∑ b₁, K.passCut H t₀ t₀ b₁ b • (K.cutLAct l t₀ b₁ * K.cutLAct l t₀ b') =
      ∑ d, K.rd μ (t₀, d) (t₀, K.pt H H b b') • K.cutLAct l t₀ d := by
  have a1 := K.act_whiskerRight hW hμ
  have a2 := K.act_assoc_hom hH hH hW
  have a3 := K.act_whiskerLeft hH hl
  ext x' x
  have h := congrFun (congrFun (congrArg K.rd hlaw) (t₀, x')) (t₀, K.pt (H ⊗ H) W (K.pt H H b b') x)
  -- the left side of the law
  have hL : K.rd ((μ ▷ W) ≫ l) (t₀, x') (t₀, K.pt (H ⊗ H) W (K.pt H H b b') x) =
      (∑ d, K.rd μ (t₀, d) (t₀, K.pt H H b b') • K.cutLAct l t₀ d) x' x := by
    rw [K.rd_comp a1 hl, K.rd_mul_apply_pt hl, K.sum_tens]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cutLAct]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single x (fun x₁ _ hx => by
      rw [K.rd_whiskerRight hW hμ]; simp [hx]) (by simp)]
    rw [K.rd_whiskerRight hW hμ]
    simp only [K.tens_pt, ite_true, mul_one]
    ring
  -- the associator moves the coordinates
  have hA : ∀ u : K.ι (H ⊗ W),
      (K.rd (H ◁ l) * K.rd (α_ H H W).hom) (t₀, u) (t₀, K.pt (H ⊗ H) W (K.pt H H b b') x) =
        K.rd (H ◁ l) (t₀, u) (t₀, K.pt H (H ⊗ W) b (K.pt H W b' x)) := by
    intro u
    rw [K.rd_mul_apply_pt a3, K.sum_tens]
    rw [Finset.sum_eq_single b (fun b₅ _ hb => Finset.sum_eq_zero fun v _ => by
      rw [K.rd_assoc_hom hH hH hW]; simp [hb]) (by simp)]
    rw [K.sum_tens, Finset.sum_eq_single b' (fun b₅ _ hb => Finset.sum_eq_zero fun v _ => by
      rw [K.rd_assoc_hom hH hH hW]; simp [hb]) (by simp)]
    rw [Finset.sum_eq_single x (fun x₅ _ hx => by
      rw [K.rd_assoc_hom hH hH hW]; simp [hx]) (by simp)]
    rw [K.rd_assoc_hom hH hH hW]
    simp
  -- the right side of the law
  have hR : K.rd ((α_ H H W).hom ≫ (H ◁ l) ≫ l) (t₀, x') (t₀, K.pt (H ⊗ H) W (K.pt H H b b') x) =
      (∑ b₁, K.passCut H t₀ t₀ b₁ b • (K.cutLAct l t₀ b₁ * K.cutLAct l t₀ b')) x' x := by
    rw [K.rd_comp a2 (K.act_comp a3 hl), K.rd_comp a3 hl, Matrix.mul_assoc, K.rd_mul_apply_pt hl]
    simp only [hA]
    rw [K.sum_tens]
    simp only [K.rd_whiskerLeft_cut hH hl t₀ hcut, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, cutLAct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun x₁ _ => by ring
  exact hR.symm.trans (h.symm.trans hL)

end PtRead

end SymPlGH.Evaluation.Odd.Chains
