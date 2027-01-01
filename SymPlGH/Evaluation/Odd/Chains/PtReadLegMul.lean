module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnitR
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegSupport

/-!
# The module law of a right action read at a point (Lemma 15.17)

Lemma 15.17 (the right leg acts by the right action on `Sᵛ`).

A right action `r : Wᵛ H → Wᵛ` read at the point `t`, `r_t(a)(y', y) = r(t, y' | t, y, a)` (`legAt`), satisfies the
module law of the map, `(r ▷ H) r = α (Wᵛ ◁ μ) r`, as `r_t(a') r_t(a) = Σ_(c, s) μ_s(c | a, a') r_t(c) Q^s_t`
(`legAt_mul`): the product `μ` beside `Wᵛ` is read at the points `s` reached past `Wᵛ`, weighted by the cuts
`Q^s_t = passCut Wᵛ s t`. When `r_t(c)` is cut to `t₀` on the right (`r_t(c) Q^s_t = 0` for `s ≠ t₀`) this is the
module law at `t` with the product read at `t₀` (`legAt_mul_of_cut`). For the right leg of a chart read at `t₀` only,
cut by `e` reading as `Q^(t₀)_t`, the cut leg `R_(t, a)` is `r_t(a)` and has the module law with the product read at
`t₀` (`cutRAct_legR_mul_of_support`).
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

/-- **A right action read at a point**: `r_t(a)(y', y) = r(t, y' | t, y, a)`. -/
def legAt {Wv H : C} (r : Wv ⊗ H ⟶ Wv) (t : K.Pt) (a : K.ι H) : Matrix (K.ι Wv) (K.ι Wv) ℂ :=
  fun y' y => K.rd r (t, y') (t, K.pt Wv H y a)

/-- A product with the reading of a map at a point on the left is summed at that point only. -/
theorem rd_mul_apply_pt {X Y : C} {f : X ⟶ Y} (hf : K.act f) {γ : Type} (M : Matrix (K.Pt × K.ι X) γ ℂ)
    (t : K.Pt) (y : K.ι Y) (w : γ) :
    (K.rd f * M) (t, y) w = ∑ y₃, K.rd f (t, y) (t, y₃) * M (t, y₃) w := by
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun _ _ => by
    rw [K.rd_diag hf _ _ (Ne.symm hs), zero_mul]) (by simp)]

/-- **The module law of a right action read at a point** (Lemma 15.17):
`r_t(a') r_t(a) = Σ_(c, s) μ_s(c | a, a') r_t(c) Q^s_t`. -/
theorem legAt_mul {Wv H : C} (hWv : K.wire Wv) (hH : K.wire H) {r : Wv ⊗ H ⟶ Wv} {μ : H ⊗ H ⟶ H}
    (hr : K.act r) (hμ : K.act μ) (hlaw : (r ▷ H) ≫ r = (α_ Wv H H).hom ≫ (Wv ◁ μ) ≫ r) (t : K.Pt) (a a' : K.ι H) :
    K.legAt r t a' * K.legAt r t a =
      ∑ c, ∑ s, K.rd μ (s, c) (s, K.pt H H a a') • (K.legAt r t c * K.passCut Wv s t) := by
  have a1 := K.act_whiskerRight hH hr
  have a2 := K.act_assoc_hom hWv hH hH
  have a3 := K.act_whiskerLeft hWv hμ
  ext y' y
  have h := congrFun (congrFun (congrArg K.rd hlaw) (t, y')) (t, K.pt (Wv ⊗ H) H (K.pt Wv H y a) a')
  -- the left side
  have hL : K.rd ((r ▷ H) ≫ r) (t, y') (t, K.pt (Wv ⊗ H) H (K.pt Wv H y a) a') =
      (K.legAt r t a' * K.legAt r t a) y' y := by
    rw [K.rd_comp a1 hr, K.rd_mul_apply_pt hr, K.sum_tens, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y₄ _ => ?_
    rw [Finset.sum_eq_single a' (fun b _ hb => by
      rw [K.rd_whiskerRight hH hr]; simp [hb]) (by simp)]
    rw [K.rd_whiskerRight hH hr]
    simp [legAt]
  -- the right side
  have hW : ∀ y₄ c, K.rd (Wv ◁ μ) (t, K.pt Wv H y₄ c) (t, K.pt Wv (H ⊗ H) y (K.pt H H a a')) =
      ∑ s, K.rd μ (s, c) (s, K.pt H H a a') * K.passCut Wv s t y₄ y := by
    intro y₄ c
    rw [K.rd_whiskerLeft hWv hμ]
    simp only [K.tens_pt]
    have e1 : ∀ z s, ∑ s', star (K.pass Wv (z, s) (t, y₄)) * K.rd μ (s, c) (s', K.pt H H a a') *
        K.pass Wv (z, s') (t, y) =
        star (K.pass Wv (z, s) (t, y₄)) * K.rd μ (s, c) (s, K.pt H H a a') * K.pass Wv (z, s) (t, y) :=
      fun z s => Finset.sum_eq_single s (fun s' _ h => by rw [K.rd_diag hμ _ _ (Ne.symm h)]; ring) (by simp)
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [passCut, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hA : ∀ u : K.ι (Wv ⊗ H),
      (K.rd (Wv ◁ μ) * K.rd (α_ Wv H H).hom) (t, u) (t, K.pt (Wv ⊗ H) H (K.pt Wv H y a) a') =
        K.rd (Wv ◁ μ) (t, u) (t, K.pt Wv (H ⊗ H) y (K.pt H H a a')) := by
    intro u
    rw [K.rd_mul_apply_pt a3, K.sum_tens]
    rw [Finset.sum_eq_single y (fun y₅ _ hy => Finset.sum_eq_zero fun v _ => by
      rw [K.rd_assoc_hom hWv hH hH]; simp [hy]) (by simp)]
    rw [K.sum_tens, Finset.sum_eq_single a (fun a₅ _ ha => Finset.sum_eq_zero fun b _ => by
      rw [K.rd_assoc_hom hWv hH hH]; simp [ha]) (by simp)]
    rw [Finset.sum_eq_single a' (fun b _ hb => by
      rw [K.rd_assoc_hom hWv hH hH]; simp [hb]) (by simp)]
    rw [K.rd_assoc_hom hWv hH hH]
    simp
  have hR : K.rd ((α_ Wv H H).hom ≫ (Wv ◁ μ) ≫ r) (t, y') (t, K.pt (Wv ⊗ H) H (K.pt Wv H y a) a') =
      (∑ c, ∑ s, K.rd μ (s, c) (s, K.pt H H a a') • (K.legAt r t c * K.passCut Wv s t)) y' y := by
    rw [K.rd_comp a2 (K.act_comp a3 hr), K.rd_comp a3 hr, Matrix.mul_assoc, K.rd_mul_apply_pt hr]
    simp only [hA]
    rw [K.sum_tens]
    simp only [hW, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, legAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y₄ _ => by ring
  exact hL.symm.trans (h.trans hR)

/-- **The module law of a right action at a point when its reading is cut to `t₀` on the right** (Lemma 15.17):
with `r_t(c) Q^s_t = 0` for `s ≠ t₀` and `r_t(c) Q^(t₀)_t = r_t(c)`, `r_t(a') r_t(a) = Σ_c μ_(t₀)(c | a, a') r_t(c)`. -/
theorem legAt_mul_of_cut {Wv H : C} (hWv : K.wire Wv) (hH : K.wire H) {r : Wv ⊗ H ⟶ Wv} {μ : H ⊗ H ⟶ H}
    (hr : K.act r) (hμ : K.act μ) (hlaw : (r ▷ H) ≫ r = (α_ Wv H H).hom ≫ (Wv ◁ μ) ≫ r) (t₀ t : K.Pt)
    (hoff : ∀ c s, s ≠ t₀ → K.legAt r t c * K.passCut Wv s t = 0)
    (hon : ∀ c, K.legAt r t c * K.passCut Wv t₀ t = K.legAt r t c) (a a' : K.ι H) :
    K.legAt r t a' * K.legAt r t a = ∑ c, K.rd μ (t₀, c) (t₀, K.pt H H a a') • K.legAt r t c := by
  rw [K.legAt_mul hWv hH hr hμ hlaw t a a']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single t₀ (fun s _ hs => by rw [hoff c s hs, smul_zero]) (by simp), hon]

/-- The cut right leg is the cut `Q^(t₀)_t` of the leg read at `t`. -/
theorem cutRAct_eq_passCut_mul {Wd X₁ : C} (r : Wd ⊗ X₁ ⟶ Wd) (t₀ t : K.Pt) (a : K.ι X₁) :
    K.cutRAct r t₀ (t, a) = K.passCut Wd t₀ t * K.legAt r t a := by
  ext y' y
  simp only [cutRAct, passCut, legAt, Matrix.mul_apply, Finset.sum_mul]

/-- A right action followed by a map reading as the cut `Q^(t₀)_t` reads at `t` as the cut of the action. -/
theorem legAt_comp_cut {Wv H : C} {r₀ : Wv ⊗ H ⟶ Wv} {e : Wv ⟶ Wv} (hr₀ : K.act r₀) (he : K.act e) (t₀ t : K.Pt)
    (her : ∀ y y', K.rd e (t, y) (t, y') = K.passCut Wv t₀ t y y') (a : K.ι H) :
    K.legAt (r₀ ≫ e) t a = K.passCut Wv t₀ t * K.legAt r₀ t a := by
  ext y' y
  simp only [legAt]
  rw [K.rd_comp hr₀ he, K.rd_mul_apply_pt he, Matrix.mul_apply]
  simp only [her]
  rfl

/-- **The module law of the cut right leg of a chart read at one point** (Lemma 15.17): for the leg
`(Wᵛ ◁ χ) α⁻¹ (ev ▷ Wᵛ) λ e` of a chart read at `t₀` only, with the map law `(r ▷ H) r = α (Wᵛ ◁ μ) r`, the cut
idempotent and orthogonal to the cuts at the other points, `R_(t, a') R_(t, a) = Σ_c μ_(t₀)(c | a, a') R_(t, c)`. -/
theorem cutRAct_legR_mul_of_support {W Wv H : C} (hW : K.wire W) (hWv : K.wire Wv) (hH : K.wire H)
    {χ : H ⟶ W ⊗ Wv} {ev : Wv ⊗ W ⟶ 𝟙_ C} {e : Wv ⟶ Wv} {μ : H ⊗ H ⟶ H} (hχ : K.act χ) (hev : K.act ev)
    (hlu : K.act (λ_ Wv).hom) (he : K.act e) (hμ : K.act μ) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt) (o₀ : K.ι (𝟙_ C))
    (ho : ∀ o, o = o₀)
    (hevr : ∀ s s' o v, K.rd ev (s, o) (s', v) = if s = s' ∧ σ (K.tens Wv W v).1 = (K.tens Wv W v).2 then 1 else 0)
    (hlr : ∀ u w, K.rd (λ_ Wv).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens (𝟙_ C) Wv w.2).2 then 1 else 0)
    (her : ∀ t y y', K.rd e (t, y) (t, y') = K.passCut Wv t₀ t y y')
    (hχs : ∀ s, s ≠ t₀ → ∀ w b, K.rd χ (s, w) (s, b) = 0)
    (hlaw : (((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) ▷ H) ≫
        ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) =
      (α_ Wv H H).hom ≫ (Wv ◁ μ) ≫ ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e))
    (t : K.Pt) (hidem : K.passCut Wv t₀ t * K.passCut Wv t₀ t = K.passCut Wv t₀ t)
    (hcol : ∀ s, s ≠ t₀ → K.passCut Wv t₀ t * K.passCut Wv s t = 0) (a a' : K.ι H) :
    K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, a') *
        K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, a) =
      ∑ c, K.rd μ (t₀, c) (t₀, K.pt H H a a') •
        K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, c) := by
  have aT : K.act ((α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) :=
    K.act_comp (K.act_assoc_inv hWv hW hWv) (K.act_comp (K.act_whiskerRight hWv hev) hlu)
  have a0 : K.act ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) :=
    K.act_comp (K.act_whiskerLeft hWv hχ) aT
  have hL : (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e =
      ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom) ≫ e := by simp only [Category.assoc]
  have aL : K.act ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) := hL ▸ K.act_comp a0 he
  -- the cut leg is the leg read at `t`
  have hCL : ∀ c, K.cutRAct ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t₀ (t, c) =
      K.legAt ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t c := fun c => by
    rw [K.cutRAct_eq_passCut_mul, hL, K.legAt_comp_cut a0 he t₀ t (her t), ← Matrix.mul_assoc, hidem]
  -- its form
  have hF : ∀ c, K.legAt ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t c =
      K.passCut Wv t₀ t * (K.passCut Wv t₀ t * (K.chartAt χ σ t₀ c * K.passCut Wv t₀ t)) := fun c =>
    (hCL c).symm.trans (K.cutRAct_legR_of_support hW hWv hχ hev hlu he σ t₀ o₀ ho hevr hlr her hχs t c)
  have hoff : ∀ c s, s ≠ t₀ → K.legAt ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t c *
      K.passCut Wv s t = 0 := fun c s hs => by
    rw [hF, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hcol s hs, Matrix.mul_zero, Matrix.mul_zero,
      Matrix.mul_zero]
  have hon : ∀ c, K.legAt ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t c *
      K.passCut Wv t₀ t = K.legAt ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ev ▷ Wv) ≫ (λ_ Wv).hom ≫ e) t c := fun c => by
    rw [hF, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hidem]
  simp only [hCL]
  exact K.legAt_mul_of_cut hWv hH aL hμ hlaw t₀ t hoff hon a a'

end PtRead

end SymPlGH.Evaluation.Odd.Chains
