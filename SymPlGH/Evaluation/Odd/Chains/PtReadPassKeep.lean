module

public import SymPlGH.Evaluation.Odd.Chains.PtReadPairMidConj
public import SymPlGH.Evaluation.Odd.Chains.PtReadTensorFix

/-!
# A map whose outputs are kept by a tensor of ranges, read at a point (Lemma 15.17)

Lemma 15.17 (the passage of the pair through the third letter keeps J; one position at both
ends of a letter).

`rd_fix_second_of_tensor`: if `M ≫ (f₁ ⊗ f₂) = M`, the cut of the return passage of `t₀` through the first letter
fixes `f₁` at `t₀` and `f₂` is idempotent, then the reading of `M` at `t₀` is fixed by the reading of `f₂` at `t₀` on
the second output letter (the first letter passes literally because `f₁` is fixed by the cut).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

section Keep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The conjugate of a passage keeping a range keeps the conjugated range** (Lemma 15.17): with `ι ≫ ρ = 𝟙` and
`((e ▷ H) ≫ q) ≫ (H ◁ e) = (e ▷ H) ≫ q`, the conjugate of `q` after the conjugate `ê` of `e` on its pair input is
kept by `(ρ ≫ ι) ⊗ ê`. -/
theorem conj_passKeep {H X : C} (ι : H ⟶ X) (ρ : X ⟶ H) (h : ι ≫ ρ = 𝟙 H) (e : H ⊗ H ⟶ H ⊗ H)
    (q : (H ⊗ H) ⊗ H ⟶ H ⊗ (H ⊗ H)) (hJP : ((e ▷ H) ≫ q) ≫ (H ◁ e) = (e ▷ H) ≫ q) :
    ((((ρ ⊗ₘ ρ) ≫ e ≫ (ι ⊗ₘ ι)) ▷ X) ≫ (((ρ ⊗ₘ ρ) ⊗ₘ ρ) ≫ q ≫ (ι ⊗ₘ (ι ⊗ₘ ι)))) ≫
        ((ρ ≫ ι) ⊗ₘ ((ρ ⊗ₘ ρ) ≫ e ≫ (ι ⊗ₘ ι))) =
      (((ρ ⊗ₘ ρ) ≫ e ≫ (ι ⊗ₘ ι)) ▷ X) ≫ (((ρ ⊗ₘ ρ) ⊗ₘ ρ) ≫ q ≫ (ι ⊗ₘ (ι ⊗ₘ ι))) := by
  have h2 : (ι ⊗ₘ ι) ≫ (ρ ⊗ₘ ρ) = 𝟙 _ := tensorHom_retract h h
  have e1 : (((ρ ⊗ₘ ρ) ≫ e ≫ (ι ⊗ₘ ι)) ▷ X) ≫ ((ρ ⊗ₘ ρ) ⊗ₘ ρ) = ((ρ ⊗ₘ ρ) ⊗ₘ ρ) ≫ (e ▷ H) := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, h2, Category.comp_id, Category.id_comp]
  have e2 : (ι ⊗ₘ (ι ⊗ₘ ι)) ≫ ((ρ ≫ ι) ⊗ₘ ((ρ ⊗ₘ ρ) ≫ e ≫ (ι ⊗ₘ ι))) = (H ◁ e) ≫ (ι ⊗ₘ (ι ⊗ₘ ι)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    rw [← Category.assoc ι ρ ι, h, ← Category.assoc (ι ⊗ₘ ι) (ρ ⊗ₘ ρ), h2]
    simp only [Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e1, e2, ← Category.assoc (e ▷ H), ← Category.assoc ((e ▷ H) ≫ q), hJP]
  simp only [Category.assoc]
  rw [reassoc_of% e1]

/-- The conjugate of an idempotent by a retraction is idempotent. -/
theorem conj_idem_retract {A B : C} {ι : A ⟶ B} {ρ : B ⟶ A} (h : ι ≫ ρ = 𝟙 A) {R : A ⟶ A} (hR : R ≫ R = R) :
    (ρ ≫ R ≫ ι) ≫ (ρ ≫ R ≫ ι) = ρ ≫ R ≫ ι := by
  simp only [Category.assoc]
  rw [← Category.assoc ι ρ, h, Category.id_comp, ← Category.assoc R R, hR]

/-- A tensor whose first factor is idempotent absorbs that factor on the first letter. -/
theorem tensorHom_whiskerRight_idem {X Y Z : C} {f : X ⟶ X} (hf : f ≫ f = f) (g : Y ⟶ Z) :
    (f ⊗ₘ g) ≫ (f ▷ Z) = f ⊗ₘ g := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hf, Category.comp_id]

end Keep

namespace PtRead

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- A map absorbing `f ▷ Y` on the left reads at `t₀` with its rows expanded by `f` on the first letter. -/
theorem rd_row_of_whiskerRight {X Y Z : C} (hY : K.wire Y) {m : Z ⟶ X ⊗ Y} {f : X ⟶ X} (hm : K.act m)
    (hf : K.act f) (hmf : m ≫ (f ▷ Y) = m) (t₀ : K.Pt) (V : K.ι X) (W : K.ι Y) (z : K.Pt × K.ι Z) :
    K.rd m (t₀, K.pt X Y V W) z = ∑ V', K.rd f (t₀, V) (t₀, V') * K.rd m (t₀, K.pt X Y V' W) z := by
  have hw := K.act_whiskerRight hY hf
  conv_lhs => rw [← hmf, K.rd_comp hm hw]
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun b _ => by
    rw [K.rd_diag hw _ _ (Ne.symm hs), zero_mul]) (by simp), K.sum_tens]
  refine Finset.sum_congr rfl fun V' _ => ?_
  rw [Finset.sum_eq_single W (fun W' _ hW => by rw [K.rd_whiskerRight hY hf]; simp [Ne.symm hW]) (by simp),
    K.rd_whiskerRight hY hf]
  simp

/-- The reading at `t₀` of `(f ▷ Y) ≫ q` against the columns: the reading of `q` followed by `f` on the first letter. -/
theorem rd_whiskerRight_comp_pt {X Y Z : C} (hY : K.wire Y) {f : X ⟶ X} {q : X ⊗ Y ⟶ Z} (hf : K.act f)
    (hq : K.act q) (t₀ : K.Pt) (r : K.ι Z) (V' : K.ι X) (w : K.ι Y) :
    K.rd ((f ▷ Y) ≫ q) (t₀, r) (t₀, K.pt X Y V' w) =
      ∑ V, K.rd q (t₀, r) (t₀, K.pt X Y V w) * K.rd f (t₀, V) (t₀, V') := by
  rw [K.rd_comp (K.act_whiskerRight hY hf) hq, K.mul_rd_whiskerRight_pt hY hf]

/-- **The reading at `t₀` of a map kept by a tensor of ranges is fixed by the second range** (Lemma 15.17). -/
theorem rd_fix_second_of_tensor {Z X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂) {M : Z ⟶ X₁ ⊗ X₂}
    {f₁ : X₁ ⟶ X₁} {f₂ : X₂ ⟶ X₂} (hM : K.act M) (hf₁ : K.act f₁) (hf₂ : K.act f₂)
    (hp : (K.pass X₁)ᴴ * K.pass X₁ = 1) (t₀ : K.Pt)
    (hfix : ∀ a b, ∑ c, K.passCut X₁ t₀ t₀ a c * K.rd f₁ (t₀, c) (t₀, b) = K.rd f₁ (t₀, a) (t₀, b))
    (hidem : f₂ ≫ f₂ = f₂) (hMf : M ≫ (f₁ ⊗ₘ f₂) = M) (a : K.ι X₁) (b : K.ι X₂) (z : K.ι Z) :
    ∑ b', K.rd f₂ (t₀, b) (t₀, b') * K.rd M (t₀, K.pt X₁ X₂ a b') (t₀, z) = K.rd M (t₀, K.pt X₁ X₂ a b) (t₀, z) := by
  have hT : K.act (f₁ ⊗ₘ f₂) := by
    rw [MonoidalCategory.tensorHom_def]
    exact K.act_comp (K.act_whiskerRight h₂ hf₁) (K.act_whiskerLeft h₁ hf₂)
  have hexp : ∀ a b, K.rd M (t₀, K.pt X₁ X₂ a b) (t₀, z) = ∑ a', ∑ b', K.rd f₁ (t₀, a) (t₀, a') *
      K.rd f₂ (t₀, b) (t₀, b') * K.rd M (t₀, K.pt X₁ X₂ a' b') (t₀, z) := by
    intro a b
    rw [K.rd_pt_of_comp hM hT hMf t₀ _ z, K.sum_tens]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [K.rd_tensorHom_of_fix h₁ h₂ hf₁ hf₂ hp t₀ hfix]
  have hid : ∀ b b', ∑ c, K.rd f₂ (t₀, b) (t₀, c) * K.rd f₂ (t₀, c) (t₀, b') = K.rd f₂ (t₀, b) (t₀, b') :=
    fun b b' => (K.rd_pt_of_comp hf₂ hf₂ hidem t₀ b b').symm
  calc ∑ b', K.rd f₂ (t₀, b) (t₀, b') * K.rd M (t₀, K.pt X₁ X₂ a b') (t₀, z)
      = ∑ a', ∑ b'', K.rd f₁ (t₀, a) (t₀, a') *
          (∑ b', K.rd f₂ (t₀, b) (t₀, b') * K.rd f₂ (t₀, b') (t₀, b'')) * K.rd M (t₀, K.pt X₁ X₂ a' b'') (t₀, z) := by
        simp only [hexp a, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b'' _ => Finset.sum_congr rfl fun b' _ => by ring
    _ = K.rd M (t₀, K.pt X₁ X₂ a b) (t₀, z) := by
        simp only [hid]
        exact (hexp a b).symm

/-- **The passage of the product after a range on the passed pair is kept by that range** (Lemma 15.17): if the
rows of `N` absorb the range `g` on the pair `V` and `(g ▷ X₁) ≫ q` is kept by `f₁ ⊗ g` with `f₁` fixed by the return
cut at `t₀`, the passage `pairMidPass q N t₀ a ·` is fixed by the reading of `g` at `t₀` on the passed pair. -/
theorem pairMidPass_fix {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂) {q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)}
    {g : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂} {f₁ : X₁ ⟶ X₁} (hq : K.act q) (hg : K.act g) (hf₁ : K.act f₁)
    (hp : (K.pass X₁)ᴴ * K.pass X₁ = 1) (t₀ : K.Pt)
    (hfix : ∀ a b, ∑ c, K.passCut X₁ t₀ t₀ a c * K.rd f₁ (t₀, c) (t₀, b) = K.rd f₁ (t₀, a) (t₀, b))
    (hidem : g ≫ g = g) (hMf : ((g ▷ X₁) ≫ q) ≫ (f₁ ⊗ₘ g) = (g ▷ X₁) ≫ q) {γ : Type} [Fintype γ]
    (N : Matrix (K.Pt × K.ι ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))) γ ℂ)
    (hN : ∀ V W c, N (t₀, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) V W) c =
      ∑ V', K.rd g (t₀, V) (t₀, V') * N (t₀, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) V' W) c)
    (a b : K.ι X₁ × K.ι X₂) (c : γ) :
    ∑ b' : K.ι X₁ × K.ι X₂, K.rd g (t₀, K.pt X₁ X₂ b.1 b.2) (t₀, K.pt X₁ X₂ b'.1 b'.2) * K.pairMidPass q N t₀ a b' c =
      K.pairMidPass q N t₀ a b c := by
  have hJ := K.wire_tensor h₁ h₂
  have hM : K.act ((g ▷ X₁) ≫ q) := K.act_comp (K.act_whiskerRight h₁ hg) hq
  -- the passage through the range on the pair
  have hP : ∀ b : K.ι X₁ × K.ι X₂, K.pairMidPass q N t₀ a b c = ∑ w₁, ∑ V',
      K.rd ((g ▷ X₁) ≫ q) (t₀, K.pt X₁ (X₁ ⊗ X₂) a.1 (K.pt X₁ X₂ b.1 b.2)) (t₀, K.pt (X₁ ⊗ X₂) X₁ V' w₁) *
        N (t₀, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) V' (K.pt X₁ X₂ w₁ a.2)) c := by
    intro b
    unfold pairMidPass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    simp only [K.rd_whiskerRight_comp_pt h₁ hg hq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [hN V _ c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V' _ => by ring
  have hG := fun (b'' : K.ι (X₁ ⊗ X₂)) (z : K.ι ((X₁ ⊗ X₂) ⊗ X₁)) =>
    K.rd_fix_second_of_tensor h₁ hJ hM hf₁ hg hp t₀ hfix hidem hMf a.1 b'' z
  rw [hP b]
  conv_lhs => arg 2; ext b'; rw [hP b']
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V' _ => ?_
  have e := hG (K.pt X₁ X₂ b.1 b.2) (K.pt (X₁ ⊗ X₂) X₁ V' w₁)
  rw [K.sum_tens] at e
  rw [← e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b₂ _ => by ring

end PtRead

end SymPlGH.Evaluation.Odd.Chains
