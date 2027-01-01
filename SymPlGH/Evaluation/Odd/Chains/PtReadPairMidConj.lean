module

public import SymPlGH.Evaluation.Odd.Chains.PtReadPairMidMul
public import SymPlGH.Evaluation.Odd.Chains.RangeLetters

/-!
# The product conjugated into wire words, read at a point (Lemma 15.17)

Lemma 15.17 (the product; one position at both ends of a letter), Lemma 15.17 (the reading at the pair of slots).

* `pairMidMul_conj`: the product of a pair `H₁ H₂` conjugated by split isometries `ι_k : H_k → X_k`
  (`ι_k ≫ ρ_k = 𝟙`) is the product of the conjugated passage and products on `X₁ X₂`.
* `rd_fix_of_comp_fix`: a map absorbing a map whose reading at `t₀` is fixed by the cut of the return passage has its
  reading at `t₀` fixed by that cut (the outputs of a product in the range of the probes).
* `rd_pairMidMul_mul_pt_literal`: the product at `t₀`, followed by any matrix `N`, in the form
  `Σ_(w, v) P(w, v) m₁(c | w₁, v₁) m₂(d | v₂, w₂)`: the first pair `v` passes the first letter `w₁` of the second by
  `q`, the first letters multiply in reversed order and the second letters in order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

section Conj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The product of a pair read in itself**, with the pair object taken from the letters. -/
abbrev pairMidMulId {X₁ X₂ : C} (q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)) (m₁ : X₁ ⊗ X₁ ⟶ X₁)
    (m₂ : X₂ ⊗ X₂ ⟶ X₂) : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂ :=
  pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂

/-- The product of a pair read in itself, without the identities. -/
theorem pairMidMul_id_def {X₁ X₂ : C} (q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)) (m₁ : X₁ ⊗ X₁ ⟶ X₁)
    (m₂ : X₂ ⊗ X₂ ⟶ X₂) :
    pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂ =
      (α_ (X₁ ⊗ X₂) X₁ X₂).inv ≫ (q ▷ X₂) ≫ (α_ X₁ (X₁ ⊗ X₂) X₂).hom ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫
        (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ (m₁ ⊗ₘ m₂) := by
  unfold pairMidMul
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- **The product conjugated by split isometries of the letters** (Lemma 15.17): with `ι_k ≫ ρ_k = 𝟙`, the
conjugate `(ρ ⊗ ρ) ⊗ (ρ ⊗ ρ) ≫ M ≫ (ι ⊗ ι)` of the product of `H₁ H₂` is the product on `X₁ X₂` of the
conjugated passage and the conjugated products. -/
theorem pairMidMul_conj {H₁ H₂ X₁ X₂ : C} (ι₁ : H₁ ⟶ X₁) (ρ₁ : X₁ ⟶ H₁) (ι₂ : H₂ ⟶ X₂) (ρ₂ : X₂ ⟶ H₂)
    (h₁ : ι₁ ≫ ρ₁ = 𝟙 H₁) (h₂ : ι₂ ≫ ρ₂ = 𝟙 H₂) (q : (H₁ ⊗ H₂) ⊗ H₁ ⟶ H₁ ⊗ (H₁ ⊗ H₂))
    (m₁ : H₁ ⊗ H₁ ⟶ H₁) (m₂ : H₂ ⊗ H₂ ⟶ H₂) :
    ((ρ₁ ⊗ₘ ρ₂) ⊗ₘ (ρ₁ ⊗ₘ ρ₂)) ≫ pairMidMul q (𝟙 (H₁ ⊗ H₂)) m₁ m₂ ≫ (ι₁ ⊗ₘ ι₂) =
      pairMidMul (((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₁) ≫ q ≫ (ι₁ ⊗ₘ (ι₁ ⊗ₘ ι₂))) (𝟙 (X₁ ⊗ X₂))
        ((ρ₁ ⊗ₘ ρ₁) ≫ m₁ ≫ ι₁) ((ρ₂ ⊗ₘ ρ₂) ≫ m₂ ≫ ι₂) := by
  have hX : (ι₁ ⊗ₘ (ι₁ ⊗ₘ ι₂)) ≫ (ρ₁ ⊗ₘ (ρ₁ ⊗ₘ ρ₂)) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, h₁, h₂,
      MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id]
  have e1 : ((ρ₁ ⊗ₘ ρ₂) ⊗ₘ (ρ₁ ⊗ₘ ρ₂)) ≫ (α_ (H₁ ⊗ H₂) H₁ H₂).inv =
      (α_ (X₁ ⊗ X₂) X₁ X₂).inv ≫ (((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₁) ⊗ₘ ρ₂) :=
    MonoidalCategory.associator_inv_naturality _ _ _
  have e2 : (((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₁) ⊗ₘ ρ₂) ≫ (q ▷ H₂) =
      ((((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₁) ≫ q ≫ (ι₁ ⊗ₘ (ι₁ ⊗ₘ ι₂))) ▷ X₂) ≫ ((ρ₁ ⊗ₘ (ρ₁ ⊗ₘ ρ₂)) ⊗ₘ ρ₂) := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, Category.assoc, Category.assoc, hX, Category.comp_id]
  have e3 : ((ρ₁ ⊗ₘ (ρ₁ ⊗ₘ ρ₂)) ⊗ₘ ρ₂) ≫ (α_ H₁ (H₁ ⊗ H₂) H₂).hom =
      (α_ X₁ (X₁ ⊗ X₂) X₂).hom ≫ (ρ₁ ⊗ₘ ((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₂)) :=
    MonoidalCategory.associator_naturality _ _ _
  have e4 : (ρ₁ ⊗ₘ ((ρ₁ ⊗ₘ ρ₂) ⊗ₘ ρ₂)) ≫ (H₁ ◁ (α_ H₁ H₂ H₂).hom) =
      (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫ (ρ₁ ⊗ₘ (ρ₁ ⊗ₘ (ρ₂ ⊗ₘ ρ₂))) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, MonoidalCategory.associator_naturality]
  have e5 : (ρ₁ ⊗ₘ (ρ₁ ⊗ₘ (ρ₂ ⊗ₘ ρ₂))) ≫ (α_ H₁ H₁ (H₂ ⊗ H₂)).inv =
      (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ ((ρ₁ ⊗ₘ ρ₁) ⊗ₘ (ρ₂ ⊗ₘ ρ₂)) :=
    MonoidalCategory.associator_inv_naturality _ _ _
  have e6 : ((ρ₁ ⊗ₘ ρ₁) ⊗ₘ (ρ₂ ⊗ₘ ρ₂)) ≫ (m₁ ⊗ₘ m₂) ≫ (ι₁ ⊗ₘ ι₂) =
      ((ρ₁ ⊗ₘ ρ₁) ≫ m₁ ≫ ι₁) ⊗ₘ ((ρ₂ ⊗ₘ ρ₂) ≫ m₂ ≫ ι₂) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
  rw [pairMidMul_id_def, pairMidMul_id_def]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3, reassoc_of% e4, reassoc_of% e5, e6]

/-- A tensor product of retractions is a retraction. -/
theorem tensorHom_retract {X X' Z Z' : C} {jX : X ⟶ X'} {ρX : X' ⟶ X} {jZ : Z ⟶ Z'} {ρZ : Z' ⟶ Z}
    (hX : jX ≫ ρX = 𝟙 X) (hZ : jZ ≫ ρZ = 𝟙 Z) : (jX ⊗ₘ jZ) ≫ (ρX ⊗ₘ ρZ) = 𝟙 (X ⊗ Z) := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, hX, hZ, MonoidalCategory.id_tensorHom_id]

/-- **The product is bilinear in the two products.** -/
theorem pairMidMul_smul [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {J X₁ X₂ : C}
    (q : J ⊗ X₁ ⟶ X₁ ⊗ J) (i : J ⟶ X₁ ⊗ X₂) (m₁ : X₁ ⊗ X₁ ⟶ X₁) (m₂ : X₂ ⊗ X₂ ⟶ X₂) (a b : ℂ) :
    pairMidMul q i (a • m₁) (b • m₂) = (a * b) • pairMidMul q i m₁ m₂ := by
  have e : (a • m₁) ⊗ₘ (b • m₂) = (a * b) • (m₁ ⊗ₘ m₂) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  unfold pairMidMul
  rw [e]
  simp only [Linear.comp_smul]

/-- **The product (2) conjugated by split isometries, after the ranges and with scaled products** (Lemma 15.17):
if `M = (R ⊗ R) ≫ pairMidMul q 𝟙 m m` on `H H`, then `(c c) •` its conjugate is `(R̂ ⊗ R̂)` followed by the product
(2) on `X X` of the conjugated passage and the conjugate `W` of `c • m`. -/
theorem pairMidMul_conj_smul [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {H X : C}
    (ι : H ⟶ X) (ρ : X ⟶ H) (h : ι ≫ ρ = 𝟙 H) (R : H ⊗ H ⟶ H ⊗ H) (q : (H ⊗ H) ⊗ H ⟶ H ⊗ (H ⊗ H))
    (m : H ⊗ H ⟶ H) (M : (H ⊗ H) ⊗ (H ⊗ H) ⟶ H ⊗ H) (hM : M = (R ⊗ₘ R) ≫ pairMidMul q (𝟙 (H ⊗ H)) m m)
    (c : ℂ) (W : X ⊗ X ⟶ X) (hW : W = (ρ ⊗ₘ ρ) ≫ (c • m) ≫ ι) :
    (c * c) • (((ρ ⊗ₘ ρ) ⊗ₘ (ρ ⊗ₘ ρ)) ≫ M ≫ (ι ⊗ₘ ι)) =
      (((ρ ⊗ₘ ρ) ≫ R ≫ (ι ⊗ₘ ι)) ⊗ₘ ((ρ ⊗ₘ ρ) ≫ R ≫ (ι ⊗ₘ ι))) ≫
        pairMidMul (((ρ ⊗ₘ ρ) ⊗ₘ ρ) ≫ q ≫ (ι ⊗ₘ (ι ⊗ₘ ι))) (𝟙 (X ⊗ X)) W W := by
  subst hM hW
  have h2 : (ι ⊗ₘ ι) ≫ (ρ ⊗ₘ ρ) = 𝟙 _ := tensorHom_retract h h
  have e3 : ((ρ ⊗ₘ ρ) ⊗ₘ (ρ ⊗ₘ ρ)) ≫ (R ⊗ₘ R) =
      (((ρ ⊗ₘ ρ) ≫ R ≫ (ι ⊗ₘ ι)) ⊗ₘ ((ρ ⊗ₘ ρ) ≫ R ≫ (ι ⊗ₘ ι))) ≫ ((ρ ⊗ₘ ρ) ⊗ₘ (ρ ⊗ₘ ρ)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, h2, Category.comp_id]
  have e1 := pairMidMul_conj ι ρ ι ρ h h q (c • m) (c • m)
  rw [pairMidMul_smul] at e1
  rw [← e1]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [reassoc_of% e3]

/-- A map through the image of a retraction is fixed by the range projection. -/
theorem comp_range_eq {A B X : C} {ι : B ⟶ X} {ρ : X ⟶ B} (h : ι ≫ ρ = 𝟙 B) {W : A ⟶ X} (M' : A ⟶ B)
    (hW : W = M' ≫ ι) : W ≫ (ρ ≫ ι) = W := by
  rw [hW, Category.assoc, ← Category.assoc ι, h, Category.id_comp]

section Dagger

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (d : SymPlGH.MonoidalDagger C)

/-- The adjoint of a fourfold tensor power, from the adjoint of the factor. -/
theorem adjoint_tensorQuad_of {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (hf : d.adjoint f = g) :
    d.adjoint ((f ⊗ₘ f) ⊗ₘ (f ⊗ₘ f)) = (g ⊗ₘ g) ⊗ₘ (g ⊗ₘ g) := by
  rw [ReadWords.adjoint_tensorHom', ReadWords.adjoint_tensorHom', hf]

/-- A map conjugated by an isometry `ι` and its adjoint, between two maps `R_s`, `R_t` of the targets: the adjoint of
`ι` moves into the adjoint of `ι ≫ R_s`. -/
theorem adjoint_conj_comp {A A' B B' T T' : C} {ι : A ⟶ A'} {ρ : A' ⟶ A} (hρ : d.adjoint ι = ρ) (m : A ⟶ B)
    (j : B ⟶ B') (Rs : A' ⟶ T) (Rt : B' ⟶ T') :
    d.adjoint Rs ≫ (ρ ≫ m ≫ j) ≫ Rt = d.adjoint (ι ≫ Rs) ≫ m ≫ (j ≫ Rt) := by
  rw [d.adjoint_comp, hρ]
  simp only [Category.assoc]

end Dagger

end Conj

/-- A double sum over points and coordinates cut to one point `t₀` on both indices. -/
theorem sum_pin_ite {Pt A : Type} [Fintype Pt] [DecidableEq Pt] [Fintype A] (t₀ : Pt)
    (G : Pt × A → Pt × A → ℂ) (H₁ H₂ : A → A → ℂ) :
    ∑ v : Pt × A, ∑ w : Pt × A, G w v * ((if v.1 = t₀ then 1 else 0) * (if w.1 = t₀ then 1 else 0) *
      H₁ w.2 v.2 * H₂ w.2 v.2) = ∑ w : A, ∑ v : A, G (t₀, w) (t₀, v) * (H₁ w v * H₂ w v) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun w _ => by simp [hs]) (by simp), Finset.sum_comm, Fintype.sum_prod_type,
    Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => by
      simp [hs]) (by simp)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_true, one_mul]

namespace PtRead

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- A map read at `t₀` against a map it absorbs: the reading at the point factors through the absorbed map. -/
theorem rd_pt_of_comp {X Z : C} {m : Z ⟶ X} {f : X ⟶ X} (hm : K.act m) (hf : K.act f) (hmf : m ≫ f = m)
    (t₀ : K.Pt) (c : K.ι X) (z : K.ι Z) :
    K.rd m (t₀, c) (t₀, z) = ∑ b, K.rd f (t₀, c) (t₀, b) * K.rd m (t₀, b) (t₀, z) := by
  conv_lhs => rw [← hmf, K.rd_comp hm hf]
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun b _ => by
    rw [K.rd_diag hf _ _ (Ne.symm hs), zero_mul]) (by simp)]

/-- **A map absorbing a map fixed by the cut of the return passage at `t₀` is fixed by it** (Lemma 15.17): if
`m ≫ f = m` and the cut of the passage of `t₀` through `X` returning to `t₀` fixes the reading of `f` at `t₀`, it
fixes the outputs of `m` at `t₀`. -/
theorem rd_fix_of_comp_fix {X Z : C} {m : Z ⟶ X} {f : X ⟶ X} (hm : K.act m) (hf : K.act f) (hmf : m ≫ f = m)
    (t₀ : K.Pt) (hfix : ∀ a b, ∑ c, K.passCut X t₀ t₀ a c * K.rd f (t₀, c) (t₀, b) = K.rd f (t₀, a) (t₀, b))
    (a : K.ι X) (z : K.ι Z) :
    ∑ c, K.passCut X t₀ t₀ a c * K.rd m (t₀, c) (t₀, z) = K.rd m (t₀, a) (t₀, z) := by
  have hr : ∀ c, K.rd m (t₀, c) (t₀, z) = ∑ b, K.rd f (t₀, c) (t₀, b) * K.rd m (t₀, b) (t₀, z) :=
    fun c => K.rd_pt_of_comp hm hf hmf t₀ c z
  rw [hr a, Finset.sum_congr rfl fun c _ => by rw [hr c]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hfix a b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The product of a pair read in itself is read. -/
theorem act_pairMidMul {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂)
    {q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)} {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂}
    (hq : K.act q) (hm₁ : K.act m₁) (hm₂ : K.act m₂) : K.act (pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂) := by
  have hJ := K.wire_tensor h₁ h₂
  rw [pairMidMul_id_eq]
  exact K.act_comp (K.act_assoc_inv hJ h₁ h₂) (K.act_comp (K.act_whiskerRight h₂ hq)
    (K.act_comp (K.act_whiskerRight h₂ (K.act_assoc_inv h₁ h₁ h₂))
      (K.act_comp (K.act_assoc_hom (K.wire_tensor h₁ h₁) h₂ h₂)
        (K.act_comp (K.act_whiskerRight (K.wire_tensor h₂ h₂) hm₁) (K.act_whiskerLeft h₁ hm₂)))))

/-- The points and coordinates of two pairs `X₁ X₂`, the rows read after the product. -/
abbrev pairRow (X₁ X₂ : C) : Type := K.Pt × K.ι ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))

/-- **The passage of the product at `t₀` followed by a matrix `N`**: `v` passes the first letter `w₁` of the
second element by `q` at `t₀`, giving `(w.1, v)`; `N` is read at the reassembled pair. -/
def pairMidPass {X₁ X₂ : C} (q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)) {γ : Type} [Fintype γ]
    (N : Matrix (K.Pt × K.ι ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))) γ ℂ) (t₀ : K.Pt) (w v : K.ι X₁ × K.ι X₂) (g : γ) : ℂ :=
  ∑ V, ∑ w₁, K.rd q (t₀, K.pt X₁ (X₁ ⊗ X₂) w.1 (K.pt X₁ X₂ v.1 v.2)) (t₀, K.pt (X₁ ⊗ X₂) X₁ V w₁) *
    N (t₀, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) V (K.pt X₁ X₂ w₁ w.2)) g

/-- **The product at `t₀` with the first output letter literal, followed by a matrix** (Lemma 15.17): the form
`Σ_(w, v) P(w, v) m₁(c | w₁, v₁) m₂(d | v₂, w₂)` with `P = pairMidPass q N t₀`. -/
theorem rd_pairMidMul_mul_pt_literal {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂)
    {q : (X₁ ⊗ X₂) ⊗ X₁ ⟶ X₁ ⊗ (X₁ ⊗ X₂)} {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂}
    (hq : K.act q) (hm₁ : K.act m₁) (hm₂ : K.act m₂) (t₀ : K.Pt)
    (hiso : ∀ c c', ∑ s, K.passCut X₁ s t₀ c c' = if c = c' then 1 else 0)
    (hfix : ∀ c z, ∑ c', K.passCut X₁ t₀ t₀ c c' * K.rd m₁ (t₀, c') (t₀, z) = K.rd m₁ (t₀, c) (t₀, z))
    {γ : Type} [Fintype γ] (N : Matrix (K.Pt × K.ι ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))) γ ℂ) (c : K.ι X₁) (d : K.ι X₂) (g : γ) :
    (K.rd (pairMidMul q (𝟙 (X₁ ⊗ X₂)) m₁ m₂) * N) (t₀, K.pt X₁ X₂ c d) g =
      ∑ w : K.ι X₁ × K.ι X₂, ∑ v : K.ι X₁ × K.ι X₂, K.pairMidPass q N t₀ w v g *
        (K.rd m₁ (t₀, c) (t₀, K.pt X₁ X₁ w.1 v.1) * K.rd m₂ (t₀, d) (t₀, K.pt X₂ X₂ v.2 w.2)) := by
  have hM := K.act_pairMidMul h₁ h₂ hq hm₁ hm₂
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun b _ => by
    rw [K.rd_diag hM _ _ (Ne.symm hs), zero_mul]) (by simp)]
  have hR : ∑ w : K.ι X₁ × K.ι X₂, ∑ v : K.ι X₁ × K.ι X₂, K.pairMidPass q N t₀ w v g *
        (K.rd m₁ (t₀, c) (t₀, K.pt X₁ X₁ w.1 v.1) * K.rd m₂ (t₀, d) (t₀, K.pt X₂ X₂ v.2 w.2)) =
      ∑ V, ∑ w₁, ∑ w : K.ι X₁ × K.ι X₂, ∑ v : K.ι X₁ × K.ι X₂,
        K.rd q (t₀, K.pt X₁ (X₁ ⊗ X₂) w.1 (K.pt X₁ X₂ v.1 v.2)) (t₀, K.pt (X₁ ⊗ X₂) X₁ V w₁) *
          N (t₀, K.pt (X₁ ⊗ X₂) (X₁ ⊗ X₂) V (K.pt X₁ X₂ w₁ w.2)) g *
        (K.rd m₁ (t₀, c) (t₀, K.pt X₁ X₁ w.1 v.1) * K.rd m₂ (t₀, d) (t₀, K.pt X₂ X₂ v.2 w.2)) := by
    simp only [pairMidPass, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
  rw [hR, K.sum_tens]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [K.sum_tens]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  rw [K.rd_pairMidMul_pt_literal h₁ h₂ hq hm₁ hm₂ t₀ hiso hfix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun v₂ _ => by ring

end PtRead

end SymPlGH.Evaluation.Odd.Chains
