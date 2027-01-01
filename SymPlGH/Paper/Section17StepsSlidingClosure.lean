module

public import SymPlGH.Paper.Section17StepsSlidingTensor

/-!
# Lemma 17.13: closures keep the two properties

A *string* of colour wires is a tensor product of codes of the family (`Closable`). The closure of the last wire
`L` of `𝒩 ⊗ Y ⊗ L`, `t ↦ ∑_y t_{(a, y), (b, y)}` (`pclT`), keeps the two properties when `L` is a code: the cup
of `L` is carried across by the passage of `𝒩` (Lemma 13.23, `cupPasses_lineCarrier`) and by the passage of the
colour wire (the blocks of the passage of a code through a code form a magic array). For a string the closure is
the closure of its wires one after the other, from the last one (`good_pcl`). The closure of a map of `𝒩 ⊗ Y` to
itself, `∑_y t_{yy}`, is the case `Y = 1 ⊗ Y` (`good_closure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

theorem sum4_rot {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_sum_ite {α β M : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (a : α) (b : β) (f : α → β → M) :
    ∑ x, ∑ y, (if x = a then (if y = b then f x y else 0) else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx; simp [hx]
  · simp

section Magic

variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] {pass : Matrix (X × C) (C × X) ℂ}

theorem magic_cup₁ (h : CheckerboardBlockProjections pass) (y' a' : C) (v u : X) :
    ∑ y, ∑ u₀, passageBlock pass y' y v u₀ * passageBlock pass a' y u₀ u =
      if y' = a' then (if v = u then 1 else 0) else 0 := by
  have e : ∀ y, ∑ u₀, passageBlock pass y' y v u₀ * passageBlock pass a' y u₀ u =
      (passageBlock pass y' y * passageBlock pass a' y) v u := fun y => by rw [Matrix.mul_apply]
  simp only [e, h.columnProduct]
  by_cases hy : y' = a'
  · subst hy
    simp only [ite_true]
    rw [← Matrix.sum_apply, h.rowSum, Matrix.one_apply]
  · simp [hy]

theorem magic_cup₂ (h : CheckerboardBlockProjections pass) (a y : C) (v u : X) :
    ∑ a', ∑ u₀, passageBlock pass a' a v u₀ * passageBlock pass a' y u₀ u =
      if a = y then (if v = u then 1 else 0) else 0 := by
  have e : ∀ a', ∑ u₀, passageBlock pass a' a v u₀ * passageBlock pass a' y u₀ u =
      (passageBlock pass a' a * passageBlock pass a' y) v u := fun a' => by rw [Matrix.mul_apply]
  simp only [e, h.rowProduct]
  by_cases hy : a = y
  · subst hy
    simp only [ite_true]
    rw [← Matrix.sum_apply, h.columnSum, Matrix.one_apply]
  · simp [hy]

end Magic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)

/-- The line wire of a code `t`. -/
abbrev Wire.line (t : σ) : Wire F := ⟨F.X t, F.lineCarrier t⟩

variable {F}

/-- **The closure of the last wire**: `t ↦ ∑_y t_{(a, y), (b, y)}`. -/
def pclT {A B L : Wire F} (t : (B.tensor L).Y → (A.tensor L).Y → H → ℂ) : B.Y → A.Y → H → ℂ :=
  fun a b => ∑ y, t (a, y) (b, y)

variable (F)

theorem pv_zero (A : Wire F) (a y : A.Y) : A.pv s n a y 0 = 0 := by
  funext t; simp [Wire.pv, passVec]

theorem prod_zero_l (z : H → ℂ) : prod F s n 0 z = 0 := by
  funext k; simp [prod]

theorem prod_zero_r (z : H → ℂ) : prod F s n z 0 = 0 := by
  funext k; simp [prod]

theorem wp_line (t c : σ) (x : F.X c) (y' y : F.X t) (z : F.X c) :
    (Wire.line F t).wp c x y' y z = passageBlock (F.cross t c) y' y x z := by
  simp only [Wire.wp, wirePass, Wire.line, CodeFamily.lineCarrier_pass, passageBlock]
  rw [F.opposite c t]

/-- **The closure of a wire `L` commutes with the right action** when the cup of `L` and its adjoint are carried
across by the passage of `𝒩` (Lemma 13.23). -/
theorem commutesRight_pclOf {A B L : Wire F}
    (hcup : ∀ w, InN F s n w → ∀ y₁ y₂ : L.Y,
      (∑ y, L.pv s n y₁ y (L.pv s n y₂ y w) = if y₁ = y₂ then w else 0) ∧
        ∑ y, L.pv s n y y₁ (L.pv s n y y₂ w) = if y₁ = y₂ then w else 0)
    {t : (B.tensor L).Y → (A.tensor L).Y → H → ℂ}
    (hR : CommutesRight F s n (A.tensor L) (B.tensor L) t) :
    CommutesRight F s n A B (pclT s n t) := by
  intro w hw a b
  have cup := fun (y₁ y₂ : L.Y) => hcup w hw y₁ y₂
  have pvN : ∀ (C : Wire F) (x y : C.Y) (z : H → ℂ), InN F s n (C.pv s n x y z) :=
    fun C x y z => passVec_inN F s n C.P x y z
  have key : ∀ y'' y, ∑ c, ∑ y', prod F s n (A.pv s n c b (L.pv s n y' y
        (L.pv s n y'' y w))) (t (a, y'') (c, y')) =
      ∑ c, ∑ y', prod F s n (t (c, y') (b, y)) (B.pv s n a c (L.pv s n y'' y'
        (L.pv s n y'' y w))) := by
    intro y'' y
    have e := hR (L.pv s n y'' y w) (pvN _ _ _ w) (a, y'') (b, y)
    simp only [Fintype.sum_prod_type, pv_tensor F s n _ _ _ _ _ _ (pvN _ _ _ _)] at e
    exact e
  calc ∑ c, prod F s n (A.pv s n c b w) (pclT s n t a c)
      = ∑ y'', ∑ c, ∑ y', prod F s n (A.pv s n c b (∑ y, L.pv s n y' y
          (L.pv s n y'' y w))) (t (a, y'') (c, y')) := by
        simp only [Wire.pv] at cup ⊢
        simp only [(cup _ _).1, pclT, prod_sum_r]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single y'']
        · simp
        · intro y' _ hy'
          simp only [hy', if_false]
          rw [show passVec F s n (A.P.pass s) c b 0 = 0 from pv_zero F s n A c b, prod_zero_l]
        · simp
    _ = ∑ y'', ∑ y, ∑ c, ∑ y', prod F s n (A.pv s n c b (L.pv s n y' y
          (L.pv s n y'' y w))) (t (a, y'') (c, y')) := by
        refine Finset.sum_congr rfl fun y'' _ => ?_
        simp only [pv_sum, prod_sum_l]
        rw [sum3_rev]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y'', ∑ y, ∑ c, ∑ y', prod F s n (t (c, y') (b, y)) (B.pv s n a c (L.pv s n y'' y'
          (L.pv s n y'' y w))) := by simp only [key]
    _ = ∑ y, ∑ c, ∑ y', prod F s n (t (c, y') (b, y)) (B.pv s n a c (∑ y'', L.pv s n y'' y'
          (L.pv s n y'' y w))) := by
        simp only [pv_sum, prod_sum_r]
        rw [sum4_rot]
    _ = _ := by
        simp only [Wire.pv] at cup ⊢
        simp only [(cup _ _).2, pclT, prod_sum_l]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          simp only [hy', if_false]
          rw [show passVec F s n (B.P.pass s) a c 0 = 0 from pv_zero F s n B a c, prod_zero_r]
        · simp

/-- **The closure of a code commutes with the right action**: the cup of the code is carried across by the
passage of `𝒩` (Lemma 13.23). -/
theorem commutesRight_pcl {A B : Wire F} (t₀ : σ)
    {t : (B.tensor (Wire.line F t₀)).Y → (A.tensor (Wire.line F t₀)).Y → H → ℂ}
    (hR : CommutesRight F s n (A.tensor (Wire.line F t₀)) (B.tensor (Wire.line F t₀)) t) :
    CommutesRight F s n A B (pclT s n t) :=
  commutesRight_pclOf F s n (fun w hw y₁ y₂ => cup_vec F s n (F.lineCarrier t₀) (cupPasses_lineCarrier F s n t₀) hw y₁ y₂) hR


/-- **The closure of a wire `L` slides through `K`** when the cup of `L` and its adjoint are carried across by the
passage of `K` through `L`. -/
theorem slidesK_pcl {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) {A B L : Wire F}
    {SA : Matrix (A.Y × YK) (YK × A.Y) ℂ} {SB : Matrix (B.Y × YK) (YK × B.Y) ℂ} {SL : Matrix (L.Y × YK) (YK × L.Y) ℂ}
    (cup₁ : ∀ (y' a' : L.Y) (v u : YK),
      ∑ y, ∑ u₀, passK SL v y' y u₀ * passK SL u₀ a' y u = if y' = a' then (if v = u then 1 else 0) else 0)
    (cup₂ : ∀ (a y : L.Y) (v u : YK),
      ∑ a', ∑ u₀, passK SL v a' a u₀ * passK SL u₀ a' y u = if a = y then (if v = u then 1 else 0) else 0)
    {t : (B.tensor L).Y → (A.tensor L).Y → H → ℂ}
    (hS : SlidesK F s n K (successiveCarrierPassage SA SL) (successiveCarrierPassage SB SL) t) :
    SlidesK F s n K SA SB (pclT s n t) := by
  unfold SlidesK at hS ⊢
  intro u'' a₀' y₀ u
  have hS₁ : ∀ (a' y : L.Y) (u₀ : YK),
      ∑ y₀', ∑ y', (∑ v, passK SA u'' y₀' y₀ v * passK SL v y' y u₀) • t (a₀', a') (y₀', y') =
        ∑ a₀, ∑ a, ∑ u', (∑ v, passK SB u' a₀' a₀ v * passK SL v a' a u₀) • colPassK F s n K u'' u' (t (a₀, a) (y₀, y)) := by
    intro a' y u₀
    have e := hS u'' (a₀', a') (y₀, y) u₀
    simp only [Fintype.sum_prod_type, passK_tensor] at e
    exact e
  have HH : ∑ a', ∑ y, ∑ u₀, passK SL u₀ a' y u •
        (∑ y₀', ∑ y', (∑ v, passK SA u'' y₀' y₀ v * passK SL v y' y u₀) • t (a₀', a') (y₀', y')) =
      ∑ a', ∑ y, ∑ u₀, passK SL u₀ a' y u •
        (∑ a₀, ∑ a, ∑ u', (∑ v, passK SB u' a₀' a₀ v * passK SL v a' a u₀) • colPassK F s n K u'' u' (t (a₀, a) (y₀, y))) := by
    simp only [hS₁]
  simp only [Finset.smul_sum, Finset.sum_smul, smul_smul] at HH
  simp only [pclT, Finset.smul_sum, colPassK_sum_univ]
  calc ∑ y₀', ∑ a', passK SA u'' y₀' y₀ u • t (a₀', a') (y₀', a')
      = ∑ y₀', ∑ a', ∑ y', ∑ v, (passK SA u'' y₀' y₀ v * ∑ y, ∑ u₀, passK SL v y' y u₀ *
          passK SL u₀ a' y u) • t (a₀', a') (y₀', y') := by
        simp only [cup₁, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_sum_ite]
    _ = ∑ a', ∑ y, ∑ u₀, ∑ y₀', ∑ y', ∑ v, (passK SL u₀ a' y u *
          (passK SA u'' y₀' y₀ v * passK SL v y' y u₀)) • t (a₀', a') (y₀', y') := by
        simp only [Finset.mul_sum, Finset.sum_smul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          ⟨fun p => (p.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.2.1, p.2.2.2.1),
            fun r => (r.2.2.2.1, r.1, r.2.2.2.2.1, r.2.2.2.2.2, r.2.1, r.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; congr 1; try ring)
    _ = ∑ a', ∑ y, ∑ u₀, ∑ a₀, ∑ a, ∑ u', ∑ v, (passK SL u₀ a' y u *
          (passK SB u' a₀' a₀ v * passK SL v a' a u₀)) •
            colPassK F s n K u'' u' (t (a₀, a) (y₀, y)) := HH
    _ = ∑ a₀, ∑ u', ∑ y, ∑ a, ∑ v, (passK SB u' a₀' a₀ v * ∑ a', ∑ u₀, passK SL v a' a u₀ *
          passK SL u₀ a' y u) • colPassK F s n K u'' u' (t (a₀, a) (y₀, y)) := by
        simp only [Finset.mul_sum, Finset.sum_smul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          ⟨fun p => (p.2.2.2.1, p.2.2.2.2.2.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2, p.1, p.2.2.1),
            fun r => (r.2.2.2.2.2.1, r.2.2.1, r.2.2.2.2.2.2, r.1, r.2.2.2.1, r.2.1, r.2.2.2.2.1),
            fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; congr 1; try ring)
    _ = _ := by
        simp only [cup₂, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        · intro b _ hb; simp [hb]
        · simp

/-- **The closure of a code slides through the colour wire**: the cup of the code is carried across by the
passage of the colour wire, whose blocks form a magic array. -/
theorem slides_pcl {A B : Wire F} (t₀ c : σ)
    {t : (B.tensor (Wire.line F t₀)).Y → (A.tensor (Wire.line F t₀)).Y → H → ℂ}
    (hS : Slides F s n (A.tensor (Wire.line F t₀)) (B.tensor (Wire.line F t₀)) t c) :
    Slides F s n A B (pclT s n t) c := by
  have magic := F.magic t₀ c
  have wl : ∀ (x : F.X c) (y' y : F.X t₀) (z : F.X c),
      passK ((Wire.line F t₀).P.pass c) x y' y z = passageBlock (F.cross t₀ c) y' y x z :=
    fun x y' y z => wp_line F t₀ c x y' y z
  refine slidesK_pcl F s n (F.lineCarrier c) (fun y' a' v u => ?_) (fun a y v u => ?_) hS
  · simp only [wl]; exact magic_cup₁ magic y' a' v u
  · simp only [wl]; exact magic_cup₂ magic a y v u


/-- **The closure of a code keeps the two properties.** -/
theorem good_pcl_line {A B : Wire F} (t₀ : σ)
    {t : (B.tensor (Wire.line F t₀)).Y → (A.tensor (Wire.line F t₀)).Y → H → ℂ}
    (h : Good F s n (A.tensor (Wire.line F t₀)) (B.tensor (Wire.line F t₀)) t) :
    Good F s n A B (pclT s n t) :=
  ⟨fun a b => inN_sum F s n _ fun _ => h.1 _ _, commutesRight_pcl F s n t₀ h.2.1,
    fun c => slides_pcl F s n t₀ c (h.2.2 c)⟩

/-! ### Strings of codes -/

/-- **A string of colour wires**: a code, or the tensor product of two strings. -/
inductive Closable : Wire F → Prop
  | line (t : σ) : Closable (Wire.line F t)
  | tensor {L₁ L₂ : Wire F} : Closable L₁ → Closable L₂ → Closable (L₁.tensor L₂)

variable {F}

/-- Reassociation of the elements: `𝒩 ⊗ Y ⊗ (L₁ ⊗ L₂)` as `𝒩 ⊗ (Y ⊗ L₁) ⊗ L₂`. -/
def assocT {A B L₁ L₂ : Wire F} (t : (B.tensor (L₁.tensor L₂)).Y → (A.tensor (L₁.tensor L₂)).Y → H → ℂ) :
    ((B.tensor L₁).tensor L₂).Y → ((A.tensor L₁).tensor L₂).Y → H → ℂ :=
  fun p q => t (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2))

variable (F)

theorem pv_assoc (A L₁ L₂ : Wire F) (a₀ y₀ : A.Y) (a₁ y₁ : L₁.Y) (a₂ y₂ : L₂.Y) {w : H → ℂ}
    (hw : InN F s n w) :
    ((A.tensor L₁).tensor L₂).pv s n ((a₀, a₁), a₂) ((y₀, y₁), y₂) w =
      (A.tensor (L₁.tensor L₂)).pv s n (a₀, (a₁, a₂)) (y₀, (y₁, y₂)) w := by
  rw [pv_tensor F s n _ _ _ _ _ _ hw, pv_tensor F s n _ _ _ _ _ _ (passVec_inN F s n _ _ _ _),
    pv_tensor F s n _ _ _ _ _ _ hw, pv_tensor F s n _ _ _ _ _ _ hw]

theorem wp_assoc (A L₁ L₂ : Wire F) (c : σ) (u' : F.X c) (a₀ y₀ : A.Y) (a₁ y₁ : L₁.Y) (a₂ y₂ : L₂.Y)
    (u : F.X c) :
    ((A.tensor L₁).tensor L₂).wp c u' ((a₀, a₁), a₂) ((y₀, y₁), y₂) u =
      (A.tensor (L₁.tensor L₂)).wp c u' (a₀, (a₁, a₂)) (y₀, (y₁, y₂)) u := by
  rw [wp_tensor F (A.tensor L₁) L₂, wp_tensor F A (L₁.tensor L₂)]
  simp only [wp_tensor F A L₁, wp_tensor F L₁ L₂, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem passK_assoc {YK : Type} [Fintype YK] [DecidableEq YK] {A L₁ L₂ : Type} [Fintype A] [Fintype L₁] [Fintype L₂]
    (SA : Matrix (A × YK) (YK × A) ℂ) (S₁ : Matrix (L₁ × YK) (YK × L₁) ℂ) (S₂ : Matrix (L₂ × YK) (YK × L₂) ℂ)
    (u' : YK) (a₀ y₀ : A) (a₁ y₁ : L₁) (a₂ y₂ : L₂) (u : YK) :
    passK (successiveCarrierPassage (successiveCarrierPassage SA S₁) S₂) u' ((a₀, a₁), a₂) ((y₀, y₁), y₂) u =
      passK (successiveCarrierPassage SA (successiveCarrierPassage S₁ S₂)) u' (a₀, (a₁, a₂)) (y₀, (y₁, y₂)) u := by
  rw [passK_tensor, passK_tensor]
  simp only [passK_tensor, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Reassociation slides through `K`.** -/
theorem slidesK_assoc {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) {A B L₁ L₂ : Wire F}
    {SA : Matrix (A.Y × YK) (YK × A.Y) ℂ} {SB : Matrix (B.Y × YK) (YK × B.Y) ℂ}
    {S₁ : Matrix (L₁.Y × YK) (YK × L₁.Y) ℂ} {S₂ : Matrix (L₂.Y × YK) (YK × L₂.Y) ℂ}
    {t : (B.tensor (L₁.tensor L₂)).Y → (A.tensor (L₁.tensor L₂)).Y → H → ℂ}
    (hS : SlidesK F s n K (successiveCarrierPassage SA (successiveCarrierPassage S₁ S₂))
      (successiveCarrierPassage SB (successiveCarrierPassage S₁ S₂)) t) :
    SlidesK F s n K (successiveCarrierPassage (successiveCarrierPassage SA S₁) S₂)
      (successiveCarrierPassage (successiveCarrierPassage SB S₁) S₂) (assocT s n t) := by
  intro u'' a' y u
  obtain ⟨⟨a₀, a₁⟩, a₂⟩ := a'
  obtain ⟨⟨y₀, y₁⟩, y₂⟩ := y
  have e := hS u'' (a₀, (a₁, a₂)) (y₀, (y₁, y₂)) u
  simp only [Fintype.sum_prod_type] at e ⊢
  simp only [assocT, passK_assoc]
  exact e

theorem good_assoc {A B L₁ L₂ : Wire F}
    {t : (B.tensor (L₁.tensor L₂)).Y → (A.tensor (L₁.tensor L₂)).Y → H → ℂ}
    (h : Good F s n (A.tensor (L₁.tensor L₂)) (B.tensor (L₁.tensor L₂)) t) :
    Good F s n ((A.tensor L₁).tensor L₂) ((B.tensor L₁).tensor L₂) (assocT s n t) := by
  obtain ⟨hN, hR, hS⟩ := h
  refine ⟨fun _ _ => hN _ _, fun w hw a b => ?_, fun c => slidesK_assoc F s n (F.lineCarrier c) (hS c)⟩
  · obtain ⟨⟨a₀, a₁⟩, a₂⟩ := a
    obtain ⟨⟨b₀, b₁⟩, b₂⟩ := b
    have e := hR w hw (a₀, (a₁, a₂)) (b₀, (b₁, b₂))
    simp only [Fintype.sum_prod_type] at e ⊢
    simp only [assocT, pv_assoc F s n _ _ _ _ _ _ _ _ _ hw]
    exact e

theorem pclT_assoc {A B L₁ L₂ : Wire F}
    (t : (B.tensor (L₁.tensor L₂)).Y → (A.tensor (L₁.tensor L₂)).Y → H → ℂ) :
    pclT (L := L₁) s n (pclT (L := L₂) s n (assocT s n t)) = pclT s n t := by
  funext a b
  simp only [pclT, assocT, Fintype.sum_prod_type, Finset.sum_apply]

/-- **The closure of the last string keeps the two properties.** -/
theorem good_pcl {L : Wire F} (hL : Closable F L) :
    ∀ {A B : Wire F} {t : (B.tensor L).Y → (A.tensor L).Y → H → ℂ},
      Good F s n (A.tensor L) (B.tensor L) t → Good F s n A B (pclT s n t) := by
  induction hL with
  | line t₀ => exact fun h => good_pcl_line F s n t₀ h
  | tensor _ _ ih₁ ih₂ =>
    intro A B t h
    rw [← pclT_assoc]
    exact ih₁ (ih₂ (good_assoc F s n h))

variable {F}

/-- The elements of a map of `𝒩 ⊗ Y` as a map of `𝒩 ⊗ (1 ⊗ Y)`. -/
def unitLT {L : Wire F} (t : L.Y → L.Y → H → ℂ) : ((Wire.unit F).tensor L).Y → ((Wire.unit F).tensor L).Y → H → ℂ :=
  fun p q => t p.2 q.2

variable (F)

/-- **Adjoining the unit wire on the left slides through `K`.** -/
theorem slidesK_unitL {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) {L : Wire F}
    {SL : Matrix (L.Y × YK) (YK × L.Y) ℂ} {t : L.Y → L.Y → H → ℂ} (hS : SlidesK F s n K SL SL t) :
    SlidesK F s n K (A := (Wire.unit F).tensor L) (B := (Wire.unit F).tensor L)
      (successiveCarrierPassage (unitPassK YK) SL) (successiveCarrierPassage (unitPassK YK) SL) (unitLT s n t) := by
  intro u'' a' y u
  obtain ⟨a₀, a₁⟩ := a'
  obtain ⟨y₀, y₁⟩ := y
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, unitLT,
    passK_tensor, passK_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hS u'' a₁ y₁ u

theorem good_unitL {L : Wire F} {t : L.Y → L.Y → H → ℂ} (h : Good F s n L L t) :
    Good F s n ((Wire.unit F).tensor L) ((Wire.unit F).tensor L) (unitLT s n t) := by
  obtain ⟨hN, hR, hS⟩ := h
  refine ⟨fun _ _ => hN _ _, fun w hw a b => ?_, fun c => slidesK_unitL F s n (F.lineCarrier c) (hS c)⟩
  · obtain ⟨a₀, a₁⟩ := a
    obtain ⟨b₀, b₁⟩ := b
    simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, unitLT,
      pv_tensor F s n _ _ _ _ _ _ hw, pv_unit F s n (passVec_inN F s n _ _ _ _)]
    exact hR w hw a₁ b₁

variable {F}

/-- The elements of the closure of a map of `𝒩 ⊗ Y` to itself: `∑_y t_{yy}`. -/
def closureT {L : Wire F} (t : L.Y → L.Y → H → ℂ) : (Wire.unit F).Y → (Wire.unit F).Y → H → ℂ :=
  fun _ _ => ∑ y, t y y

variable (F)

/-- **The closure of a string keeps the two properties.** -/
theorem good_closure {L : Wire F} (hL : Closable F L) {t : L.Y → L.Y → H → ℂ} (h : Good F s n L L t) :
    Good F s n (Wire.unit F) (Wire.unit F) (closureT s n t) := by
  have e : closureT s n t = pclT (L := L) s n (unitLT s n t) := by
    funext a b; simp [closureT, pclT, unitLT]
  rw [e]
  exact good_pcl F s n hL (good_unitL F s n h)

end SymPlGH.Paper.Section17Steps
