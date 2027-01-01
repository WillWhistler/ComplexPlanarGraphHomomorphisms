module

public import SymPlGH.Evaluation.Frames.CodeFamily
public import SymPlGH.Evaluation.Frames.CableBraid

/-!
# The full frame of a code family (Lemma 13.19)

See Lemma 13.19: the full frame `A` takes `n_s` slots of each sort. It multiplies slotwise,
using the symmetries to interleave the factors; the frame passes a carrier as in Lemma 13.19.

The slots are listed by `sort : Fin N → σ`; a tuple has a physical label at every slot
(`CodeFamily.Tup`). The product of two tuples moves the second factor past the first by the
crossings of the codes and multiplies slot by slot with the COPY products. Recursively in the
first slot: the tail of the first factor passes the head of the second factor by the cabled
crossing `headCross` of the tail codes through the head code, and

  `frameMul (z; x, y) = [x₀ = z₀] ∑_a headCross(a, tail x)[z₀, y₀] · frameMul' (tail z; a, tail y)`.

* `frameMul_cable`: the cabled passage of the frame through a carrier whose passages are magic
  and satisfy the half-braids with the crossings is natural for the frame product (Lemma 13.19,
  product law, in blocks).
* `CarrierCopy`: naturality of a passage for the COPY product of its carrier; it holds for every
  crossing (`CodeFamily.carrierCopy_cross`, from the magic array of the opposite crossing) and
  passes to cables (`carrierCopy_cableBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix

/-- Reordering a double sum of products of two sums. -/
theorem sum_sum_mul_sum {A B W V : Type} [Fintype A] [Fintype B] [Fintype W] [Fintype V]
    (f : A → W → ℂ) (g : B → W → ℂ) (h : A → V → ℂ) (k : B → V → ℂ) :
    ∑ a, ∑ b, (∑ w, f a w * g b w) * (∑ v, h a v * k b v) =
      ∑ w, ∑ v, (∑ a, f a w * h a v) * (∑ b, g b w * k b v) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  have inner : ∀ a, (∑ b, ∑ v, ∑ w, f a w * g b w * (h a v * k b v)) =
      ∑ w, ∑ v, ∑ b, f a w * h a v * (g b w * k b v) := by
    intro a
    calc (∑ b, ∑ v, ∑ w, f a w * g b w * (h a v * k b v))
        = ∑ v, ∑ b, ∑ w, f a w * g b w * (h a v * k b v) := Finset.sum_comm
      _ = ∑ v, ∑ w, ∑ b, f a w * g b w * (h a v * k b v) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ w, ∑ v, ∑ b, f a w * g b w * (h a v * k b v) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun b _ => by ring
  simp only [inner]
  calc (∑ a, ∑ w, ∑ v, ∑ b, f a w * h a v * (g b w * k b v))
      = ∑ w, ∑ a, ∑ v, ∑ b, f a w * h a v * (g b w * k b v) := Finset.sum_comm
    _ = ∑ w, ∑ v, ∑ a, ∑ b, f a w * h a v * (g b w * k b v) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w, ∑ v, ∑ b, ∑ a, f a w * h a v * (g b w * k b v) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm

/-- A rearrangement of sums used in `frameMul_cable`. -/
theorem frame_rearrange_left {E₁ E₂ E₃ : Type} [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (c : E₁ → ℂ) (m : E₂ → E₃ → ℂ) {Z : Type} [Fintype Z] (P : Matrix Z Z ℂ) (B : E₂ → E₁ → Matrix Z Z ℂ)
    (D : E₃ → Matrix Z Z ℂ) :
    ∑ e₁, c e₁ • (P * ∑ e₂, ∑ e₃, m e₂ e₃ • (B e₂ e₁ * D e₃)) =
      ∑ e₂, ∑ e₃, m e₂ e₃ • ((∑ e₁, c e₁ • (P * B e₂ e₁)) * D e₃) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, Matrix.sum_mul, Matrix.smul_mul,
    smul_smul]
  calc (∑ e₁, ∑ e₂, ∑ e₃, (c e₁ * m e₂ e₃) • (P * (B e₂ e₁ * D e₃)))
      = ∑ e₂, ∑ e₁, ∑ e₃, (c e₁ * m e₂ e₃) • (P * (B e₂ e₁ * D e₃)) := Finset.sum_comm
    _ = ∑ e₂, ∑ e₃, ∑ e₁, (c e₁ * m e₂ e₃) • (P * (B e₂ e₁ * D e₃)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by rw [mul_comm, Matrix.mul_assoc]

/-- A rearrangement of sums used in `frameMul_cable`. -/
theorem frame_rearrange_right {E X₂ Y₀ Y₂ : Type} [Fintype E] [Fintype X₂] [Fintype Y₀] [Fintype Y₂]
    (cab : E → X₂ → Y₀ → ℂ) (m : E → Y₂ → ℂ) {Z : Type} [Fintype Z] (P : Matrix Z Z ℂ) (Bx : X₂ → Matrix Z Z ℂ)
    (Py : Y₀ → Matrix Z Z ℂ) (By : Y₂ → Matrix Z Z ℂ) :
    ∑ x, ∑ y₀, ∑ y, (∑ e, cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)) =
      ∑ e, ∑ y, m e y • ((P * ∑ x, ∑ y₀, cab e x y₀ • (Bx x * Py y₀)) * By y) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, Matrix.sum_mul, Matrix.smul_mul,
    smul_smul, Finset.sum_smul]
  calc (∑ x, ∑ y₀, ∑ y, ∑ e, (cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)))
      = ∑ x, ∑ y₀, ∑ e, ∑ y, (cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ e, ∑ y₀, ∑ y, (cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ x, ∑ y₀, ∑ y, (cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)) :=
        Finset.sum_comm
    _ = ∑ e, ∑ x, ∑ y, ∑ y₀, (cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ y, ∑ x, ∑ y₀, (cab e x y₀ * m e y) • (P * Bx x * (Py y₀ * By y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [mul_comm]; simp only [Matrix.mul_assoc]

/-- A rearrangement of sums used in `frameMul_cable`. -/
theorem frame_rearrange_first {C E : Type} [Fintype C] [Fintype E] {Z : Type} [Fintype Z]
    (c : E → ℂ) (m : C → E → ℂ) (P : Matrix Z Z ℂ) (B : C → Matrix Z Z ℂ) :
    ∑ c', (∑ e, c e * m c' e) • (P * B c') = ∑ e, c e • (P * ∑ c', m c' e • B c') := by
  simp only [Finset.sum_smul, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- Moving the outer summation of four innermost. -/
theorem sum_rotate_four {A B C D M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid M] (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- Moving the outer summation of three innermost. -/
theorem sum_rotate_three {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (f : A → B → C → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Factoring a triple sum of products. -/
theorem sum_sum_sum_mul {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → ℂ)
    (g : A → C → ℂ) : ∑ b, ∑ c, ∑ a, f a b * g a c = ∑ a, (∑ b, f a b) * ∑ c, g a c := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (sum_rotate_three (M := ℂ) (fun a c b => f a b * g a c)).symm
/-- A rearrangement of sums used in `frame_special`. -/
theorem special_rearrange {X Y₀ Y A : Type} [Fintype X] [Fintype Y₀] [Fintype Y] [Fintype A]
    (c : A → X → Y₀ → ℂ) (m m₂ : A → Y → ℂ) :
    ∑ x, ∑ y₀, ∑ y, (∑ a, c a x y₀ * m a y) * star (∑ b, c b x y₀ * m₂ b y) =
      ∑ a, ∑ b, (∑ x, ∑ y₀, c a x y₀ * star (c b x y₀)) * (∑ y, m a y * star (m₂ b y)) := by
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  calc (∑ x, ∑ y₀, ∑ y, ∑ b, ∑ a, c a x y₀ * m a y * (star (c b x y₀) * star (m₂ b y)))
      = ∑ x, ∑ y₀, ∑ y, ∑ a, ∑ b, c a x y₀ * m a y * (star (c b x y₀) * star (m₂ b y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ y₀, ∑ a, ∑ b, ∑ y, c a x y₀ * m a y * (star (c b x y₀) * star (m₂ b y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_rotate_three _
    _ = ∑ x, ∑ a, ∑ b, ∑ y, ∑ y₀, c a x y₀ * m a y * (star (c b x y₀) * star (m₂ b y)) :=
        Finset.sum_congr rfl fun _ _ => sum_rotate_four _
    _ = ∑ a, ∑ b, ∑ y, ∑ x, ∑ y₀, c a x y₀ * m a y * (star (c b x y₀) * star (m₂ b y)) :=
        sum_rotate_four (fun x a b y => ∑ y₀, c a x y₀ * m a y * (star (c b x y₀) * star (m₂ b y)))
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring


/-! ## Naturality of a passage for the COPY product of its carrier -/

section CarrierCopy

variable {Y C : Type} [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]

/-- The passage `P` of a code through a COPY carrier `Y` is natural for the product of the
carrier: in blocks, `∑_e P(e,x)[z,y] P(e',e)[z,t] = [t = y] P(e',x)[z,y]`. -/
def CarrierCopy (P : Matrix (Y × C) (C × Y) ℂ) : Prop :=
  ∀ (e' x : C) (z y t : Y), ∑ e, passageBlock P e x z y * passageBlock P e' e z t =
    if t = y then passageBlock P e' x z y else 0

/-- Cabled passages of carrier-natural passages are carrier-natural. -/
theorem carrierCopy_cableBlocks : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ), (∀ i, CarrierCopy (P i)) →
    ∀ (e' x : ∀ i, D i) (z y t : Y), ∑ e, cableBlocks P e x z y * cableBlocks P e' e z t =
      if t = y then cableBlocks P e' x z y else 0
  | 0, D, _, _, P, _, e', x, z, y, t => by
    have one : ∀ a c : ∀ i : Fin 0, D i, cableBlocks P a c = 1 := fun a c => by simp [cableBlocks]
    have uniq : ∀ a : ∀ i : Fin 0, D i, a = x := fun a => funext fun i => i.elim0
    have card : Fintype.card (∀ i : Fin 0, D i) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨x, uniq⟩
    simp only [one, Matrix.one_apply, Finset.sum_const, Finset.card_univ, card, one_smul]
    by_cases hzy : z = y <;> by_cases hzt : z = t <;> by_cases hty : t = y <;>
      simp_all
  | k + 1, D, _, _, P, h, e', x, z, y, t => by
    have ih := carrierCopy_cableBlocks (fun i => P i.succ) (fun i => h i.succ)
    let E := Fin.consEquiv D
    have step : ∀ (w v : Y), ∑ e₀ : D 0, passageBlock (P 0) e₀ (x 0) z w *
        passageBlock (P 0) (e' 0) e₀ z v =
        if v = w then passageBlock (P 0) (e' 0) (x 0) z w else 0 := fun w v => h 0 _ _ z w v
    rw [← E.sum_comp, Fintype.sum_prod_type]
    simp only [E, Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.mul_apply]
    rw [sum_sum_mul_sum]
    simp only [step, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ih]
    by_cases hty : t = y
    · simp only [hty, ite_true]
    · simp only [hty, ite_false, mul_zero, Finset.sum_const_zero]

end CarrierCopy

/-! ## Row sums, unit flips and unitarity of cables -/

section CableLaws

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The blocks of a cable of magic arrays sum to the identity along each row. -/
theorem cableBlocks_rowSum : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i a, ∑ c, passageBlock (P i) a c = 1) → ∀ a, ∑ c, cableBlocks P a c = 1
  | 0, D, _, _, P, _, a => by
    simp [cableBlocks]
  | k + 1, D, _, _, P, h, a => by
    have ih := cableBlocks_rowSum (fun i => P i.succ) (fun i => h i.succ) (fun i : Fin k => a i.succ)
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [← Matrix.mul_sum, ih, Matrix.mul_one, h 0 (a 0)]

/-- The blocks of a cable of passages with unit flips fix or kill the constant vector. -/
theorem cableBlocks_unitFlip : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i a b, passageBlock (P i) a b *ᵥ (fun _ : Y => (1 : ℂ)) =
      if a = b then (fun _ : Y => (1 : ℂ)) else 0) →
    ∀ a c, cableBlocks P a c *ᵥ (fun _ : Y => (1 : ℂ)) = if a = c then (fun _ : Y => (1 : ℂ)) else 0
  | 0, D, _, _, P, _, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | k + 1, D, _, _, P, h, a, c => by
    have ih := cableBlocks_unitFlip (fun i => P i.succ) (fun i => h i.succ)
      (fun i : Fin k => a i.succ) (fun i : Fin k => c i.succ)
    rw [cableBlocks_succ, ← Matrix.mulVec_mulVec, ih]
    have split : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ
    · simp only [ht, ite_true, h 0]
      by_cases h0 : a 0 = c 0
      · simp [h0, split, ht]
      · simp [h0, split]
    · simp [ht, split]

/-- **Unitarity of a cable of magic arrays**, in blocks:
`∑_c B(a, c) B(b, c)ᴴ = [a = b]`. -/
theorem cableBlocks_unitary : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)] (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ),
    (∀ i, CheckerboardBlockProjections (P i)) →
    ∀ a b, ∑ c, cableBlocks P a c * (cableBlocks P b c)ᴴ = if a = b then 1 else 0
  | 0, D, _, _, P, _, a, b => by
    have uniq : ∀ c : ∀ i : Fin 0, D i, c = a := fun c => funext fun i => i.elim0
    simp [cableBlocks, uniq b]
  | k + 1, D, _, _, P, h, a, b => by
    have ih := cableBlocks_unitary (fun i => P i.succ) (fun i => h i.succ)
      (fun i : Fin k => a i.succ) (fun i : Fin k => b i.succ)
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.conjTranspose_mul, (h 0).hermitian _ _ |>.eq]
    have inner : ∀ c₀ : D 0, ∑ c' : (∀ i : Fin k, D i.succ),
        passageBlock (P 0) (a 0) c₀ * cableBlocks (fun i => P i.succ) (fun i : Fin k => a i.succ) c' *
          ((cableBlocks (fun i => P i.succ) (fun i : Fin k => b i.succ) c')ᴴ * passageBlock (P 0) (b 0) c₀) =
        passageBlock (P 0) (a 0) c₀ *
          ((if (fun i : Fin k => a i.succ) = (fun i : Fin k => b i.succ) then 1 else 0) *
            passageBlock (P 0) (b 0) c₀) := by
      intro c₀
      rw [← ih, Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Matrix.mul_assoc]
    simp only [inner]
    have split : a = b ↔ a 0 = b 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => b i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => b i.succ
    · simp only [ht, ite_true, Matrix.one_mul]
      simp only [(h 0).columnProduct, Finset.sum_ite_irrel, Finset.sum_const_zero, (h 0).rowSum]
      by_cases h0 : a 0 = b 0
      · simp [h0, split, ht]
      · simp [h0, split]
    · simp [ht, split]

end CableLaws

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- A crossing is natural for the COPY product of the code it passes through: this is the magic
array of the opposite crossing, `cross t s = (cross s t)ᴴ`. -/
theorem carrierCopy_cross (s t : σ) : CarrierCopy (F.cross s t) := by
  intro e' x z y t'
  -- the blocks of `cross s t` are entries of the blocks of `cross t s`
  have swap : ∀ (e x : F.X s) (z y : F.X t),
      passageBlock (F.cross s t) e x z y = passageBlock (F.cross t s) y z e x := by
    intro e x z y
    have herm := (F.magic t s).hermitian y z
    have h1 : passageBlock (F.cross t s) y z e x = star (passageBlock (F.cross t s) y z x e) := by
      have := congrFun (congrFun herm.eq e) x
      rw [← this]
      rfl
    rw [h1]
    change F.cross s t (z, e) (x, y) = star (F.cross t s (x, y) (z, e))
    rw [F.opposite s t, conjTranspose_apply, star_star]
  simp only [swap]
  have col := congrFun (congrFun ((F.magic t s).columnProduct z t' y) e') x
  rw [Matrix.mul_apply] at col
  calc (∑ e, passageBlock (F.cross t s) y z e x * passageBlock (F.cross t s) t' z e' e)
      = ∑ e, passageBlock (F.cross t s) t' z e' e * passageBlock (F.cross t s) y z e x :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
        rw [col]
        by_cases h : t' = y
        · subst h; simp
        · simp [h]

/-! ## The frame product -/

/-- The tuples of the frame with slots of sorts `sort`: a physical label at every slot. -/
abbrev Tup {N : ℕ} (sort : Fin N → σ) : Type := (i : Fin N) → F.X (sort i)

/-- The cabled crossing of the codes at the slots `1, …, N` through the code at slot `0`, in
blocks indexed by the tuples of the tail. -/
def headCross {N : ℕ} (sort : Fin (N + 1) → σ) (a c : F.Tup (fun i : Fin N => sort i.succ)) :
    Matrix (F.X (sort 0)) (F.X (sort 0)) ℂ :=
  cableBlocks (fun i : Fin N => F.cross (sort i.succ) (sort 0)) a c

/-- **The frame product** (for Lemma 13.28): the second factor passes the first by the crossings and
the slots multiply by their COPY products; recursively in the first slot. -/
def frameMul : ∀ {N : ℕ} (sort : Fin N → σ), Matrix (F.Tup sort) (F.Tup sort × F.Tup sort) ℂ
  | 0, _ => fun _ _ => 1
  | N + 1, sort => fun z xy => if xy.1 0 = z 0 then
      ∑ a : F.Tup (fun i : Fin N => sort i.succ), F.headCross sort a (Fin.tail xy.1) (z 0) (xy.2 0) *
        frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, Fin.tail xy.2) else 0

/-- On the empty sort word every entry of the frame product is `1`. -/
theorem frameMul_zero (sort : Fin 0 → σ) (z x y : F.Tup sort) : F.frameMul sort z (x, y) = 1 := rfl

/-- Recursive formula for the frame product on a sort word of length `N + 1`: the head slot must
    agree with the output, and the head crossing is summed against the product of the tails. -/
theorem frameMul_succ {N : ℕ} (sort : Fin (N + 1) → σ) (z x y : F.Tup sort) :
    F.frameMul sort z (x, y) = if x 0 = z 0 then
      ∑ a : F.Tup (fun i : Fin N => sort i.succ), F.headCross sort a (Fin.tail x) (z 0) (y 0) *
        F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, Fin.tail y) else 0 := rfl

/-- A sum over tuples of a sort word of length `N + 1` splits as a sum over the head colour and the
    tail tuple. -/
theorem sum_tup_succ {N : ℕ} (sort : Fin (N + 1) → σ) {M : Type} [AddCommMonoid M]
    (f : F.Tup sort → M) :
    ∑ c, f c = ∑ c₀ : F.X (sort 0), ∑ c' : F.Tup (fun i : Fin N => sort i.succ),
      f (Fin.cons c₀ c') := by
  rw [← (Fin.consEquiv (fun i => F.X (sort i))).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The cable blocks of a passage on a word of length `N + 1` split into the passage block of the
    head slot and the cable blocks of the tail. -/
theorem cableBlocks_head {Y : Type} [Fintype Y] [DecidableEq Y] {N : ℕ} (sort : Fin (N + 1) → σ)
    (pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ) (a c : F.Tup sort) :
    cableBlocks (fun i => pass (sort i)) a c =
      passageBlock (pass (sort 0)) (a 0) (c 0) *
        cableBlocks (fun i : Fin N => pass (sort i.succ)) (Fin.tail a) (Fin.tail c) := by
  rw [cableBlocks_succ]
  rfl

/-- Two tuples on a nonempty sort word are equal iff their heads and their tails are equal. -/
theorem tup_eq_iff {N : ℕ} (sort : Fin (N + 1) → σ) (z y : F.Tup sort) :
    z = y ↔ z 0 = y 0 ∧ Fin.tail z = Fin.tail y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail y, h0, ht]

/-- The unit of the frame: the constant vector. -/
def frameUnit {N : ℕ} (sort : Fin N → σ) : F.Tup sort → ℂ := fun _ => 1

/-- **The unit law on the left**: `m(η ⊗ y) = y`, in entries. -/
theorem frame_unit_mul : ∀ {N : ℕ} (sort : Fin N → σ) (z y : F.Tup sort),
    ∑ x, F.frameMul sort z (x, y) = if z = y then 1 else 0
  | 0, sort, z, y => by
    have uniq : ∀ c : F.Tup sort, c = z := fun c => funext fun i => i.elim0
    simp [frameMul_zero, uniq y]
  | N + 1, sort, z, y => by
    have ih := frame_unit_mul (fun i : Fin N => sort i.succ)
    rw [F.sum_tup_succ sort]
    simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have rs : ∀ a : F.Tup (fun i : Fin N => sort i.succ),
        ∑ x', F.headCross sort a x' (z 0) (y 0) = if z 0 = y 0 then 1 else 0 := by
      intro a
      have := cableBlocks_rowSum (fun i : Fin N => F.cross (sort i.succ) (sort 0))
        (fun i => (F.magic _ _).rowSum) a
      have := congrFun (congrFun this (z 0)) (y 0)
      simpa only [headCross, Matrix.sum_apply, Matrix.one_apply] using this
    simp only [rs, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, ih,
      F.tup_eq_iff sort z y]
    by_cases h0 : z 0 = y 0
    · simp [h0]
    · simp [h0]

/-- **The unit law on the right**: `m(x ⊗ η) = x`, in entries. -/
theorem frame_mul_unit : ∀ {N : ℕ} (sort : Fin N → σ) (z x : F.Tup sort),
    ∑ y, F.frameMul sort z (x, y) = if z = x then 1 else 0
  | 0, sort, z, x => by
    have uniq : ∀ c : F.Tup sort, c = z := fun c => funext fun i => i.elim0
    simp [frameMul_zero, uniq x]
  | N + 1, sort, z, x => by
    have ih := frame_mul_unit (fun i : Fin N => sort i.succ)
    rw [F.sum_tup_succ sort]
    simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    have uf : ∀ a : F.Tup (fun i : Fin N => sort i.succ),
        ∑ y₀, F.headCross sort a (Fin.tail x) (z 0) y₀ = if a = Fin.tail x then 1 else 0 := by
      intro a
      have := cableBlocks_unitFlip (fun i : Fin N => F.cross (sort i.succ) (sort 0))
        (fun i => F.unitFlip _ _) a (Fin.tail x)
      have := congrFun this (z 0)
      by_cases h : a = Fin.tail x
      · simpa [Matrix.mulVec, dotProduct, h, headCross] using this
      · simpa [Matrix.mulVec, dotProduct, h, headCross] using this
    rw [sum_sum_sum_mul (fun a y₀ => F.headCross sort a (Fin.tail x) (z 0) y₀)
      (fun a y' => F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, y'))]
    simp only [uf, ih, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      F.tup_eq_iff sort z x]
    by_cases h0 : x 0 = z 0
    · simp [h0]
    · have h0' : ¬ z 0 = x 0 := fun h => h0 h.symm
      simp [h0, h0']
/-- **The frame is special**: `m m† = 1`, in entries. -/
theorem frame_special : ∀ {N : ℕ} (sort : Fin N → σ) (z z' : F.Tup sort),
    ∑ x, ∑ y, F.frameMul sort z (x, y) * star (F.frameMul sort z' (x, y)) =
      if z = z' then 1 else 0
  | 0, sort, z, z' => by
    have uniq : ∀ c : F.Tup sort, c = z := fun c => funext fun i => i.elim0
    simp [frameMul_zero, uniq z']
  | N + 1, sort, z, z' => by
    have ih := frame_special (fun i : Fin N => sort i.succ)
    by_cases hz : z 0 = z' 0
    · have term : ∀ x y : F.Tup sort, F.frameMul sort z (x, y) * star (F.frameMul sort z' (x, y)) =
          if x 0 = z 0 then
            (∑ a, F.headCross sort a (Fin.tail x) (z 0) (y 0) *
              F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (a, Fin.tail y)) *
            star (∑ b, F.headCross sort b (Fin.tail x) (z 0) (y 0) *
              F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z') (b, Fin.tail y)) else 0 := by
        intro x y
        rw [frameMul_succ, frameMul_succ, ← hz]
        by_cases h : x 0 = z 0
        · simp only [h, ite_true]
        · simp only [h, ite_false, zero_mul]
      simp only [term]
      rw [F.sum_tup_succ sort]
      simp only [F.sum_tup_succ sort, Fin.cons_zero, Fin.tail_cons, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [special_rearrange]
      have unit : ∀ a b : F.Tup (fun i : Fin N => sort i.succ),
          ∑ x', ∑ y₀, F.headCross sort a x' (z 0) y₀ * star (F.headCross sort b x' (z 0) y₀) =
            if a = b then 1 else 0 := by
        intro a b
        have := cableBlocks_unitary (fun i : Fin N => F.cross (sort i.succ) (sort 0))
          (fun i => F.magic _ _) a b
        have := congrFun (congrFun this (z 0)) (z 0)
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at this
        simp only [headCross]
        rw [this]
        by_cases h : a = b <;> simp [h]
      simp only [unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ih]
      simp only [F.tup_eq_iff sort z z', hz, true_and]
    · have zero : ∀ x y : F.Tup sort,
          F.frameMul sort z (x, y) * star (F.frameMul sort z' (x, y)) = 0 := by
        intro x y
        rw [frameMul_succ, frameMul_succ]
        by_cases h1 : x 0 = z 0
        · have h2 : ¬ x 0 = z' 0 := fun h => hz (h1.symm.trans h)
          simp [h2]
        · simp [h1]
      have hne : ¬ z = z' := fun h => hz (h ▸ rfl)
      simp only [zero, Finset.sum_const_zero, hne, ite_false]


section Cable

variable {Y : Type} [Fintype Y] [DecidableEq Y] (pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ)

/-- The half-braid of the cabled tail through the head code, multiplied by a block of the head
passage (Lemma 13.19: the crossings move past the passages by naturality). -/
theorem head_key (magic : ∀ s, CheckerboardBlockProjections (pass s))
    (braid : ∀ s t, ProbeHalfBraid (F.cross s t) (pass s) (pass t)) {N : ℕ}
    (sort : Fin (N + 1) → σ) (e x' : F.Tup (fun i : Fin N => sort i.succ))
    (a₀ x₀ y₀ : F.X (sort 0)) :
    passageBlock (pass (sort 0)) a₀ x₀ * ∑ X, ∑ Y₀, F.headCross sort e X a₀ Y₀ •
        (cableBlocks (fun i : Fin N => pass (sort i.succ)) X x' * passageBlock (pass (sort 0)) Y₀ y₀) =
      ∑ e₂, F.headCross sort e₂ x' x₀ y₀ •
        (passageBlock (pass (sort 0)) a₀ x₀ * cableBlocks (fun i : Fin N => pass (sort i.succ)) e e₂) := by
  have hb := ProbeHalfBraid.cablePass (fun i : Fin N => F.cross (sort i.succ) (sort 0))
    (fun i : Fin N => pass (sort i.succ)) (pass (sort 0)) (fun i => braid _ _) x' e y₀ a₀
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hb
  change (∑ X, ∑ Y₀, F.headCross sort e X a₀ Y₀ •
      (cableBlocks (fun i : Fin N => pass (sort i.succ)) X x' * passageBlock (pass (sort 0)) Y₀ y₀)) =
    ∑ j₁, ∑ j₂, F.headCross sort j₂ x' j₁ y₀ •
      (passageBlock (pass (sort 0)) a₀ j₁ * cableBlocks (fun i : Fin N => pass (sort i.succ)) e j₂)
    at hb
  rw [hb]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, (magic _).rowProduct, ite_mul,
    zero_mul, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **(Lemma 13.19), the product law of the cabled passage.** For a carrier whose passages are
magic arrays satisfying the half-braids with the crossings, the cabled passage of the frame is
natural for the frame product:
`∑_c m(c; x, y) • B(a, c) = ∑_{x', y'} m(a; x', y') • B(x', x) B(y', y)`. -/
theorem frameMul_cable (magic : ∀ s, CheckerboardBlockProjections (pass s))
    (braid : ∀ s t, ProbeHalfBraid (F.cross s t) (pass s) (pass t)) :
    ∀ {N : ℕ} (sort : Fin N → σ) (a x y : F.Tup sort),
      ∑ c, F.frameMul sort c (x, y) • cableBlocks (fun i => pass (sort i)) a c =
        ∑ x', ∑ y', F.frameMul sort a (x', y') •
          (cableBlocks (fun i => pass (sort i)) x' x * cableBlocks (fun i => pass (sort i)) y' y)
  | 0, sort, a, x, y => by
    have uniq : ∀ c : F.Tup sort, c = a := fun c => funext fun i => i.elim0
    have one : ∀ c c' : F.Tup sort, cableBlocks (fun i => pass (sort i)) c c' = 1 :=
      fun _ _ => by simp [cableBlocks]
    have card : Fintype.card (F.Tup sort) = 1 := Fintype.card_eq_one_iff.mpr ⟨a, uniq⟩
    simp only [frameMul_zero, one, one_smul, Matrix.one_mul, Finset.sum_const, Finset.card_univ,
      card]
  | N + 1, sort, a, x, y => by
    have ih := frameMul_cable magic braid (fun i : Fin N => sort i.succ)
    rw [F.sum_tup_succ sort]
    simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, cableBlocks_head, ite_smul, zero_smul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [frame_rearrange_first]
    simp only [ih]
    rw [frame_rearrange_left]
    conv_rhs =>
      rw [F.sum_tup_succ sort]
      simp only [F.sum_tup_succ sort, frameMul_succ, Fin.cons_zero, Fin.tail_cons, cableBlocks_head,
        ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [frame_rearrange_right]
      simp only [F.head_key pass magic braid]

end Cable

/-- **Lemma 13.19, the frame product is associative.** -/
theorem frameMul_assoc : ∀ {N : ℕ} (sort : Fin N → σ) (z x y w : F.Tup sort),
    ∑ c, F.frameMul sort z (c, w) * F.frameMul sort c (x, y) =
      ∑ d, F.frameMul sort z (x, d) * F.frameMul sort d (y, w)
  | 0, sort, z, x, y, w => by
    have uniq : ∀ c : F.Tup sort, c = z := fun c => funext fun i => i.elim0
    have card : Fintype.card (F.Tup sort) = 1 := Fintype.card_eq_one_iff.mpr ⟨z, uniq⟩
    simp only [frameMul_zero, mul_one, Finset.sum_const, Finset.card_univ, card]
  | N + 1, sort, z, x, y, w => by
    have ih := frameMul_assoc (fun i : Fin N => sort i.succ)
    by_cases hx : x 0 = z 0
    · rw [F.sum_tup_succ sort, F.sum_tup_succ sort]
      simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, hx, ite_true, ite_mul, mul_ite,
        zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      -- the cabled crossing of the tail through the head code is natural for the tail product
      have cab := F.frameMul_cable (fun t => F.cross t (sort 0)) (fun t => F.magic t (sort 0))
        (fun s t => F.braid s t (sort 0)) (fun i : Fin N => sort i.succ)
      have cabE : ∀ f e : F.Tup (fun i : Fin N => sort i.succ),
          ∑ c, F.frameMul (fun i : Fin N => sort i.succ) c (e, Fin.tail y) *
              F.headCross sort f c (z 0) (w 0) =
            ∑ e', ∑ y', F.frameMul (fun i : Fin N => sort i.succ) f (e', y') *
              ∑ t, F.headCross sort e' e (z 0) t * F.headCross sort y' (Fin.tail y) t (w 0) := by
        intro f e
        have := congrFun (congrFun (cab f e (Fin.tail y)) (z 0)) (w 0)
        simp only [headCross]
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] using this
      have copy := carrierCopy_cableBlocks (fun i : Fin N => F.cross (sort i.succ) (sort 0))
        (fun i => F.carrierCopy_cross _ _)
      have copy_e : ∀ e' : F.Tup (fun i : Fin N => sort i.succ), ∀ t,
          ∑ e, F.headCross sort e (Fin.tail x) (z 0) (y 0) * F.headCross sort e' e (z 0) t =
            if t = y 0 then F.headCross sort e' (Fin.tail x) (z 0) (y 0) else 0 :=
        fun e' t => copy e' (Fin.tail x) (z 0) (y 0) t
      -- both sides as one triple sum
      trans ∑ f, ∑ h, ∑ g, F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (f, Fin.tail w) *
          F.frameMul (fun i : Fin N => sort i.succ) f (h, g) *
          (F.headCross sort h (Fin.tail x) (z 0) (y 0) * F.headCross sort g (Fin.tail y) (y 0) (w 0))
      · -- the left side
        have stepA : (∑ c, (∑ f, F.headCross sort f c (z 0) (w 0) *
              F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (f, Fin.tail w)) *
            ∑ e, F.headCross sort e (Fin.tail x) (z 0) (y 0) *
              F.frameMul (fun i : Fin N => sort i.succ) c (e, Fin.tail y)) =
            ∑ f, ∑ e, (F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (f, Fin.tail w) *
              F.headCross sort e (Fin.tail x) (z 0) (y 0)) *
              ∑ c, F.frameMul (fun i : Fin N => sort i.succ) c (e, Fin.tail y) *
                F.headCross sort f c (z 0) (w 0) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [sum_rotate_three, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        have stepB : ∀ f : F.Tup (fun i : Fin N => sort i.succ),
            (∑ e, (F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (f, Fin.tail w) *
              F.headCross sort e (Fin.tail x) (z 0) (y 0)) *
              ∑ e', ∑ y', F.frameMul (fun i : Fin N => sort i.succ) f (e', y') *
                ∑ t, F.headCross sort e' e (z 0) t * F.headCross sort y' (Fin.tail y) t (w 0)) =
            ∑ e', ∑ y', F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (f, Fin.tail w) *
              F.frameMul (fun i : Fin N => sort i.succ) f (e', y') *
              ∑ t, (∑ e, F.headCross sort e (Fin.tail x) (z 0) (y 0) * F.headCross sort e' e (z 0) t) *
                F.headCross sort y' (Fin.tail y) t (w 0) := by
          intro f
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [sum_rotate_four]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [stepA]
        simp only [cabE, stepB, copy_e, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      · -- the right side
        have stepR : (∑ d, (∑ h, F.headCross sort h (Fin.tail x) (z 0) (y 0) *
              F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (h, d)) *
            ∑ g, F.headCross sort g (Fin.tail y) (y 0) (w 0) *
              F.frameMul (fun i : Fin N => sort i.succ) d (g, Fin.tail w)) =
            ∑ h, ∑ g, (F.headCross sort h (Fin.tail x) (z 0) (y 0) *
              F.headCross sort g (Fin.tail y) (y 0) (w 0)) *
              ∑ d, F.frameMul (fun i : Fin N => sort i.succ) (Fin.tail z) (h, d) *
                F.frameMul (fun i : Fin N => sort i.succ) d (g, Fin.tail w) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [sum_rotate_three, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        rw [stepR]
        simp only [← ih, Finset.mul_sum]
        rw [sum_rotate_three]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    · have l : ∀ c : F.Tup sort, F.frameMul sort z (c, w) * F.frameMul sort c (x, y) = 0 := by
        intro c
        rw [frameMul_succ, frameMul_succ]
        by_cases hc : c 0 = z 0
        · have hxc : ¬ x 0 = c 0 := fun h => hx (h.trans hc)
          simp only [hxc, ite_false, mul_zero]
        · simp only [hc, ite_false, zero_mul]
      have r : ∀ d : F.Tup sort, F.frameMul sort z (x, d) * F.frameMul sort d (y, w) = 0 := by
        intro d
        simp only [frameMul_succ, hx, ite_false, zero_mul]
      simp only [l, r, Finset.sum_const_zero]


end CodeFamily

end SymPlGH.Evaluation.Frames
