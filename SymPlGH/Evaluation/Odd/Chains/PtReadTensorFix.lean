module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnitR
public import SymPlGH.Evaluation.Odd.Chains.PtReadLoopClosure
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# A product of maps fixed by the cut of the pin, read at the pin (Lemma 15.17)

Lemma 15.17 (the passage past a concatenation is the successive passage).

Through a reading at the points of a reference (`PtRead`), with the points passing a word `X₁` isometrically:

* `pass_off_of_cutFix`: a vector fixed by the cut `Q = passCut X₁ t₀ t₀` of the points of `t₀` returning past `X₁`
  is carried by the passage only to the point `t₀` (the passage of `t₀` through `X₁` is literal on it);
* `rd_tensorHom_of_fix`: if the reading of `f₁` at `t₀` is fixed by `Q`, then `f₁ ⊗ f₂` reads at `t₀` as the product of
  the readings of `f₁` and of `f₂` at `t₀`;
* `rd_fix_of_tensor_fix`: a map `J` of `X₁ X₂` absorbing such a product `f₁ ⊗ f₂`, with `f₂` read at `t₀` fixed by the
  cut `Q₂` of the points of `t₀` returning past `X₂`, is read at `t₀` with its columns fixed by `1 ⊗ Q₂`;
* `iso_fix_of_block`: the rows at `t₀` of an isometry `i` whose range projection `i iᴴ` is block-diagonal in the point
  are fixed by `1 ⊗ Q₂` when the block of `i iᴴ` at `t₀` is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix
open scoped ComplexOrder

universe u v

/-- **The rows at a point of an isometry are fixed by a matrix fixing the block of its range projection at that
point** (the range projection block-diagonal in the point): if `Σ_b Q(b₁, b) (i iᴴ)((t₀, a, b), (t₀, y)) =
(i iᴴ)((t₀, a, b₁), (t₀, y))`, then `Σ_b Q(b₁, b) i((t₀, a, b), h) = i((t₀, a, b₁), h)`. -/
theorem iso_fix_of_block {P n₁ n₂ H : Type} [Fintype P] [DecidableEq P] [Fintype n₁] [Fintype n₂] [Fintype H]
    [DecidableEq H]
    (i : Matrix (P × (n₁ × n₂)) H ℂ) (hi : iᴴ * i = 1) (t₀ : P)
    (hdiag : ∀ x t y, t ≠ t₀ → (i * iᴴ) (t₀, x) (t, y) = 0) (Q : Matrix n₂ n₂ ℂ)
    (hQ : ∀ a b₁ y, ∑ b, Q b₁ b * (i * iᴴ) (t₀, (a, b)) (t₀, y) = (i * iᴴ) (t₀, (a, b₁)) (t₀, y))
    (a : n₁) (b₁ : n₂) (h : H) :
    ∑ b, Q b₁ b * i (t₀, (a, b)) h = i (t₀, (a, b₁)) h := by
  have hrow : ∀ x, i (t₀, x) h = ∑ y, (i * iᴴ) (t₀, x) (t₀, y) * i (t₀, y) h := by
    intro x
    have e : i = i * iᴴ * i := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    have e1 := congrFun (congrFun e (t₀, x)) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e1
    rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun y _ => by rw [hdiag x t y ht, zero_mul])
      (by simp)] at e1
    exact e1
  calc ∑ b, Q b₁ b * i (t₀, (a, b)) h
      = ∑ b, Q b₁ b * ∑ y, (i * iᴴ) (t₀, (a, b)) (t₀, y) * i (t₀, y) h :=
        Finset.sum_congr rfl fun b _ => by rw [← hrow]
    _ = ∑ y, (∑ b, Q b₁ b * (i * iᴴ) (t₀, (a, b)) (t₀, y)) * i (t₀, y) h := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ y, (i * iᴴ) (t₀, (a, b₁)) (t₀, y) * i (t₀, y) h :=
        Finset.sum_congr rfl fun y _ => by rw [hQ a b₁ y]
    _ = i (t₀, (a, b₁)) h := (hrow (a, b₁)).symm

/-- **The same on the first coordinate**: if `Σ_a' Q(a, a') (i iᴴ)((t₀, a', b), (t₀, y)) = (i iᴴ)((t₀, a, b), (t₀, y))`,
then `Σ_a' Q(a, a') i((t₀, a', b), h) = i((t₀, a, b), h)`. -/
theorem iso_fix_of_block_left {P n₁ n₂ H : Type} [Fintype P] [DecidableEq P] [Fintype n₁] [Fintype n₂]
    [Fintype H] [DecidableEq H] (i : Matrix (P × (n₁ × n₂)) H ℂ) (hi : iᴴ * i = 1) (t₀ : P)
    (hdiag : ∀ x t y, t ≠ t₀ → (i * iᴴ) (t₀, x) (t, y) = 0) (Q : Matrix n₁ n₁ ℂ)
    (hQ : ∀ a b y, ∑ a', Q a a' * (i * iᴴ) (t₀, (a', b)) (t₀, y) = (i * iᴴ) (t₀, (a, b)) (t₀, y))
    (a : n₁) (b : n₂) (h : H) :
    ∑ a', Q a a' * i (t₀, (a', b)) h = i (t₀, (a, b)) h := by
  have hrow : ∀ x, i (t₀, x) h = ∑ y, (i * iᴴ) (t₀, x) (t₀, y) * i (t₀, y) h := by
    intro x
    have e : i = i * iᴴ * i := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    have e1 := congrFun (congrFun e (t₀, x)) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e1
    rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun y _ => by rw [hdiag x t y ht, zero_mul])
      (by simp)] at e1
    exact e1
  calc ∑ a', Q a a' * i (t₀, (a', b)) h
      = ∑ a', Q a a' * ∑ y, (i * iᴴ) (t₀, (a', b)) (t₀, y) * i (t₀, y) h :=
        Finset.sum_congr rfl fun a' _ => by rw [← hrow]
    _ = ∑ y, (∑ a', Q a a' * (i * iᴴ) (t₀, (a', b)) (t₀, y)) * i (t₀, y) h := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ y, (i * iᴴ) (t₀, (a, b)) (t₀, y) * i (t₀, y) h :=
        Finset.sum_congr rfl fun y _ => by rw [hQ a b y]
    _ = i (t₀, (a, b)) h := (hrow (a, b)).symm

/-- **The rows at a point of an isometry expand as the block of its range projection does**: if
`(i iᴴ)((t₀, a, b), (t₀, y)) = Σ_(a'', b'') F₁(a, a'') F₂(b, b'') (i iᴴ)((t₀, a'', b''), (t₀, y))` (the range projection
block-diagonal in the point), then `i((t₀, a, b), h) = Σ_(a'', b'') F₁(a, a'') F₂(b, b'') i((t₀, a'', b''), h)`. -/
theorem iso_expand_of_block {P n₁ n₂ H : Type} [Fintype P] [DecidableEq P] [Fintype n₁] [Fintype n₂]
    [Fintype H] [DecidableEq H] (i : Matrix (P × (n₁ × n₂)) H ℂ) (hi : iᴴ * i = 1) (t₀ : P)
    (hdiag : ∀ x t y, t ≠ t₀ → (i * iᴴ) (t₀, x) (t, y) = 0) (F₁ : Matrix n₁ n₁ ℂ) (F₂ : Matrix n₂ n₂ ℂ)
    (hF : ∀ a b y, (i * iᴴ) (t₀, (a, b)) (t₀, y) =
      ∑ a'', ∑ b'', F₁ a a'' * F₂ b b'' * (i * iᴴ) (t₀, (a'', b'')) (t₀, y))
    (a : n₁) (b : n₂) (h : H) :
    i (t₀, (a, b)) h = ∑ a'', ∑ b'', F₁ a a'' * F₂ b b'' * i (t₀, (a'', b'')) h := by
  have hrow : ∀ x, i (t₀, x) h = ∑ y, (i * iᴴ) (t₀, x) (t₀, y) * i (t₀, y) h := by
    intro x
    have e : i = i * iᴴ * i := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    have e1 := congrFun (congrFun e (t₀, x)) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e1
    rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun y _ => by rw [hdiag x t y ht, zero_mul])
      (by simp)] at e1
    exact e1
  calc i (t₀, (a, b)) h
      = ∑ y, (∑ a'', ∑ b'', F₁ a a'' * F₂ b b'' * (i * iᴴ) (t₀, (a'', b'')) (t₀, y)) * i (t₀, y) h := by
        rw [hrow (a, b)]
        exact Finset.sum_congr rfl fun y _ => by rw [hF a b y]
    _ = ∑ a'', ∑ b'', F₁ a a'' * F₂ b b'' * ∑ y, (i * iᴴ) (t₀, (a'', b'')) (t₀, y) * i (t₀, y) h := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a'', ∑ b'', F₁ a a'' * F₂ b b'' * i (t₀, (a'', b'')) h := by
        simp only [← hrow]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **A vector fixed by the cut of the points of `t₀` returning past an isometrically passed word is carried by the
passage only to `t₀`**: if `Q V = V` with `Q = passCut X t₀ t₀`, then `Σ_a pass((z, s), (t₀, a)) V(a, c) = 0` for
`s ≠ t₀`. -/
theorem pass_off_of_cutFix {X : C} (hp : (K.pass X)ᴴ * K.pass X = 1) (t₀ : K.Pt) {n : Type} [Fintype n]
    (V : Matrix (K.ι X) n ℂ) (hV : K.passCut X t₀ t₀ * V = V) (z : K.ι X) (s : K.Pt) (hs : s ≠ t₀) (c : n) :
    ∑ a, K.pass X (z, s) (t₀, a) * V a c = 0 := by
  let B : Matrix (K.ι X × K.Pt) (K.ι X) ℂ := fun r a => K.pass X r (t₀, a)
  let d : K.ι X × K.Pt → ℂ := fun r => if r.2 = t₀ then 0 else 1
  have hB : Bᴴ * B = 1 := by
    ext a' a
    have e := congrFun (congrFun hp (t₀, a')) (t₀, a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, true_and] at e ⊢
    exact e
  have hBd : Bᴴ * Matrix.diagonal d * B = 1 - K.passCut X t₀ t₀ := by
    ext y' y
    rw [← hB, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, PtRead.passCut, Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : ∀ s, star (B (z, s) y') * d (z, s) * B (z, s) y =
        star (B (z, s) y') * B (z, s) y - if s = t₀ then star (B (z, s) y') * B (z, s) y else 0 := by
      intro s
      by_cases h : s = t₀ <;> simp [d, h]
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rfl
  have hdd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext r
    by_cases h : r.2 = t₀ <;> simp [d, h]
  have hdh : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext r
    by_cases h : r.2 = t₀ <;> simp [d, h]
  let A : Matrix (K.ι X × K.Pt) n ℂ := Matrix.diagonal d * (B * V)
  have hA : Aᴴ * A = 0 := by
    have e : Aᴴ * A = Vᴴ * ((Bᴴ * Matrix.diagonal d * B) * V) := by
      simp only [A, Matrix.conjTranspose_mul, hdh, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal d) (Matrix.diagonal d), hdd]
    rw [e, hBd, Matrix.sub_mul, Matrix.one_mul, hV, sub_self, Matrix.mul_zero]
  have hA0 := Matrix.conjTranspose_mul_self_eq_zero.mp hA
  have e := congrFun (congrFun hA0 (z, s)) c
  change (Matrix.diagonal d * (B * V)) (z, s) c = 0 at e
  rw [Matrix.diagonal_mul, Matrix.mul_apply] at e
  have hd : d (z, s) = 1 := by simp [d, hs]
  rw [hd, one_mul] at e
  exact e

/-- **A product of maps read at the pin, the first fixed by the cut of the pin past its word**: if the reading of `f₁`
at `t₀` is fixed by `Q = passCut X₁ t₀ t₀` and the points pass `X₁` isometrically, then `(f₁ ⊗ f₂)_(t₀)` is
`(f₁)_(t₀) ⊗ (f₂)_(t₀)`. -/
theorem rd_tensorHom_of_fix {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂) {f₁ : X₁ ⟶ X₁} {f₂ : X₂ ⟶ X₂}
    (hf₁ : K.act f₁) (hf₂ : K.act f₂) (hp : (K.pass X₁)ᴴ * K.pass X₁ = 1) (t₀ : K.Pt)
    (hfix : ∀ a b, ∑ c, K.passCut X₁ t₀ t₀ a c * K.rd f₁ (t₀, c) (t₀, b) = K.rd f₁ (t₀, a) (t₀, b))
    (a' a : K.ι X₁) (b' b : K.ι X₂) :
    K.rd (f₁ ⊗ₘ f₂) (t₀, K.pt X₁ X₂ a' b') (t₀, K.pt X₁ X₂ a b) =
      K.rd f₁ (t₀, a') (t₀, a) * K.rd f₂ (t₀, b') (t₀, b) := by
  let V : Matrix (K.ι X₁) (K.ι X₁) ℂ := fun c e => K.rd f₁ (t₀, c) (t₀, e)
  have hV : K.passCut X₁ t₀ t₀ * V = V := by
    ext c e
    rw [Matrix.mul_apply]
    exact hfix c e
  have hoff := K.pass_off_of_cutFix hp t₀ V hV
  rw [MonoidalCategory.tensorHom_def, K.rd_comp_pt (K.act_whiskerRight h₂ hf₁) (K.act_whiskerLeft h₁ hf₂),
    K.sum_tens X₁ X₂]
  simp only [K.rd_whiskerRight h₂ hf₁, K.rd_whiskerLeft h₁ hf₂, K.tens_pt, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs' : ∀ z s a'', ∑ s', star (K.pass X₁ (z, s) (t₀, a')) * K.rd f₂ (s, b') (s', b) *
      K.pass X₁ (z, s') (t₀, a'') = star (K.pass X₁ (z, s) (t₀, a')) * K.rd f₂ (s, b') (s, b) *
      K.pass X₁ (z, s) (t₀, a'') := fun z s a'' =>
    Finset.sum_eq_single s (fun s' _ h => by rw [K.rd_diag hf₂ _ _ (Ne.symm h)]; ring) (by simp)
  simp only [hs']
  calc ∑ a'', (∑ z, ∑ s, star (K.pass X₁ (z, s) (t₀, a')) * K.rd f₂ (s, b') (s, b) *
        K.pass X₁ (z, s) (t₀, a'')) * K.rd f₁ (t₀, a'') (t₀, a)
      = ∑ z, ∑ s, star (K.pass X₁ (z, s) (t₀, a')) * K.rd f₂ (s, b') (s, b) *
          ∑ a'', K.pass X₁ (z, s) (t₀, a'') * V a'' a := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, V]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ z, star (K.pass X₁ (z, t₀) (t₀, a')) * K.rd f₂ (t₀, b') (t₀, b) *
          ∑ a'', K.pass X₁ (z, t₀) (t₀, a'') * V a'' a :=
        Finset.sum_congr rfl fun z _ => Finset.sum_eq_single t₀
          (fun s _ hs => by rw [hoff z s hs a, mul_zero]) (by simp)
    _ = (∑ a'', K.passCut X₁ t₀ t₀ a' a'' * V a'' a) * K.rd f₂ (t₀, b') (t₀, b) := by
        simp only [PtRead.passCut, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a'' _ => by ring
    _ = K.rd f₁ (t₀, a') (t₀, a) * K.rd f₂ (t₀, b') (t₀, b) := by rw [hfix a' a]

/-- **A map absorbing a product, the first factor fixed by the cut of the pin, read at the pin**: if
`J = J (f₁ ⊗ f₂)`, the reading of `f₁` at `t₀` is fixed by `Q₁` and the points pass `X₁` isometrically, then
`J_(t₀)((a, b), w) = Σ_(a'', b'') (f₁)_(t₀)(a, a'') (f₂)_(t₀)(b, b'') J_(t₀)((a'', b''), w)`. -/
theorem rd_eq_tensor_expand {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂) {f₁ : X₁ ⟶ X₁} {f₂ : X₂ ⟶ X₂}
    {Z : C} {J : Z ⟶ X₁ ⊗ X₂} (hf₁ : K.act f₁) (hf₂ : K.act f₂) (hJ : K.act J) (hJf : J ≫ (f₁ ⊗ₘ f₂) = J)
    (hp : (K.pass X₁)ᴴ * K.pass X₁ = 1) (t₀ : K.Pt)
    (hfix₁ : ∀ a b, ∑ c, K.passCut X₁ t₀ t₀ a c * K.rd f₁ (t₀, c) (t₀, b) = K.rd f₁ (t₀, a) (t₀, b))
    (a : K.ι X₁) (b : K.ι X₂) (w : K.ι Z) :
    K.rd J (t₀, K.pt X₁ X₂ a b) (t₀, w) =
      ∑ a'', ∑ b'', K.rd f₁ (t₀, a) (t₀, a'') * K.rd f₂ (t₀, b) (t₀, b'') *
        K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
  have hf : K.act (f₁ ⊗ₘ f₂) := by
    rw [MonoidalCategory.tensorHom_def]
    exact K.act_comp (K.act_whiskerRight h₂ hf₁) (K.act_whiskerLeft h₁ hf₂)
  conv_lhs => rw [← hJf]
  rw [K.rd_comp_pt hJ hf, K.sum_tens X₁ X₂]
  exact Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => by
    rw [K.rd_tensorHom_of_fix h₁ h₂ hf₁ hf₂ hp t₀ hfix₁]

/-- **A map absorbing a product fixed by the cuts of the pin is read at the pin with columns fixed by the cut of the
second word** (Lemma 15.17): if `J = J (f₁ ⊗ f₂)`, the readings of `f₁` and `f₂` at `t₀` are fixed by the cuts `Q₁`,
`Q₂` of the points of `t₀` returning past `X₁` and `X₂`, and the points pass `X₁` isometrically, then
`Σ_b Q₂(b₁, b) J_(t₀)((a, b), w) = J_(t₀)((a, b₁), w)`. -/
theorem rd_fix_of_tensor_fix {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂) {f₁ : X₁ ⟶ X₁} {f₂ : X₂ ⟶ X₂}
    {Z : C} {J : Z ⟶ X₁ ⊗ X₂} (hf₁ : K.act f₁) (hf₂ : K.act f₂) (hJ : K.act J) (hJf : J ≫ (f₁ ⊗ₘ f₂) = J)
    (hp : (K.pass X₁)ᴴ * K.pass X₁ = 1) (t₀ : K.Pt)
    (hfix₁ : ∀ a b, ∑ c, K.passCut X₁ t₀ t₀ a c * K.rd f₁ (t₀, c) (t₀, b) = K.rd f₁ (t₀, a) (t₀, b))
    (hfix₂ : ∀ a b, ∑ c, K.passCut X₂ t₀ t₀ a c * K.rd f₂ (t₀, c) (t₀, b) = K.rd f₂ (t₀, a) (t₀, b))
    (a : K.ι X₁) (b₁ : K.ι X₂) (w : K.ι Z) :
    ∑ b, K.passCut X₂ t₀ t₀ b₁ b * K.rd J (t₀, K.pt X₁ X₂ a b) (t₀, w) = K.rd J (t₀, K.pt X₁ X₂ a b₁) (t₀, w) := by
  have hf : K.act (f₁ ⊗ₘ f₂) := by
    rw [MonoidalCategory.tensorHom_def]
    exact K.act_comp (K.act_whiskerRight h₂ hf₁) (K.act_whiskerLeft h₁ hf₂)
  have hrow : ∀ a₀ b₀, K.rd J (t₀, K.pt X₁ X₂ a₀ b₀) (t₀, w) =
      ∑ a'', ∑ b'', K.rd f₁ (t₀, a₀) (t₀, a'') * K.rd f₂ (t₀, b₀) (t₀, b'') *
        K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
    intro a₀ b₀
    conv_lhs => rw [← hJf]
    rw [K.rd_comp_pt hJ hf, K.sum_tens X₁ X₂]
    exact Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => by
      rw [K.rd_tensorHom_of_fix h₁ h₂ hf₁ hf₂ hp t₀ hfix₁]
  rw [Finset.sum_congr rfl fun b _ => congrArg (K.passCut X₂ t₀ t₀ b₁ b * ·) (hrow a b), hrow a b₁]
  calc ∑ b, K.passCut X₂ t₀ t₀ b₁ b * ∑ a'', ∑ b'', K.rd f₁ (t₀, a) (t₀, a'') * K.rd f₂ (t₀, b) (t₀, b'') *
        K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w)
      = ∑ a'', ∑ b'', K.rd f₁ (t₀, a) (t₀, a'') *
          (∑ b, K.passCut X₂ t₀ t₀ b₁ b * K.rd f₂ (t₀, b) (t₀, b'')) * K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b'' _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a'', ∑ b'', K.rd f₁ (t₀, a) (t₀, a'') * K.rd f₂ (t₀, b₁) (t₀, b'') *
          K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
        simp only [hfix₂]

/-- **The same on the first leg**: `Σ_a' Q₁(a, a') J_(t₀)((a', b), w) = J_(t₀)((a, b), w)`. -/
theorem rd_fix_of_tensor_fix_left {X₁ X₂ : C} (h₁ : K.wire X₁) (h₂ : K.wire X₂) {f₁ : X₁ ⟶ X₁} {f₂ : X₂ ⟶ X₂}
    {Z : C} {J : Z ⟶ X₁ ⊗ X₂} (hf₁ : K.act f₁) (hf₂ : K.act f₂) (hJ : K.act J) (hJf : J ≫ (f₁ ⊗ₘ f₂) = J)
    (hp : (K.pass X₁)ᴴ * K.pass X₁ = 1) (t₀ : K.Pt)
    (hfix₁ : ∀ a b, ∑ c, K.passCut X₁ t₀ t₀ a c * K.rd f₁ (t₀, c) (t₀, b) = K.rd f₁ (t₀, a) (t₀, b))
    (a : K.ι X₁) (b : K.ι X₂) (w : K.ι Z) :
    ∑ a', K.passCut X₁ t₀ t₀ a a' * K.rd J (t₀, K.pt X₁ X₂ a' b) (t₀, w) = K.rd J (t₀, K.pt X₁ X₂ a b) (t₀, w) := by
  have hf : K.act (f₁ ⊗ₘ f₂) := by
    rw [MonoidalCategory.tensorHom_def]
    exact K.act_comp (K.act_whiskerRight h₂ hf₁) (K.act_whiskerLeft h₁ hf₂)
  have hrow : ∀ a₀ b₀, K.rd J (t₀, K.pt X₁ X₂ a₀ b₀) (t₀, w) =
      ∑ a'', ∑ b'', K.rd f₁ (t₀, a₀) (t₀, a'') * K.rd f₂ (t₀, b₀) (t₀, b'') *
        K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
    intro a₀ b₀
    conv_lhs => rw [← hJf]
    rw [K.rd_comp_pt hJ hf, K.sum_tens X₁ X₂]
    exact Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => by
      rw [K.rd_tensorHom_of_fix h₁ h₂ hf₁ hf₂ hp t₀ hfix₁]
  rw [Finset.sum_congr rfl fun a' _ => congrArg (K.passCut X₁ t₀ t₀ a a' * ·) (hrow a' b), hrow a b]
  calc ∑ a', K.passCut X₁ t₀ t₀ a a' * ∑ a'', ∑ b'', K.rd f₁ (t₀, a') (t₀, a'') * K.rd f₂ (t₀, b) (t₀, b'') *
        K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w)
      = ∑ a'', ∑ b'', (∑ a', K.passCut X₁ t₀ t₀ a a' * K.rd f₁ (t₀, a') (t₀, a'')) *
          K.rd f₂ (t₀, b) (t₀, b'') * K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b'' _ => Finset.sum_congr rfl fun a' _ => by ring
    _ = ∑ a'', ∑ b'', K.rd f₁ (t₀, a) (t₀, a'') * K.rd f₂ (t₀, b) (t₀, b'') *
          K.rd J (t₀, K.pt X₁ X₂ a'' b'') (t₀, w) := by
        simp only [hfix₁]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
