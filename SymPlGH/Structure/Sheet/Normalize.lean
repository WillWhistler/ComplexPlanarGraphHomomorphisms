module

public import SymPlGH.Structure.Sheet.Labels
public import Mathlib.Algebra.Field.Subfield.Defs

/-!
# Normalized presentations

Section 40 and Theorems 22.8 and 23.3: normalization at the
representative of each core at zero moves its phase to `H`. A presentation
can be gauged so that the reference row `x₀` and column `y₀` of word zero have
phase one and the core is one on the row and column of their labels
(`normalize`): the phases are multiplied by constants and by functions of the
core labels, the core by the inverse factors. The labels, the parameters and
both moment laws are kept, and so are reduction and the ordinary form.

After normalization the square of every phase and every core entry is a
quotient of entries of the table (`sq_mem_of_normal`). Hence, for entries in
a field `K` in which every root of unity has `T`-th power one, all phases and
core entries have `2T`-th power one (`normalize_pow`). This bounds the orders
of the roots of unity of a presentation, so that its existence is decided by
a finite real sentence.
-/

@[expose] public section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- Finite-order complex numbers have modulus one. -/
theorem norm_tors {z : ℂ} (h : IsOfFinOrder z) : ‖z‖ = 1 := by
  obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact Complex.norm_eq_one_of_pow_eq_one hp hk.ne'

/-- Inverses of finite-order elements have finite order. -/
theorem tors_inv {z : ℂ} (h : IsOfFinOrder z) : IsOfFinOrder z⁻¹ := by
  obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [inv_pow, hp, inv_one]⟩

/-- Quotients of finite-order elements have finite order. -/
theorem tors_div {z w : ℂ} (hz : IsOfFinOrder z) (hw : IsOfFinOrder w) : IsOfFinOrder (z / w) := by
  rw [div_eq_mul_inv]; exact hz.mul (tors_inv hw)

/-- A finite-order element times its conjugate is one. -/
theorem mul_conj_tors {z : ℂ} (h : IsOfFinOrder z) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_tors h]; simp

/-- Scaling the phases by a function of the core label keeps the moment law. -/
theorem momentLaw_scale {n : ℕ} {C E : Type} [Fintype E] (core : Fin n → C) (word : Fin n → E → Bool)
    (θ θ' : Fin n → ℂ) (f : C → ℂ) (hθ : ∀ x, θ' x = θ x * f (core x))
    (h : MomentLaw core word θ) : MomentLaw core word θ' := by
  classical
  have key : ∀ a s d, labelMoment core word θ' a s d = f a ^ d * labelMoment core word θ a s d := by
    intro a s d
    unfold labelMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [hθ, mul_pow, hx.1, mul_comm]
    · rw [mul_zero]
  intro d
  obtain ⟨b, hb⟩ := h d
  exact ⟨b, fun a s => by rw [key, key, hb, mul_assoc]⟩

/-- Multiplying the rows and columns of a Hadamard-type matrix by numbers of
modulus one keeps `M Mᴴ = k • 1`. -/
theorem hadamard_scale {C : Type} [Fintype C] [DecidableEq C] (M : Matrix C C ℂ) (u v : C → ℂ)
    (hu : ∀ a, u a * conj (u a) = 1) (hv : ∀ b, v b * conj (v b) = 1) {k : ℂ}
    (h : M * Mᴴ = k • (1 : Matrix C C ℂ)) :
    (Matrix.of fun a b => M a b * u a * v b) * (Matrix.of fun a b => M a b * u a * v b)ᴴ =
      k • (1 : Matrix C C ℂ) := by
  ext a a'
  have h' := congrFun (congrFun h a) a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Complex.star_def] at h' ⊢
  have e : ∀ b, M a b * u a * v b * conj (M a' b * u a' * v b) =
      (M a b * conj (M a' b)) * (u a * conj (u a')) := by
    intro b
    rw [map_mul, map_mul]
    linear_combination (M a b * conj (M a' b) * (u a * conj (u a'))) * hv b
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.sum_mul, h']
  by_cases ha : a = a'
  · subst ha; rw [hu, mul_one]
  · simp [ha]

namespace GridPresentation

variable (G : GridPresentation A) (x0 : Fin l) (y0 : Fin r)

/-- The core labels of the reference row and column. -/
abbrev a0 : G.Core := G.leftCore x0
/-- The right core at the first column. -/
abbrev b0 : G.Core := G.rightCore y0

/-- Every core entry of the normalized presentation is nonzero. -/
alias core_ne := SymPlGH.Structure.GridPresentation.core_ne_zero
/-- Left phases are nonzero. -/
theorem lp_ne (x : Fin l) : G.leftPhase x ≠ 0 := ne_zero_of_isOfFinOrder (G.leftPhase_torsion x)
/-- Right phases are nonzero. -/
theorem rp_ne (y : Fin r) : G.rightPhase y ≠ 0 := ne_zero_of_isOfFinOrder (G.rightPhase_torsion y)

/-- The normalized row factor of a core label. -/
noncomputable def fL (a : G.Core) : ℂ :=
  G.core a (G.b0 y0) / (G.leftPhase x0 * G.core (G.a0 x0) (G.b0 y0))

/-- The normalized column factor of a core label. -/
noncomputable def fR (b : G.Core) : ℂ :=
  G.core (G.a0 x0) b / (G.rightPhase y0 * G.core (G.a0 x0) (G.b0 y0))

/-- Left normalizing factors have finite order. -/
theorem fL_tors (a : G.Core) : IsOfFinOrder (G.fL x0 y0 a) :=
  tors_div (G.core_torsion _ _) ((G.leftPhase_torsion x0).mul (G.core_torsion _ _))

/-- Right normalizing factors have finite order. -/
theorem fR_tors (b : G.Core) : IsOfFinOrder (G.fR x0 y0 b) :=
  tors_div (G.core_torsion _ _) ((G.rightPhase_torsion y0).mul (G.core_torsion _ _))

/-- **The normalized presentation.** -/
noncomputable def normalize : GridPresentation A where
  Core := G.Core
  Axis := G.Axis
  leftCore := G.leftCore
  leftWord := G.leftWord
  rightCore := G.rightCore
  rightWord := G.rightWord
  left_onto := G.left_onto
  right_onto := G.right_onto
  scale := G.scale * G.leftPhase x0 * G.rightPhase y0 * G.core (G.a0 x0) (G.b0 y0)
  scale_ne_zero := mul_ne_zero (mul_ne_zero (mul_ne_zero G.scale_ne_zero (G.lp_ne x0))
    (G.rp_ne y0)) (G.core_ne _ _)
  leftPhase x := G.leftPhase x * G.fL x0 y0 (G.leftCore x)
  rightPhase y := G.rightPhase y * G.fR x0 y0 (G.rightCore y)
  leftPhase_torsion x := (G.leftPhase_torsion x).mul (G.fL_tors x0 y0 _)
  rightPhase_torsion y := (G.rightPhase_torsion y).mul (G.fR_tors x0 y0 _)
  core := Matrix.of fun a b => G.core a b * (G.core a (G.b0 y0))⁻¹ *
    (G.core (G.a0 x0) (G.b0 y0) / G.core (G.a0 x0) b)
  core_torsion a b := ((G.core_torsion _ _).mul (tors_inv (G.core_torsion _ _))).mul
    (tors_div (G.core_torsion _ _) (G.core_torsion _ _))
  hadamard := hadamard_scale G.core _ _ (fun a => mul_conj_tors (tors_inv (G.core_torsion _ _)))
    (fun b => mul_conj_tors (tors_div (G.core_torsion _ _) (G.core_torsion _ _))) G.hadamard
  axis := G.axis
  axis_ne_zero := G.axis_ne_zero
  axis_ne_one := G.axis_ne_one
  axis_ne_neg_one := G.axis_ne_neg_one
  entry x y := by
    rw [G.entry]
    simp only [Matrix.of_apply]
    unfold fL fR
    have := G.core_ne (G.a0 x0) (G.b0 y0)
    have := G.core_ne (G.leftCore x) (G.b0 y0)
    have := G.core_ne (G.a0 x0) (G.rightCore y)
    have := G.lp_ne x0
    have := G.rp_ne y0
    field_simp
  leftMoment := momentLaw_scale _ _ _ _ (G.fL x0 y0) (fun _ => rfl) G.leftMoment
  rightMoment := momentLaw_scale _ _ _ _ (G.fR x0 y0) (fun _ => rfl) G.rightMoment

/-- Normalizing a reduced grid gives a reduced grid. -/
theorem normalize_reduced (h : G.Reduced) : (G.normalize x0 y0).Reduced := h

/-- After normalization the reference left phase is one. -/
theorem normalize_leftPhase_ref : (G.normalize x0 y0).leftPhase x0 = 1 := by
  change G.leftPhase x0 * (G.core (G.leftCore x0) (G.b0 y0) /
    (G.leftPhase x0 * G.core (G.a0 x0) (G.b0 y0))) = 1
  have := G.core_ne (G.a0 x0) (G.b0 y0)
  have := G.lp_ne x0
  field_simp

/-- After normalization the reference right phase is one. -/
theorem normalize_rightPhase_ref : (G.normalize x0 y0).rightPhase y0 = 1 := by
  change G.rightPhase y0 * (G.core (G.a0 x0) (G.rightCore y0) /
    (G.rightPhase y0 * G.core (G.a0 x0) (G.b0 y0))) = 1
  have := G.core_ne (G.a0 x0) (G.b0 y0)
  have := G.rp_ne y0
  field_simp

/-- After normalization the reference core column is one. -/
theorem normalize_core_refCol (a : G.Core) :
    (G.normalize x0 y0).core a ((G.normalize x0 y0).rightCore y0) = 1 := by
  change G.core a (G.b0 y0) * (G.core a (G.b0 y0))⁻¹ *
    (G.core (G.a0 x0) (G.b0 y0) / G.core (G.a0 x0) (G.b0 y0)) = 1
  have := G.core_ne (G.a0 x0) (G.b0 y0)
  have := G.core_ne a (G.b0 y0)
  field_simp

/-- After normalization the reference core row is one. -/
theorem normalize_core_refRow (b : G.Core) :
    (G.normalize x0 y0).core ((G.normalize x0 y0).leftCore x0) b = 1 := by
  change G.core (G.a0 x0) b * (G.core (G.a0 x0) (G.b0 y0))⁻¹ *
    (G.core (G.a0 x0) (G.b0 y0) / G.core (G.a0 x0) b) = 1
  have := G.core_ne (G.a0 x0) (G.b0 y0)
  have := G.core_ne (G.a0 x0) b
  field_simp

end GridPresentation

namespace GridPresentation

variable (G : GridPresentation A)

/-- **Values of a normalized presentation.** If the reference row and column
have word zero and phase one and the core is one on their labels, then the
squares of the phases and the core entries are quotients of entries. -/
theorem sq_mem_of_normal (K : Subfield ℂ) (hA : ∀ x y, A x y ∈ K) (x0 : Fin l) (y0 : Fin r)
    (hw : G.leftWord x0 = fun _ => false) (hw' : G.rightWord y0 = fun _ => false)
    (hp : G.leftPhase x0 = 1) (hp' : G.rightPhase y0 = 1)
    (hc : ∀ a, G.core a (G.rightCore y0) = 1) (hc' : ∀ b, G.core (G.leftCore x0) b = 1) :
    (∀ x, G.leftPhase x ^ 2 ∈ K) ∧ (∀ y, G.rightPhase y ^ 2 ∈ K) ∧ ∀ a b, G.core a b ∈ K := by
  have hs := G.scale_ne_zero
  have hκ : ∀ j, G.axis j ≠ 0 := G.axis_ne_zero
  have e00 : A x0 y0 = G.scale := by
    rw [G.entry, hp, hp', hc, hw, hw', wordFactor_self]; ring
  refine ⟨fun x => ?_, fun y => ?_, fun a b => ?_⟩
  · obtain ⟨y, hyc, hyw⟩ := G.right_onto (G.rightCore y0) (G.leftWord x)
    have e1 : A x y0 = G.scale * G.leftPhase x * wordFactor G.axis (G.leftWord x) (fun _ => false) := by
      rw [G.entry, hp', hc, hw']; ring
    have e2 : A x y = G.scale * G.leftPhase x * G.rightPhase y := by
      rw [G.entry, hyc, hc, hyw, wordFactor_self]; ring
    have e3 : A x0 y = G.scale * G.rightPhase y * wordFactor G.axis (G.leftWord x) (fun _ => false) := by
      rw [G.entry, hp, hyc, hc, hw, hyw, wordFactor_comm]; ring
    have hwf := wordFactor_ne_zero hκ (G.leftWord x) (fun _ => false)
    have hy := G.rp_ne y
    have key : G.leftPhase x ^ 2 = A x y0 * A x y / (A x0 y * A x0 y0) := by
      rw [e1, e2, e3, e00]; field_simp
    rw [key]
    exact K.div_mem (K.mul_mem (hA _ _) (hA _ _)) (K.mul_mem (hA _ _) (hA _ _))
  · obtain ⟨x, hxc, hxw⟩ := G.left_onto (G.leftCore x0) (G.rightWord y)
    have e1 : A x0 y = G.scale * G.rightPhase y * wordFactor G.axis (fun _ => false) (G.rightWord y) := by
      rw [G.entry, hp, hc', hw]; ring
    have e2 : A x y = G.scale * G.leftPhase x * G.rightPhase y := by
      rw [G.entry, hxc, hc', hxw, wordFactor_self]; ring
    have e3 : A x y0 = G.scale * G.leftPhase x * wordFactor G.axis (fun _ => false) (G.rightWord y) := by
      rw [G.entry, hp', hxc, hc', hw', hxw, wordFactor_comm]; ring
    have hwf := wordFactor_ne_zero hκ (fun _ => false) (G.rightWord y)
    have hx := G.lp_ne x
    have key : G.rightPhase y ^ 2 = A x0 y * A x y / (A x y0 * A x0 y0) := by
      rw [e1, e2, e3, e00]; field_simp
    rw [key]
    exact K.div_mem (K.mul_mem (hA _ _) (hA _ _)) (K.mul_mem (hA _ _) (hA _ _))
  · obtain ⟨x, hxc, hxw⟩ := G.left_onto a (fun _ => false)
    obtain ⟨y, hyc, hyw⟩ := G.right_onto b (fun _ => false)
    have e1 : A x y = G.scale * G.leftPhase x * G.rightPhase y * G.core a b := by
      rw [G.entry, hxc, hyc, hxw, hyw, wordFactor_self]; ring
    have e2 : A x y0 = G.scale * G.leftPhase x := by
      rw [G.entry, hp', hxc, hc, hxw, hw', wordFactor_self]; ring
    have e3 : A x0 y = G.scale * G.rightPhase y := by
      rw [G.entry, hp, hyc, hc', hw, hyw, wordFactor_self]; ring
    have hx := G.lp_ne x
    have hy := G.rp_ne y
    have key : G.core a b = A x y * A x0 y0 / (A x y0 * A x0 y) := by
      rw [e1, e2, e3, e00]; field_simp
    rw [key]
    exact K.div_mem (K.mul_mem (hA _ _) (hA _ _)) (K.mul_mem (hA _ _) (hA _ _))

/-- **Bounded torsion after normalization.** If every root of unity of a
field `K` containing the entries has `T`-th power one, then the normalized
presentation at a row and a column of word zero has all phases and core
entries of `2T`-th power one. -/
theorem normalize_pow (K : Subfield ℂ) (hA : ∀ x y, A x y ∈ K) (T : ℕ)
    (hT : ∀ w ∈ K, IsOfFinOrder w → w ^ T = 1) (x0 : Fin l) (y0 : Fin r)
    (hw : G.leftWord x0 = fun _ => false) (hw' : G.rightWord y0 = fun _ => false) :
    (∀ x, (G.normalize x0 y0).leftPhase x ^ (2 * T) = 1) ∧
      (∀ y, (G.normalize x0 y0).rightPhase y ^ (2 * T) = 1) ∧
      ∀ a b, (G.normalize x0 y0).core a b ^ (2 * T) = 1 := by
  obtain ⟨h1, h2, h3⟩ := (G.normalize x0 y0).sq_mem_of_normal K hA x0 y0 hw hw'
    (G.normalize_leftPhase_ref x0 y0) (G.normalize_rightPhase_ref x0 y0)
    (G.normalize_core_refCol x0 y0) (G.normalize_core_refRow x0 y0)
  refine ⟨fun x => ?_, fun y => ?_, fun a b => ?_⟩
  · rw [pow_mul]
    exact hT _ (h1 x) (((G.normalize x0 y0).leftPhase_torsion x).pow)
  · rw [pow_mul]
    exact hT _ (h2 y) (((G.normalize x0 y0).rightPhase_torsion y).pow)
  · rw [pow_mul, ← pow_mul, mul_comm, pow_mul]
    rw [hT _ (h3 a b) ((G.normalize x0 y0).core_torsion a b), one_pow]

/-- In ordinary mode the normalization at one colour of word zero keeps the
ordinary form. -/
theorem normalize_isOrdinary {q : ℕ} {B : Fin q → Fin q → ℂ} (G : GridPresentation B)
    (h : G.IsOrdinary) (x0 : Fin q) : (G.normalize x0 x0).IsOrdinary := by
  obtain ⟨hc, hw, hp, hs⟩ := h
  have hs' : ∀ a b, G.core a b = G.core b a := fun a b => by
    have := congrFun (congrFun hs b) a
    simpa [Matrix.transpose_apply] using this
  refine ⟨hc, hw, ?_, ?_⟩
  · funext y
    change G.rightPhase y * (G.core (G.leftCore x0) (G.rightCore y) /
      (G.rightPhase x0 * G.core (G.leftCore x0) (G.rightCore x0))) =
      G.leftPhase y * (G.core (G.leftCore y) (G.rightCore x0) /
      (G.leftPhase x0 * G.core (G.leftCore x0) (G.rightCore x0)))
    rw [hp, hc, hs' (G.leftCore x0) (G.leftCore y)]
  · ext a b
    change G.core b a * (G.core b (G.rightCore x0))⁻¹ *
      (G.core (G.leftCore x0) (G.rightCore x0) / G.core (G.leftCore x0) a) =
      G.core a b * (G.core a (G.rightCore x0))⁻¹ *
      (G.core (G.leftCore x0) (G.rightCore x0) / G.core (G.leftCore x0) b)
    rw [hc]
    have := G.core_ne (G.leftCore x0) (G.leftCore x0)
    have := G.core_ne b (G.leftCore x0)
    have := G.core_ne a (G.leftCore x0)
    have := G.core_ne (G.leftCore x0) a
    have := G.core_ne (G.leftCore x0) b
    rw [hs' b a, hs' b (G.leftCore x0), hs' a (G.leftCore x0)]
    field_simp

end GridPresentation

end SymPlGH.Structure
