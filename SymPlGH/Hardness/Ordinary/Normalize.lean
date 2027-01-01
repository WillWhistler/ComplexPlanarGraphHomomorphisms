module

public import SymPlGH.Assembly.Sheet
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Diagonal square roots into the phases

Lemma 31.4: choose
a root-of-unity square root `s_a` of each diagonal entry of the core,
divide row and column `a` of the core by it and multiply the physical
phases of class `a` by it. The physical matrix is unchanged, the core
stays symmetric complex Hadamard with torsion entries, and its diagonal
is one.
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly
open scoped ComplexConjugate

/-- Torsion in the form used by `PeriodicLift`. -/
def IsTorsion (z : ℂ) : Prop := ∃ n, 0 < n ∧ z ^ n = 1

/-- A complex number is a root of unity exactly when it has finite multiplicative order. -/
theorem isTorsion_iff (z : ℂ) : IsTorsion z ↔ IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.symm

/-- A product of roots of unity is a root of unity. -/
theorem IsTorsion.mul {z w : ℂ} (hz : IsTorsion z) (hw : IsTorsion w) : IsTorsion (z * w) := by
  rw [isTorsion_iff] at *
  exact hz.mul hw

/-- The inverse of a root of unity is a root of unity. -/
theorem IsTorsion.inv {z : ℂ} (hz : IsTorsion z) : IsTorsion z⁻¹ := by
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, h, inv_one]⟩

/-- A quotient of roots of unity is a root of unity. -/
theorem IsTorsion.div {z w : ℂ} (hz : IsTorsion z) (hw : IsTorsion w) : IsTorsion (z / w) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw.inv

/-- A root of unity is nonzero. -/
theorem IsTorsion.ne_zero {z : ℂ} (hz : IsTorsion z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨n, hn, h⟩ := hz
  rw [zero_pow hn.ne'] at h
  exact zero_ne_one h

/-- A root of unity has unit modulus. -/
theorem IsTorsion.conj_mul_self {z : ℂ} (hz : IsTorsion z) : conj z * z = 1 := by
  obtain ⟨n, hn, h⟩ := hz
  have hn1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  have hnorm : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp hn1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  norm_num

/-- A torsion square root of a torsion value. -/
theorem exists_torsion_sq {c : ℂ} (hc : IsTorsion c) : ∃ s : ℂ, IsTorsion s ∧ s * s = c := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
  obtain ⟨n, hn, h⟩ := hc
  refine ⟨s, ⟨2 * n, by omega, ?_⟩, by rw [← hs, sq]⟩
  rw [pow_mul, hs, h]

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- The chosen square roots of the diagonal of the core. -/
noncomputable def liftDiagRoot (L : OrdinaryLift D) (a : Fin L.order) : ℂ :=
  Classical.choose (exists_torsion_sq (L.core_torsion a a))

/-- Each diagonal root of the lift is a root of unity. -/
theorem liftDiagRoot_torsion (L : OrdinaryLift D) (a : Fin L.order) :
    IsTorsion (liftDiagRoot L a) :=
  (Classical.choose_spec (exists_torsion_sq (L.core_torsion a a))).1

/-- Each diagonal root squares to the diagonal core entry. -/
theorem liftDiagRoot_sq (L : OrdinaryLift D) (a : Fin L.order) :
    liftDiagRoot L a * liftDiagRoot L a = L.core a a :=
  (Classical.choose_spec (exists_torsion_sq (L.core_torsion a a))).2

/-- Each diagonal root is nonzero. -/
theorem liftDiagRoot_ne_zero (L : OrdinaryLift D) (a : Fin L.order) :
    liftDiagRoot L a ≠ 0 :=
  (liftDiagRoot_torsion L a).ne_zero

/-- **Diagonal normalization** (Lemma 6.7 opening). The same matrix as an
ordinary lift with the same classes, sizes and scalar, whose core has
diagonal one. -/
noncomputable def normalizeLift (L : OrdinaryLift D) : OrdinaryLift D where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.rowClass
  colClass := L.colClass
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  row_card := L.row_card
  col_card := L.col_card
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  rowPhase x := L.rowPhase x * liftDiagRoot L (L.rowClass x)
  colPhase y := L.colPhase y * liftDiagRoot L (L.colClass y)
  core := Matrix.of fun a b => L.core a b / (liftDiagRoot L a * liftDiagRoot L b)
  rowPhase_torsion x := IsTorsion.mul (L.rowPhase_torsion x) (liftDiagRoot_torsion L _)
  colPhase_torsion y := IsTorsion.mul (L.colPhase_torsion y) (liftDiagRoot_torsion L _)
  core_torsion a b :=
    IsTorsion.div (L.core_torsion a b)
      (IsTorsion.mul (liftDiagRoot_torsion L a) (liftDiagRoot_torsion L b))
  hadamard := by
    ext a a'
    have h := congrFun (congrFun L.hadamard a) a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at h ⊢
    have hs : ∀ b, conj (liftDiagRoot L b) * liftDiagRoot L b = 1 :=
      fun b => (liftDiagRoot_torsion L b).conj_mul_self
    have hne := liftDiagRoot_ne_zero L
    have hterm : ∀ b, L.core a b / (liftDiagRoot L a * liftDiagRoot L b) *
        star (L.core a' b / (liftDiagRoot L a' * liftDiagRoot L b)) =
        ((liftDiagRoot L a)⁻¹ * (conj (liftDiagRoot L a'))⁻¹) *
          (L.core a b * star (L.core a' b)) := by
      intro b
      have hb : conj (liftDiagRoot L b) = (liftDiagRoot L b)⁻¹ := eq_inv_of_mul_eq_one_left (hs b)
      have hb0 := hne b
      have ha0 := hne a
      have ha'0 : conj (liftDiagRoot L a') ≠ 0 := by
        rw [map_ne_zero]; exact hne a'
      change L.core a b / (liftDiagRoot L a * liftDiagRoot L b) *
        conj (L.core a' b / (liftDiagRoot L a' * liftDiagRoot L b)) =
        ((liftDiagRoot L a)⁻¹ * (conj (liftDiagRoot L a'))⁻¹) *
          (L.core a b * conj (L.core a' b))
      rw [map_div₀, map_mul, hb]
      field_simp
    rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum, h]
    split_ifs with hab
    · subst hab
      have := hs a
      have ha0 := hne a
      have hc0 : conj (liftDiagRoot L a) ≠ 0 := by rw [map_ne_zero]; exact ha0
      field_simp
      linear_combination (-(L.order : ℂ)) * this
    · simp
  entry x y := by
    rw [L.entry x y]
    have h1 := liftDiagRoot_ne_zero L (L.rowClass x)
    have h2 := liftDiagRoot_ne_zero L (L.colClass y)
    simp only [Matrix.of_apply]
    field_simp
  class_eq := L.class_eq
  phase_eq := by
    funext x
    rw [L.phase_eq, L.class_eq]
  core_symmetric := by
    ext a b
    have h := congrFun (congrFun L.core_symmetric a) b
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h ⊢
    rw [h, mul_comm (liftDiagRoot L b)]

/-- The normalized lift has unit core diagonal. -/
theorem normalizeLift_core_diag (L : OrdinaryLift D) (a : Fin (normalizeLift L).order) :
    (normalizeLift L).core a a = 1 := by
  have hsq : liftDiagRoot L a * liftDiagRoot L a = L.core a a := liftDiagRoot_sq L a
  have hne : L.core a a ≠ 0 := IsTorsion.ne_zero (L.core_torsion a a)
  change L.core a a / (liftDiagRoot L a * liftDiagRoot L a) = 1
  rw [hsq]
  exact div_self hne

/-- Normalization keeps the scale. -/
theorem normalizeLift_scale (L : OrdinaryLift D) : (normalizeLift L).scale = L.scale := rfl

end SymPlGH.Hardness.Ordinary
