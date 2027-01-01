module

public import SymPlGH.Hardness.Ordinary.ResidualSeedGadget
public import SymPlGH.Hardness.Ordinary.ResidualCrossings
public import SymPlGH.Hardness.Ordinary.ResidualNoPumpExact
public import SymPlGH.Hardness.Ordinary.Chart.ChartNested

/-!
# The codes `E` and `O` of a separated chart in the setting of the crossed tests

The data of the generic crossed tests (`OuterSwap`, `ResidualSeedGadget`) at a
separated chart of the selected pump: the equivalence `E` (same outer,
residual and active label: the twins of the pump) and `O` (same outer label).

* `dual_eSetoid`: `O` is the column dual `D(E)` of `E` for the class
  interaction `L.core`.
* `width_eSetoid`, `width_oSetoid`, `eSetoid_le_oSetoid`, `card_eq_width_mul`:
  the classes of `E` have `h` colours, those of `O` have `h s 2^e`, and
  `h · h s 2^e` is the number of colours.
* `exactAdjoinable_eInd`, `exactAdjoinable_oIndR`: the indicators of `E` and
  `O` are exact adjoinable (the twin indicator of the normalised pump and a
  multiple of its diamond); so are the class averages
  (`exactAdjoinable_average_e`, `exactAdjoinable_average_o`) and the scaled
  averages that read the indicators.
* `exactAdjoinable_normalised`: a nonnegative class actual binary divided by
  one of its nonzero entries is exact adjoinable.
* `physOuterAvg_eq_outerSumR`: the outer average of the no-pump test is the
  class sum `outerSumR` of the code `O` at representatives.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace NoPump

/-- The code `E`: same outer, residual and active label. -/
def eSetoid (C : SeparatedChart P L X) : Setoid (Fin L.order) :=
  ⟨fun u v => eKey C u = eKey C v, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

/-- The code `O`: same outer label. -/
def oSetoid (C : SeparatedChart P L X) : Setoid (Fin L.order) :=
  ⟨fun u v => (C.label u).1 = (C.label v).1, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

/-- Two colours are `E`-related exactly when they have the same `E`-key. -/
theorem eSetoid_r (C : SeparatedChart P L X) (u v : Fin L.order) :
    (eSetoid C).r u v ↔ eKey C u = eKey C v := Iff.rfl

/-- Two colours are `O`-related exactly when they have the same outer class. -/
theorem oSetoid_r (C : SeparatedChart P L X) (u v : Fin L.order) :
    (oSetoid C).r u v ↔ (C.label u).1 = (C.label v).1 := Iff.rfl

/-- The column phase of two colours at a row, factored by the label of the row. -/
theorem columnPhase_eq (C : SeparatedChart P L X) (j i a : Fin L.order) :
    diamondColumnPhase L.core j i a =
      (psiPhase C (C.label a).1 j * conj (psiPhase C (C.label a).1 i)) *
        (C.A (C.label a).1 (C.label j).1 (C.label a).2.1 (C.label j).2.1 *
          conj (C.A (C.label a).1 (C.label i).1 (C.label a).2.1 (C.label i).2.1)) *
        xTerm C j i (C.label a).1 (C.label a).2.2.1 *
        (C.U (C.label a).1 (C.label a).2.2.2 (C.label j).1 *
          conj (C.U (C.label a).1 (C.label a).2.2.2 (C.label i).1)) := by
  have t := term_factor C j i (C.label a).1 (C.label a).2.1 (C.label a).2.2.1 (C.label a).2.2.2
  have ha : C.label.symm ((C.label a).1, (C.label a).2.1, (C.label a).2.2.1, (C.label a).2.2.2) = a := by
    simp
  rw [ha] at t
  unfold diamondColumnPhase
  rw [Complex.star_def]
  exact t

/-- The part of the column phase that does not depend on the last label of the row. -/
def phaseHead (C : SeparatedChart P L X) (j i : Fin L.order) (k : Fin C.h) (p : Fin C.s)
    (x : Cube C.e) : ℂ :=
  (psiPhase C k j * conj (psiPhase C k i)) *
    (C.A k (C.label j).1 p (C.label j).2.1 * conj (C.A k (C.label i).1 p (C.label i).2.1)) *
    xTerm C j i k x

/-- The diamond column phase factors through the phase head and the character tables. -/
theorem columnPhase_eq_head (C : SeparatedChart P L X) (j i a : Fin L.order) :
    diamondColumnPhase L.core j i a =
      phaseHead C j i (C.label a).1 (C.label a).2.1 (C.label a).2.2.1 *
        (C.U (C.label a).1 (C.label a).2.2.2 (C.label j).1 *
          conj (C.U (C.label a).1 (C.label a).2.2.2 (C.label i).1)) := by
  rw [columnPhase_eq C]; rfl

/-- Every phase head has unit modulus. -/
theorem normSq_phaseHead (C : SeparatedChart P L X) (j i : Fin L.order) (k : Fin C.h) (p : Fin C.s)
    (x : Cube C.e) : Complex.normSq (phaseHead C j i k p x) = 1 := by
  unfold phaseHead
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_psi_mul, normSq_xTerm, Complex.normSq_mul,
    Complex.normSq_conj, normSq_of_star_mul (C.A_unimodular _ _ _ _),
    normSq_of_star_mul (C.A_unimodular _ _ _ _)]
  norm_num

/-- **`O` is the column dual of `E`** for the class interaction. -/
theorem dual_eSetoid (C : SeparatedChart P L X) :
    hadamardColumnDual L.core core_isHadamard (eSetoid C) = oSetoid C := by
  ext i j
  show (∀ a b, (eSetoid C).r a b → diamondColumnPhase L.core j i a = diamondColumnPhase L.core j i b) ↔
    (C.label i).1 = (C.label j).1
  constructor
  · intro rel
    have hh : 0 < C.h := by have := C.two_le_h; omega
    let k : Fin C.h := ⟨0, hh⟩
    let p : Fin C.s := ⟨0, C.s_pos⟩
    let row : Fin C.h → Fin L.order := fun t => C.label.symm (k, p, 0, t)
    let u : Fin C.h → ℂ := fun t => C.U k t (C.label j).1 * conj (C.U k t (C.label i).1)
    have hrow : ∀ t, diamondColumnPhase L.core j i (row t) = phaseHead C j i k p 0 * u t := by
      intro t
      rw [columnPhase_eq_head C]
      simp [row, u]
    have hF : phaseHead C j i k p 0 ≠ 0 := by
      intro h0
      have := normSq_phaseHead C j i k p 0
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have const : ∀ t, u t = u k := by
      intro t
      have := rel (row t) (row k) (by simp [eSetoid_r, eKey, row])
      rw [hrow, hrow] at this
      exact mul_left_cancel₀ hF this
    have hsum := U_col C k (C.label j).1 (C.label i).1
    by_contra hne
    rw [ite_eq_right (fun h => hne h.symm)] at hsum
    have : ∑ t, u t = (C.h : ℂ) * u k := by
      simp_rw [const]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [u] at this
    rw [hsum] at this
    have hu : u k ≠ 0 := by
      intro h0
      have e1 := U_normSq C k k (C.label j).1
      have e2 := U_normSq C k k (C.label i).1
      have : Complex.normSq (u k) = 1 := by
        simp only [u, Complex.normSq_mul, Complex.normSq_conj, e1, e2, mul_one]
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have hhC : (C.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    exact (mul_ne_zero hhC hu) this.symm
  · intro hij a b hab0
    have hab : eKey C a = eKey C b := hab0
    simp only [eKey, Prod.mk.injEq] at hab
    obtain ⟨hk, hp, hx⟩ := hab
    have one : ∀ (k t : Fin C.h), C.U k t (C.label j).1 * conj (C.U k t (C.label i).1) = 1 := by
      intro k t
      rw [← hij, Complex.mul_conj, U_normSq]
      simp
    rw [columnPhase_eq_head C, columnPhase_eq_head C, one, one, hk, hp, hx]

/-- The `E`-code relation refines the `O`-code relation. -/
theorem eSetoid_le_oSetoid (C : SeparatedChart P L X) : eSetoid C ≤ oSetoid C := by
  intro u v h
  have h' : eKey C u = eKey C v := h
  simp only [eKey, Prod.mk.injEq] at h'
  exact h'.1

/-- The cube of the chart has `2 ^ e` points. -/
theorem card_cube (C : SeparatedChart P L X) : Fintype.card (Cube C.e) = 2 ^ C.e := by
  simp [Cube, ZMod.card]

/-- The classes of `E` have `h` colours. -/
theorem width_eSetoid (C : SeparatedChart P L X) : ClassAverageWidth (eSetoid C) C.h := by
  intro i
  unfold matrixAverageClass
  have e := sum_eFibre C (fun _ => (1 : ℂ)) (eKey C i)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at e
  have hf : (Finset.univ.filter fun c => eKey C c = eKey C i) =
      Finset.univ.filter ((eSetoid C).r i) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eSetoid_r]
    exact eq_comm
  rw [hf] at e
  exact_mod_cast e

/-- The classes of `O` have `h s 2^e` colours. -/
theorem width_oSetoid (C : SeparatedChart P L X) :
    ClassAverageWidth (oSetoid C) (C.h * C.s * 2 ^ C.e) := by
  intro i
  unfold matrixAverageClass
  have e := sum_outer C (C.label i).1 (fun _ => (1 : ℂ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    card_cube, Finset.sum_boole] at e
  have hf : (Finset.univ.filter fun c => (C.label c).1 = (C.label i).1) =
      Finset.univ.filter ((oSetoid C).r i) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, oSetoid_r]
    exact eq_comm
  rw [hf] at e
  have : ((Finset.univ.filter ((oSetoid C).r i)).card : ℂ) = ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) := by
    rw [e]; push_cast; ring
  exact_mod_cast this

/-- The number of colours is `h · (h s 2 ^ e)`. -/
theorem card_eq_width_mul (C : SeparatedChart P L X) :
    C.h * (C.h * C.s * 2 ^ C.e) = Fintype.card (Fin L.order) := by
  rw [Fintype.card_fin, C.order_eq]; ring

/-! ### Exact adjoinable indicators -/

/-- A positive multiple of a real adjoinable class matrix is real adjoinable. -/
theorem realAdjoinable_pos_smul {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M)
    {c : ℝ} (hc : 0 < c) : RealAdjoinable L (fun a b => c * M a b) := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  refine ⟨R, s / c, div_pos hs hc, hR, fun a b => ?_⟩
  rw [read]
  congr 1
  field_simp

/-- **A nonnegative class actual binary divided by a nonzero entry is exact adjoinable.** -/
theorem exactAdjoinable_normalised {Y : Matrix (Fin L.order) (Fin L.order) ℝ} (hY : ClassActual P L Y)
    (nn : ∀ a b, 0 ≤ Y a b) {u v : Fin L.order} (huv : Y u v ≠ 0) :
    ExactAdjoinable L (fun a b => (Y u v)⁻¹ * Y a b) := by
  have hpos : 0 < (Y u v)⁻¹ := inv_pos.mpr (lt_of_le_of_ne (nn u v) (Ne.symm huv))
  refine Chart.exactAdjoinable_of_algebraic (realAdjoinable_pos_smul
    (realAdjoinable_of_classActual hY nn) hpos) fun a b => ?_
  have := Chart.ratio_algebraic hY a b u v huv
  rwa [div_eq_inv_mul] at this

/-- Every entry of the selected pump is at most its scale. -/
theorem pump_le_scale (C : SeparatedChart P L X) (u v : Fin L.order) : X u v ≤ C.scale := by
  rw [C.pump_form u v]
  split_ifs
  · exact mul_le_of_le_one_right C.scale_pos.le
      (Finset.prod_le_one₀ (fun c _ => (pump_factor_mem C u v c).1.le) (fun c _ => (pump_factor_mem C u v c).2))
  · simp [C.scale_pos.le]

/-- Every entry of the selected pump is nonnegative. -/
theorem pump_nonneg (C : SeparatedChart P L X) (u v : Fin L.order) : 0 ≤ X u v := by
  rw [C.pump_form u v]
  split_ifs
  · exact mul_nonneg C.scale_pos.le (pump_prod_pos C u v).le
  · simp

/-- **The indicator of `E` is exact adjoinable**: the twin indicator of the
normalised pump. -/
theorem exactAdjoinable_eInd (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    ExactAdjoinable L (eInd C) := by
  have hA : ClassActual P L X := hX.1.classActual
  have u0 : Fin L.order := C.label.symm (⟨0, by have := C.two_le_h; omega⟩, ⟨0, C.s_pos⟩, 0,
    ⟨0, by have := C.two_le_h; omega⟩)
  have hne : X u0 u0 ≠ 0 := by rw [pump_diag C u0]; exact C.scale_pos.ne'
  have norm := exactAdjoinable_normalised hA (pump_nonneg C) hne
  have tw := norm.twin (fun a b => mul_nonneg (inv_nonneg.mpr (pump_nonneg C u0 u0)) (pump_nonneg C a b))
    (fun a b => by
      rw [pump_diag C u0]
      exact (inv_mul_le_one₀ C.scale_pos).mpr (pump_le_scale C a b))
  refine (congrArg (ExactAdjoinable L) ?_).mpr tw
  funext a b
  unfold eInd
  rw [pump_diag C u0]
  have key : (C.scale)⁻¹ * X a b = 1 ↔ eKey C a = eKey C b := by
    rw [← pump_eq_scale_iff C a b]
    constructor
    · intro h
      have := C.scale_pos
      field_simp at h
      linarith
    · intro h
      rw [h, inv_mul_cancel₀ C.scale_pos.ne']
  by_cases h : eKey C a = eKey C b
  · rw [ite_eq_left h, ite_eq_left (key.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mp h'))]

/-- The real indicator of `O`. -/
def oIndR (C : SeparatedChart P L X) : Matrix (Fin L.order) (Fin L.order) ℝ :=
  fun u v => if (C.label u).1 = (C.label v).1 then 1 else 0

/-- The inverse of a natural number in `Qbar` embeds as the real inverse. -/
theorem qbar_natCast_inv (n : ℕ) :
    SymPlGH.Bridge.qbarComplexEmbedding ((n : Qbar)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [map_inv₀, map_natCast]
  push_cast
  rfl

/-- **The indicator of `O` is exact adjoinable**: a multiple of the diamond of
the indicator of `E`. -/
theorem exactAdjoinable_oIndR (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    ExactAdjoinable L (oIndR C) := by
  have hsym : ∀ a b, eInd C a b = eInd C b a := fun a b => by
    unfold eInd; simp only [eq_comm]
  have d := (exactAdjoinable_eInd hX C).diam hsym
  set c : ℕ := (C.h * C.s * 2 ^ C.e) * C.h ^ 2 with hc
  have hc0 : (c : ℝ) ≠ 0 := by
    have := C.two_le_h; have := C.s_pos
    exact_mod_cast (show c ≠ 0 by positivity)
  have sm := d.smul ((c : Qbar)⁻¹) ((c : ℝ)⁻¹) (by rw [qbar_natCast_inv])
  refine (congrArg (ExactAdjoinable L) ?_).mpr sm
  funext a b
  rw [realDiam_eInd]
  unfold oIndR
  split_ifs
  · rw [show ((C.h * C.s * 2 ^ C.e : ℕ) : ℝ) * ((C.h : ℕ) : ℝ) ^ 2 = (c : ℝ) by rw [hc]; push_cast; ring,
      inv_mul_cancel₀ hc0]
  · simp

/-- The class average of an equivalence of uniform width is the indicator
divided by the width. -/
theorem matrixClassAverage_eq (S : Setoid (Fin L.order)) (w : ℕ) (wS : ClassAverageWidth S w) :
    matrixClassAverage S = fun a b => (w : ℝ)⁻¹ * (if S.r a b then 1 else 0) := by
  funext a b
  unfold matrixClassAverage
  rw [wS a]
  split_ifs <;> simp

/-- At an extremal pump, the class average of the `E`-code relation is exactly adjoinable. -/
theorem exactAdjoinable_average_e (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    ExactAdjoinable L (matrixClassAverage (eSetoid C)) := by
  have sm := (exactAdjoinable_eInd hX C).smul _ _ (qbar_natCast_inv C.h)
  refine (congrArg (ExactAdjoinable L) ?_).mpr sm
  ext a b
  rw [congrFun (congrFun (matrixClassAverage_eq _ _ (width_eSetoid C)) a) b]
  simp only [eInd, eSetoid_r]

/-- At an extremal pump, the class average of the `O`-code relation is exactly adjoinable. -/
theorem exactAdjoinable_average_o (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    ExactAdjoinable L (matrixClassAverage (oSetoid C)) := by
  have sm := (exactAdjoinable_oIndR hX C).smul _ _ (qbar_natCast_inv (C.h * C.s * 2 ^ C.e))
  refine (congrArg (ExactAdjoinable L) ?_).mpr sm
  ext a b
  rw [congrFun (congrFun (matrixClassAverage_eq _ _ (width_oSetoid C)) a) b]
  simp only [oIndR, oSetoid_r]

/-- The scaled average of `E` reads the indicator of `E`. -/
theorem exactAdjoinable_scaled_e (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    ExactAdjoinable L ((C.h : ℝ) • matrixClassAverage (eSetoid C)) := by
  have e : (C.h : ℝ) • matrixClassAverage (eSetoid C) = eInd C := by
    have : (C.h : ℝ) ≠ 0 := by have := C.two_le_h; exact_mod_cast (show C.h ≠ 0 by omega)
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul,
      congrFun (congrFun (matrixClassAverage_eq _ _ (width_eSetoid C)) a) b]
    simp only [eInd, eSetoid_r]
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  rw [e]
  exact exactAdjoinable_eInd hX C

/-- The scaled average of `O` reads the indicator of `O`. -/
theorem exactAdjoinable_scaled_o (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    ExactAdjoinable L (((C.h * C.s * 2 ^ C.e : ℕ) : ℝ) • matrixClassAverage (oSetoid C)) := by
  have e : ((C.h * C.s * 2 ^ C.e : ℕ) : ℝ) • matrixClassAverage (oSetoid C) = oIndR C := by
    have : ((C.h * C.s * 2 ^ C.e : ℕ) : ℝ) ≠ 0 := by
      have := C.two_le_h; have := C.s_pos
      exact_mod_cast (show C.h * C.s * 2 ^ C.e ≠ 0 by positivity)
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul,
      congrFun (congrFun (matrixClassAverage_eq _ _ (width_oSetoid C)) a) b]
    simp only [oIndR, oSetoid_r]
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  rw [e]
  exact exactAdjoinable_oIndR hX C

/-! ### The outer average as a class sum -/

/-- A colour with a given outer label. -/
def outerRep (C : SeparatedChart P L X) (i : Fin C.h) : Fin L.order :=
  C.label.symm (i, ⟨0, C.s_pos⟩, 0, ⟨0, by have := C.two_le_h; omega⟩)

/-- The representative of an outer class lies in that class. -/
theorem label_outerRep (C : SeparatedChart P L X) (i : Fin C.h) : (C.label (outerRep C i)).1 = i := by
  simp [outerRep]

/-- The physical outer average of a matrix is its outer sum at the representatives of the outer
    classes. -/
theorem physOuterAvg_eq_outerSumR (C : SeparatedChart P L X) (Y : Matrix (Fin L.order) (Fin L.order) ℝ)
    (i j : Fin C.h) :
    physOuterAvg C Y i j = outerSumR (oSetoid C) Y (outerRep C i) (outerRep C j) := by
  unfold physOuterAvg outerSumR
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [oSetoid_r, label_outerRep]
  by_cases hu : (C.label u).1 = i <;> by_cases hv : (C.label v).1 = j
  · simp [hu, hv]
  · simp [hu, hv, Ne.symm hv]
  · simp [hu, Ne.symm hu]
  · simp [hu, Ne.symm hu]

end NoPump

end SymPlGH.Hardness.Ordinary
