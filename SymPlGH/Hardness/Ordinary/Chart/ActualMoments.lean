module

public import SymPlGH.Hardness.Ordinary.DiamondGadget
public import SymPlGH.FiniteType.ReturnOrdinary

/-!
# Actual class binaries: Hadamard core, diagonal and row moments

Lemma 31.1, with
Lemmas 31.2 and 31.3.

* `core_isHadamard`: the core of an ordinary lift is a complex Hadamard
  matrix in the sense of Mathlib.
* `realDiam_eq_realOppositeDiamond`: the class diamond of Lemma 34.1 is the
  opposite diamond `realOppositeDiamond`.
* `ClassActual`: a real class matrix proportional to the class matrix of an
  even actual binary; `ClassActualPump` is a pump with this property.
* `classActual_diag_eq`: the nonzero diagonal entries of a nonnegative class
  actual binary are one number Lemma 31.1.
* `classActual_rowMoments_eq`: the row sums of every positive Hadamard
  power of a nonnegative class actual binary with positive diagonal are
  one number. These row sums are even actual unaries (a parallel power
  capped at one end), so the unary test of Theorem 26.1 applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.TwoSorted SymPlGH
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

/-- **The core is Hadamard**: unimodular entries with orthogonal rows and
columns. -/
theorem core_isHadamard : L.core.IsHadamard := by
  refine ⟨fun c i => ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    have h := core_unimodular (L := L) c i
    exact ⟨h, by rw [mul_comm]; exact h⟩
  · simpa using L.toPeriodicLift.hadamard
  · ext i j
    have h := core_colOrth (L := L) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_fin] at h ⊢
    rw [show (∑ k, star (L.core k i) * L.core k j) = ∑ k, L.core k j * conj (L.core k i) from
      Finset.sum_congr rfl fun k _ => mul_comm _ _]
    have h' := core_colOrth (L := L) j i
    rw [h']
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- The class diamond of Lemma 34.1 is the opposite diamond `realOppositeDiamond`. -/
theorem realDiam_eq_realOppositeDiamond {n : Type} [Fintype n] (H : Matrix n n ℂ)
    (X : Matrix n n ℝ) : realDiam H X = realOppositeDiamond H X := by
  ext i j
  simp only [realDiam, realOppositeDiamond, oppositeDiamond_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]
  congr 2
  simp only [diamW, map_mul, Complex.conj_conj]
  simp only [star_mul, Complex.star_def, Complex.conj_conj]
  ring

/-- **A class actual binary**: a real class matrix that is a nonzero
complex multiple of the class matrix of an even actual binary (Section 6). -/
def ClassActual (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) : Prop :=
  ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
    (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom

/-- A class binary that is actual through the pump is actual. -/
theorem ClassActualPump.classActual {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : ClassActualPump P L X) : ClassActual P L X := h.2

/-- **(Lemma 31.1)** for class actual binaries: the nonzero diagonal entries of a
nonnegative class actual binary are one number. -/
theorem classActual_diag_eq (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b) {a b : Fin L.order} (ha : X a a ≠ 0)
    (hb : X b b ≠ 0) : X a a = X b b := by
  obtain ⟨T, hT, c, hc, hTX⟩ := hX
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hT.1
  have hg := Structure.Rectangular.ordinary_unaryTest P L nh _ (diag_mem_marked hf)
  have hXa : ∀ k, (X k k : ℂ) = c⁻¹ * (P.field.complexEmbedding (u : P.field.K) *
      P.field.complexEmbedding (f ![classRep P L k, classRep P L k])) := by
    intro k
    have := congrFun (congrFun hTX k) k
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
      res] at this
    rw [hfu, map_mul] at this
    rw [this]; field_simp
  have hfa : f ![classRep P L a, classRep P L a] ≠ 0 := by
    intro h0; apply ha; exact_mod_cast (by rw [hXa, h0]; simp : (X a a : ℂ) = 0)
  have hfb : f ![classRep P L b, classRep P L b] ≠ 0 := by
    intro h0; apply hb; exact_mod_cast (by rw [hXa, h0]; simp : (X b b : ℂ) = 0)
  have htor := hg (fun _ => classRep P L a) (fun _ => classRep P L b) hfa hfb
  have hratio : ((X a a / X b b : ℝ) : ℂ) = P.field.complexEmbedding
      (f ![classRep P L a, classRep P L a] / f ![classRep P L b, classRep P L b]) := by
    have hu : P.field.complexEmbedding (u : P.field.K) ≠ 0 :=
      (map_ne_zero _).mpr u.ne_zero
    have hfb' : P.field.complexEmbedding (f ![classRep P L b, classRep P L b]) ≠ 0 :=
      (map_ne_zero _).mpr hfb
    push_cast
    rw [hXa, hXa, map_div₀]
    field_simp
  have hfin : IsOfFinOrder ((X a a / X b b : ℝ) : ℂ) := by
    rw [hratio]; exact P.field.complexEmbedding.toMonoidHom.isOfFinOrder htor
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpos : 0 < X a a / X b b :=
    div_pos (lt_of_le_of_ne (nn a a) (Ne.symm ha)) (lt_of_le_of_ne (nn b b) (Ne.symm hb))
  have hpow' : (X a a / X b b) ^ m = 1 := by exact_mod_cast hpow
  have h1 := (pow_eq_one_iff_of_nonneg hpos.le hm.ne').mp hpow'
  field_simp at h1
  linarith

/-- Two positive reals whose ratio has finite order in `ℂ` are equal. -/
theorem eq_of_isOfFinOrder_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : IsOfFinOrder (((r / s : ℝ)) : ℂ)) : r = s := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hpow' : (r / s) ^ m = 1 := by exact_mod_cast hpow
  have h1 := (pow_eq_one_iff_of_nonneg (div_pos hr hs).le hm.ne').mp hpow'
  field_simp at h1
  linarith

/-- **The row moments of a class actual binary** (Theorem 34.5 and Lemma 31.2): the row sums of the Hadamard
power `X^{∘m}`, `m ≥ 1`, are one number when `X` is nonnegative with positive
diagonal. -/
theorem classActual_rowMoments_eq (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b)
    (hpos : ∀ a, 0 < X a a) (m : ℕ) (hm : 0 < m) (i j : Fin L.order) :
    ∑ b, X i b ^ m = ∑ b, X j b ^ m := by
  obtain ⟨T, hT, c, hc, hTX⟩ := hX
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hT.1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hp := pow_mem_orderedBoundaryGraphValues_two _ hf k
  have hr := reflectBoundaryTensor_actual _ hp
  have hcap := ordinary_capFirst hr
  have hg := Structure.Rectangular.ordinary_unaryTest P L nh _ hcap
  set U : (Fin 1 → Fin q) → P.field.K := fun p => ∑ c', (fun p : Fin 2 → Fin q =>
    (fun x => f x ^ (k + 1)) (p ∘ Fin.rev)) (Fin.cons c' p) with hU
  -- the physical row power sum at a representative
  have hT_res : ∀ x y, P.field.complexEmbedding (T x y) = c * X (L.rowClass x) (L.rowClass y) := by
    intro x y
    rw [eq_res_of_even hT.2.1 hT.2.2 x y]
    have := congrFun (congrFun hTX (L.rowClass x)) (L.rowClass y)
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      using this
  have hUval : ∀ a : Fin L.order, P.field.complexEmbedding (U ![classRep P L a]) *
      P.field.complexEmbedding ((u : P.field.K) ^ (k + 1)) =
      (L.rowSize : ℂ) * c ^ (k + 1) * ((∑ b, X a b ^ (k + 1) : ℝ) : ℂ) := by
    intro a
    have e1 : ∀ c' : Fin q, (Fin.cons c' ![classRep P L a] : Fin 2 → Fin q) ∘ Fin.rev =
        ![classRep P L a, c'] := by
      intro c'; funext t; fin_cases t <;> rfl
    rw [hU]
    simp only [e1, map_sum, map_pow, Finset.sum_mul]
    have e2 : ∀ c' : Fin q, P.field.complexEmbedding (f ![classRep P L a, c']) ^ (k + 1) *
        P.field.complexEmbedding (u : P.field.K) ^ (k + 1) =
        (c * X a (L.rowClass c')) ^ (k + 1) := by
      intro c'
      rw [← mul_pow, ← map_mul, mul_comm, ← hfu, hT_res, classRep_spec]
    simp_rw [e2]
    rw [L.toPeriodicLift.sum_rowClass (fun b => (c * (X a b : ℂ)) ^ (k + 1)), nsmul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hSpos : ∀ a, 0 < ∑ b, X a b ^ (k + 1) := fun a =>
    lt_of_lt_of_le (pow_pos (hpos a) _)
      (Finset.single_le_sum (f := fun b => X a b ^ (k + 1)) (fun b _ => pow_nonneg (nn a b) _)
        (Finset.mem_univ a))
  have hK : (L.rowSize : ℂ) * c ^ (k + 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') (pow_ne_zero _ hc)
  have hu : P.field.complexEmbedding ((u : P.field.K) ^ (k + 1)) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero _ u.ne_zero)
  have hUne : ∀ a, U ![classRep P L a] ≠ 0 := by
    intro a h0
    have := hUval a
    rw [h0, map_zero, zero_mul] at this
    exact mul_ne_zero hK (by exact_mod_cast (hSpos a).ne') this.symm
  have htor := hg ![classRep P L i] ![classRep P L j] (hUne i) (hUne j)
  have hfin := P.field.complexEmbedding.toMonoidHom.isOfFinOrder htor
  have hratio : P.field.complexEmbedding.toMonoidHom (U ![classRep P L i] / U ![classRep P L j]) =
      (((∑ b, X i b ^ (k + 1)) / ∑ b, X j b ^ (k + 1) : ℝ) : ℂ) := by
    change P.field.complexEmbedding _ = _
    rw [map_div₀]
    have hi := hUval i
    have hj := hUval j
    have hSj : ((∑ b, X j b ^ (k + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hSpos j).ne'
    have hUj : P.field.complexEmbedding (U ![classRep P L j]) ≠ 0 := (map_ne_zero _).mpr (hUne j)
    rw [Complex.ofReal_div, div_eq_div_iff hUj hSj]
    apply mul_right_cancel₀ hu
    linear_combination ((∑ b, X j b ^ (k + 1) : ℝ) : ℂ) * hi -
      ((∑ b, X i b ^ (k + 1) : ℝ) : ℂ) * hj
  rw [hratio] at hfin
  exact eq_of_isOfFinOrder_ratio (hSpos i) (hSpos j) hfin

end SymPlGH.Hardness.Ordinary
