module

public import SymPlGH.Evaluation.Odd.Codes.CutHostChartOfCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMats
public import SymPlGH.Util.SharedFacts

/-!
# The matching cut read in the wire algebra `Wᵛ W` through the passage of the points (Section 15)

Section 15.

The wire algebra `E = Wᵛ W`, read with points `T` beside its coordinates `Y × Y`, carries the product of its reading:
the contraction of the middle pair by the coordinate pairing (`wireMulCore`) after the multiplication map of the
points, which carries the points of the second factor past the word of the first (`jt`). Its cut in the middle at the
point `t₀` is the range of the right action of `t₀` through the passage `P` of the points past `Wᵛ`, beside `W`
(`cutWireF_range`); its isometry `F` has the columns `(z, t₀)` of `Pᴴ` beside the coordinates of `W` (`cutWireF`).
When `P` is magic and the passage `Q` past `W` is its mate, `F` carries the product of `C = Matrix ι ι` to the product
of the wire algebra (`cutWire_mul`), so the cut reads it as `mulC` (`cutWire_read_mul`), and the unit of the wire
algebra, the coordinate copairing beside the unit of the points, as `unitC` (`cutWire_read_unit`). With the grade
projections and the super flip of `C` carried by `F` this gives the chart of the matching cut from a chart of a host
into the wire algebra with range the cut (`CutHostChart.ofCutWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {A : SuperCutAlgebra} {T Y : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]

variable (Y) in
/-- **The product of the wire algebra `Wᵛ W` on its coordinates**: the middle pair contracted by the coordinate
pairing. -/
def wireMulCore : Matrix (Y × Y) ((Y × Y) × (Y × Y)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 then 1 else 0

/-- Indicators are real. -/
alias star_indicator := SymPlGH.Shared.star_ite_one_zero

/-- The adjoint of a matrix beside the points, adjoint. -/
theorem one_kron_adj_adj {U₁ U₂ : Type} (A : Matrix U₁ U₂ ℂ) :
    ((1 : Matrix T T ℂ) ⊗ₖ Aᴴ)ᴴ = (1 : Matrix T T ℂ) ⊗ₖ A := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]

/-- **The isometry of the cut of the wire algebra in the middle at the point `t₀`**: the columns `(z, t₀)` of `Pᴴ`
beside the coordinates of `W`, on the coordinates `ι ≃ Y` of the cut. -/
def cutWireF (P : Matrix (Y × T) (T × Y) ℂ) (t₀ : T) (e : A.ι ≃ Y) : Matrix (T × (Y × Y)) (A.ι × A.ι) ℂ :=
  Matrix.of fun x ij => star (P (e ij.1, t₀) (x.1, x.2.1)) * if x.2.2 = e ij.2 then 1 else 0

/-- The entry of the wire chart of the matching cut at `((a, (y, w)), (i, j))` is `star (P (e i,
    t₀) (a, y))` when `w = e j`, and `0` otherwise. -/
theorem cutWireF_apply (P : Matrix (Y × T) (T × Y) ℂ) (t₀ : T) (e : A.ι ≃ Y) (a : T) (y w : Y) (i j : A.ι) :
    cutWireF P t₀ e (a, (y, w)) (i, j) = star (P (e i, t₀) (a, y)) * if w = e j then 1 else 0 := rfl

/-- The rows of a coisometry are orthonormal, entrywise. -/
theorem coiso_rows_apply {P : Matrix (Y × T) (T × Y) ℂ} (hP : P * Pᴴ = 1) (u v : Y × T) :
    ∑ a, ∑ y, P u (a, y) * star (P v (a, y)) = if u = v then 1 else 0 := by
  have h := congrFun (congrFun hP u) v
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  simpa only [Matrix.conjTranspose_apply, Matrix.one_apply] using h

/-- **The cut wire is an isometry.** -/
theorem cutWireF_iso {P : Matrix (Y × T) (T × Y) ℂ} (hP : P * Pᴴ = 1) (t₀ : T) (e : A.ι ≃ Y) :
    (cutWireF P t₀ e)ᴴ * cutWireF P t₀ e = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h := coiso_rows_apply hP (e i, t₀) (e k, t₀)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, cutWireF_apply, star_mul',
    star_star, star_indicator]
  have e1 : ∀ a y, ∑ w : Y, P (e i, t₀) (a, y) * (if w = e j then 1 else 0) *
      (star (P (e k, t₀) (a, y)) * if w = e l then 1 else 0) =
      P (e i, t₀) (a, y) * star (P (e k, t₀) (a, y)) * if j = l then 1 else 0 := by
    intro a y
    rw [Finset.sum_eq_single (e j)]
    · by_cases hjl : j = l
      · subst hjl; simp
      · simp [hjl, e.injective.ne hjl]
    · intro w _ hw; simp [hw]
    · simp
  simp only [e1, ← Finset.sum_mul, h, Matrix.one_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- **The range of the cut wire** is the right action of the point `t₀` through the passage past `Wᵛ`, beside `W`:
the middle cut at `t₀`. -/
theorem cutWireF_range {P : Matrix (Y × T) (T × Y) ℂ} (hP : P * Pᴴ = 1) (hP' : Pᴴ * P = 1) (t₀ : T)
    (e : A.ι ≃ Y) :
    cutWireF P t₀ e * (cutWireF P t₀ e)ᴴ =
      rtensorMat (passRightAct (copyReg T) (unitaryPass P hP hP') (Pi.single t₀ 1)) Y := by
  ext ⟨a, y, w⟩ ⟨a', y', w'⟩
  rw [rtensorMat, Matrix.of_apply, passRightAct_copy_single_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, cutWireF_apply, star_mul',
    star_star, star_indicator, unitaryPass, Matrix.one_apply]
  have e1 : ∀ i : A.ι, ∑ j : A.ι, (star (P (e i, t₀) (a, y)) * if w = e j then 1 else 0) *
      (P (e i, t₀) (a', y') * if w' = e j then 1 else 0) =
      star (P (e i, t₀) (a, y)) * P (e i, t₀) (a', y') * if w = w' then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single (e.symm w)]
    · by_cases hw : w = w'
      · subst hw; simp
      · simp [hw, Ne.symm hw]
    · intro j _ hj
      have : ¬ w = e j := fun h => hj (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · simp
  simp only [e1, ← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  exact e.sum_comp (fun z => star (P (z, t₀) (a, y)) * P (z, t₀) (a', y'))

/-- **The product of the wire algebra after the multiplication map of the points**, entrywise: the point of the
second factor carried past the first factor, whose `W` is contracted with the `Wᵛ` of the second. -/
theorem wireMul_jt_apply (R : RefPassage T (Y × Y) ℂ) (a : T) (y w : Y) (a₁ : T) (x₁ : Y × Y) (t : T)
    (y₂ w₂ : Y) :
    (((1 : Matrix T T ℂ) ⊗ₖ wireMulCore Y) * jt (copyReg T) R (Y × Y)) (a, (y, w)) ((a₁, x₁), (t, (y₂, w₂))) =
      passRightAct (copyReg T) R (Pi.single t 1) (a, (y, y₂)) (a₁, x₁) * if w₂ = w then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (y, y₂), Fintype.sum_prod_type, Finset.sum_eq_single y₂,
      Finset.sum_eq_single w]
    · by_cases h : w₂ = w
      · subst h; simp [wireMulCore, jt]
      · simp [wireMulCore, jt, h, Ne.symm h]
    · intro w' _ hw'
      simp [wireMulCore, hw']
    · simp
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun w' _ => ?_
      simp [wireMulCore, Ne.symm hy']
    · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun x' _ => ?_
      obtain ⟨y1, w1⟩ := x
      obtain ⟨y2', w2'⟩ := x'
      simp only [kroneckerMap_apply, wireMulCore, jt, Matrix.of_apply, Matrix.one_apply_eq, one_mul]
      by_cases h1 : y = y1 ∧ w1 = y2' ∧ w2' = w
      · by_cases h2 : (y2', w2') = (y₂, w₂)
        · exact absurd (Prod.ext_iff.mpr ⟨h1.1.symm, h1.2.1.trans (Prod.mk.inj h2).1⟩) hx
        · simp [h2]
      · simp [h1]
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [kroneckerMap_apply, Ne.symm ha']
  · simp

/-- The blocks of a magic passage are hermitian, entrywise. -/
theorem magic_star_apply {P : Matrix (Y × T) (T × Y) ℂ} (hm : CheckerboardBlockProjections P) (y z : Y) (a x : T) :
    star (P (y, a) (x, z)) = P (z, a) (x, y) := by
  have h := congrFun (congrFun (hm.hermitian a x) z) y
  simpa only [Matrix.conjTranspose_apply, passageBlock] using h

/-- The blocks of a magic passage with a common input are orthogonal projections, entrywise. -/
theorem magic_column_mul_apply {P : Matrix (Y × T) (T × Y) ℂ} (hm : CheckerboardBlockProjections P) (x a c : T)
    (y z : Y) : ∑ y₁, P (y, a) (x, y₁) * P (y₁, c) (x, z) = if a = c then P (y, a) (x, z) else 0 := by
  have h := congrFun (congrFun (hm.columnProduct x a c) y) z
  rw [Matrix.mul_apply] at h
  simp only [passageBlock] at h
  rw [h]
  split_ifs <;> rfl

/-- The blocks of a magic passage with a common output sum to the identity, entrywise. -/
theorem magic_rowSum_apply {P : Matrix (Y × T) (T × Y) ℂ} (hm : CheckerboardBlockProjections P) (a : T) (y z : Y) :
    ∑ x, P (y, a) (x, z) = if y = z then 1 else 0 := by
  have h := congrFun (congrFun (hm.rowSum a) y) z
  simp only [Matrix.sum_apply, passageBlock] at h
  rw [h, Matrix.one_apply]

/-- A triple finite sum may be rotated. -/
theorem sum_three_rotate {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- A quadruple finite sum may be regrouped by swapping the two pairs. -/
theorem sum_four_swap_pairs {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {P Q : Matrix (Y × T) (T × Y) ℂ} {R : Matrix ((Y × Y) × T) (T × (Y × Y)) ℂ}

/-- **The right action of a point through the passage past `Wᵛ W` on the cut**, against the cut wire: the point of the
second factor reaches the cut at `t₀` exactly through the block of `Wᵛ` from `t₀`. -/
theorem cutWire_rightAct (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P)
    (hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y)) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
    (hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀))
    (t₀ t a : T) (y y₂ z z' : Y) :
    ∑ a₁, ∑ y₁, passRightAct (copyReg T) (unitaryPass R hR hR') (Pi.single t 1) (a, (y, y₂)) (a₁, (y₁, z')) *
      star (P (z, t₀) (a₁, y₁)) = star (P (z, t₀) (a, y)) * P (z', t₀) (t, y₂) := by
  have inner : ∀ x : Y × Y, ∑ a₁, ∑ y₁, R (x, t) (a₁, (y₁, z')) * star (P (z, t₀) (a₁, y₁)) =
      if x.1 = z then Q (x.2, t) (t₀, z') else 0 := by
    rintro ⟨y', w'⟩
    have e1 : ∀ a₁ y₁ b, P (y', b) (a₁, y₁) * Q (w', t) (b, z') * star (P (z, t₀) (a₁, y₁)) =
        Q (w', t) (b, z') * (P (y', b) (a₁, y₁) * star (P (z, t₀) (a₁, y₁))) := fun _ _ _ => by ring
    simp only [hcab, Finset.sum_mul, e1]
    rw [sum_three_rotate]
    simp only [← Finset.mul_sum, coiso_rows_apply hP]
    rw [Finset.sum_eq_single t₀]
    · by_cases hy : y' = z <;> simp [hy]
    · intro b _ hb; simp [hb]
    · simp
  have step : ∑ a₁, ∑ y₁, passRightAct (copyReg T) (unitaryPass R hR hR') (Pi.single t 1) (a, (y, y₂))
      (a₁, (y₁, z')) * star (P (z, t₀) (a₁, y₁)) =
      ∑ w', star (R ((z, w'), t) (a, (y, y₂))) * Q (w', t) (t₀, z') := by
    simp only [passRightAct_copy_single_apply, unitaryPass, Matrix.conjTranspose_apply, Finset.sum_mul]
    have e2 : ∀ a₁ y₁ (x : Y × Y), star (R (x, t) (a, (y, y₂))) * R (x, t) (a₁, (y₁, z')) *
        star (P (z, t₀) (a₁, y₁)) =
        star (R (x, t) (a, (y, y₂))) * (R (x, t) (a₁, (y₁, z')) * star (P (z, t₀) (a₁, y₁))) :=
      fun _ _ _ => by ring
    simp only [e2]
    rw [sum_three_rotate]
    simp only [← Finset.mul_sum, inner, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y' _ hy; simp [hy]
    · simp
  rw [step]
  simp only [hcab, star_sum, star_mul', Finset.sum_mul]
  first | rw [Finset.sum_comm] | (dsimp only; rw [Finset.sum_comm])
  have e3 : ∀ b w', star (P (z, b) (a, y)) * star (Q (w', t) (b, y₂)) * Q (w', t) (t₀, z') =
      star (P (z, b) (a, y)) * (P (z', t₀) (t, w') * P (w', b) (t, y₂)) := by
    intro b w'
    rw [← hmate, ← hmate, magic_star_apply hm y₂ w' b t]
    ring
  simp only [e3, ← Finset.mul_sum, magic_column_mul_apply hm]
  rw [Finset.sum_eq_single t₀]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The entry of the wire chart times the coordinate multiplication at `((a, (y, w)), ((i, j), (k,
    l)))` is `star (P (e i, t₀) (a, y))` when `w = e l` and `j = k`, and `0` otherwise. -/
theorem cutWireF_mulC_apply (P : Matrix (Y × T) (T × Y) ℂ) (t₀ : T) (e : A.ι ≃ Y) (a : T) (y w : Y)
    (i j k l : A.ι) : (cutWireF P t₀ e * mulC A) (a, (y, w)) ((i, j), (k, l)) =
      star (P (e i, t₀) (a, y)) * ((if w = e l then 1 else 0) * if j = k then 1 else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i, Finset.sum_eq_single l]
  · by_cases hjk : j = k <;> simp [mulC, cutWireF_apply, hjk]
  · intro l' _ hl; simp [mulC, Ne.symm hl]
  · simp
  · intro i' _ hi; refine Finset.sum_eq_zero fun l' _ => ?_; simp [mulC, hi]
  · simp

/-- **The cut wire carries the product of `C` to the product of the wire algebra** (Section 15): for a
magic passage `P` past `Wᵛ`, its mate `Q` past `W` and the passage `R` past `Wᵛ W` their cable. -/
theorem cutWire_mul (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P)
    (hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y)) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
    (hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀))
    (t₀ : T) (e : A.ι ≃ Y) :
    ((1 : Matrix T T ℂ) ⊗ₖ wireMulCore Y) * jt (copyReg T) (unitaryPass R hR hR') (Y × Y) *
        (cutWireF P t₀ e ⊗ₖ cutWireF P t₀ e) = cutWireF P t₀ e * mulC A := by
  ext ⟨a, y, w⟩ ⟨⟨i, j⟩, ⟨k, l⟩⟩
  rw [cutWireF_mulC_apply]
  calc _ = ∑ a₁, ∑ y₁, ∑ t, ∑ y₂, passRightAct (copyReg T) (unitaryPass R hR hR') (Pi.single t 1) (a, (y, y₂))
          (a₁, (y₁, e j)) * star (P (e i, t₀) (a₁, y₁)) *
          (star (P (e k, t₀) (t, y₂)) * if w = e l then 1 else 0) := by
        rw [Matrix.mul_apply]
        simp only [Fintype.sum_prod_type, kroneckerMap_apply, wireMul_jt_apply, cutWireF_apply]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single (e j)]
        · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single w]
          · simp only [↓reduceIte, mul_one]
            ring
          · intro w₂ _ hw; simp [hw]
          · simp
        · intro w₁ _ hw; simp [hw]
        · simp
    _ = ∑ t, ∑ y₂, (∑ a₁, ∑ y₁, passRightAct (copyReg T) (unitaryPass R hR hR') (Pi.single t 1) (a, (y, y₂))
          (a₁, (y₁, e j)) * star (P (e i, t₀) (a₁, y₁))) *
          (star (P (e k, t₀) (t, y₂)) * if w = e l then 1 else 0) := by
        simp only [Finset.sum_mul]
        rw [sum_four_swap_pairs]
    _ = star (P (e i, t₀) (a, y)) * (if w = e l then 1 else 0) *
          ∑ t, ∑ y₂, P (e j, t₀) (t, y₂) * P (y₂, t₀) (t, e k) := by
        have hr := cutWire_rightAct hP hm hmate hR hR' hcab t₀
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [hr t a y y₂ (e i) (e j), magic_star_apply hm (e k) y₂ t₀ t]
        ring
    _ = _ := by
        simp only [magic_block_mul_apply hm, ↓reduceIte, magic_rowSum_apply hm, e.injective.eq_iff]
        ring

/-- **The cut of the wire algebra reads its product as the product of `C`.** -/
theorem cutWire_read_mul (hP : P * Pᴴ = 1) (hm : CheckerboardBlockProjections P)
    (hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y)) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
    (hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀))
    (t₀ : T) (e : A.ι ≃ Y) :
    (cutWireF P t₀ e)ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ wireMulCore Y) * jt (copyReg T) (unitaryPass R hR hR') (Y × Y)) *
        (cutWireF P t₀ e ⊗ₖ cutWireF P t₀ e) = mulC A := by
  rw [Matrix.mul_assoc, cutWire_mul hP hm hmate hR hR' hcab t₀ e, ← Matrix.mul_assoc, cutWireF_iso hP t₀ e,
    Matrix.one_mul]

/-- **The cut of the wire algebra reads its unit as the unit of `C`**: the unit of the wire algebra is the coordinate
copairing beside the unit of the points. -/
theorem cutWire_read_unit (hm : CheckerboardBlockProjections P) (t₀ : T) (e : A.ι ≃ Y) :
    (cutWireF P t₀ e)ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ)) *
        BundleCodeReads.colA T) = unitC A := by
  ext ⟨i, l⟩ ⟨⟩
  have h1 : ∀ (a : T) (y w : Y), (((1 : Matrix T T ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ)) *
      BundleCodeReads.colA T) (a, (y, w)) () = if y = w then 1 else 0 := by
    intro a y w
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [NativeOwner.copairingColumn, Matrix.one_apply, BundleCodeReads.colA]
    · intro a' _ ha; simp [Ne.symm ha]
    · simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, cutWireF_apply, star_mul',
    star_star, star_indicator, h1]
  have h2 : ∀ (a : T) (y : Y), ∑ w : Y, P (e i, t₀) (a, y) * (if w = e l then 1 else 0) *
      (if y = w then 1 else 0) = if y = e l then P (e i, t₀) (a, y) else 0 := by
    intro a y
    rw [Finset.sum_eq_single (e l)]
    · by_cases hy : y = e l <;> simp [hy]
    · intro w _ hw; simp [hw]
    · simp
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, magic_rowSum_apply hm, unitC, Matrix.of_apply,
    e.injective.eq_iff]

section Carried

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **The grade projections of a wire algebra on a cut**: those of `C` carried by the isometry of the cut. -/
def cutGradeProj (F : Matrix M (A.ι × A.ι) ℂ) (g : A.G) : Matrix M M ℂ := F * flatMat A (A.gradeProj g) * Fᴴ

/-- **The super flip of a wire algebra on a cut**: that of `C` carried by the isometry of the cut. -/
def cutFlip (F : Matrix M (A.ι × A.ι) ℂ) : Matrix (M × M) (M × M) ℂ := (F ⊗ₖ F) * flipC A * (F ⊗ₖ F)ᴴ

/-- For an isometry `F`, the compressed cut grade projection is the flattened grade projection. -/
theorem cut_read_proj {F : Matrix M (A.ι × A.ι) ℂ} (hF : Fᴴ * F = 1) (g : A.G) :
    Fᴴ * cutGradeProj F g * F = flatMat A (A.gradeProj g) := by
  unfold cutGradeProj
  simp only [← Matrix.mul_assoc, hF, Matrix.one_mul]
  rw [Matrix.mul_assoc, hF, Matrix.mul_one]

/-- For an isometry `F`, the compressed cut flip is the coordinate flip. -/
theorem cut_read_flip {F : Matrix M (A.ι × A.ι) ℂ} (hF : Fᴴ * F = 1) :
    (F ⊗ₖ F)ᴴ * cutFlip F * (F ⊗ₖ F) = flipC A := by
  have h2 : (F ⊗ₖ F)ᴴ * (F ⊗ₖ F) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hF, one_kronecker_one]
  unfold cutFlip
  simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [Matrix.mul_assoc, h2, Matrix.mul_one]

end Carried

variable {H : Type} [Fintype H] [DecidableEq H]

/-- **The chart of the matching cut in a host from a chart into the wire algebra `Wᵛ W` with range the middle cut**
(Section 15): `χ = Iᴴ F` for the cut wire `F` at the point `t₀`, a chart `I` of the
host with range `F Fᴴ` carrying the product, the unit (into the cut), the grade projections and the symmetry of the
host to the product of the wire algebra after the multiplication map of the points, its unit, and the grade
projections and super flip of `C` carried by `F`. -/
def CutHostChart.ofCutWire (μ : Matrix H (H × H) ℂ) (η : Matrix H Unit ℂ) (proj : A.G → Matrix H H ℂ)
    (τ : Matrix (H × H) (H × H) ℂ) (I : Matrix (T × (Y × Y)) H ℂ) (hP : P * Pᴴ = 1)
    (hm : CheckerboardBlockProjections P) (hmate : ∀ y a₁ a₀ y', P (y, a₁) (a₀, y') = Q (y', a₀) (a₁, y))
    (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
    (hcab : ∀ y w t a y₀ w₀, R ((y, w), t) (a, (y₀, w₀)) = ∑ b, P (y, b) (a, y₀) * Q (w, t) (b, w₀))
    (t₀ : T) (e : A.ι ≃ Y) (hI : I * Iᴴ = cutWireF P t₀ e * (cutWireF P t₀ e)ᴴ)
    (hmul : ((1 : Matrix T T ℂ) ⊗ₖ wireMulCore Y) * jt (copyReg T) (unitaryPass R hR hR') (Y × Y) * (I ⊗ₖ I) =
      I * μ)
    (hunit : I * η = cutWireF P t₀ e * (cutWireF P t₀ e)ᴴ *
      (((1 : Matrix T T ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ)) * BundleCodeReads.colA T))
    (hproj : ∀ g, cutGradeProj (cutWireF P t₀ e) g * I = I * proj g)
    (hflip : cutFlip (cutWireF P t₀ e) * (I ⊗ₖ I) = (I ⊗ₖ I) * τ) : CutHostChart A H :=
  CutHostChart.ofCut μ η proj τ I (cutWireF P t₀ e)
    (((1 : Matrix T T ℂ) ⊗ₖ wireMulCore Y) * jt (copyReg T) (unitaryPass R hR hR') (Y × Y))
    (((1 : Matrix T T ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix Y Y ℂ)) * BundleCodeReads.colA T)
    (cutGradeProj (cutWireF P t₀ e)) (cutFlip (cutWireF P t₀ e)) (cutWireF_iso hP t₀ e) hI hmul hunit hproj hflip
    (cutWire_read_mul hP hm hmate hR hR' hcab t₀ e) (cutWire_read_unit hm t₀ e)
    (cut_read_proj (cutWireF_iso hP t₀ e)) (cut_read_flip (cutWireF_iso hP t₀ e))

end SymPlGH.Evaluation.Odd.Codes
