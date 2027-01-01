module

public import SymPlGH.Hardness.Ordinary.Chart.HiddenGroup
public import SymPlGH.Hardness.Ordinary.Chart.HiddenLaw
public import SymPlGH.Evaluation.Parity.BTwoEntries

@[expose] public section

attribute [local simp] Function.swap

/-!
# The hidden law at the selected pump

Lemma 35.5, with Theorem 34.5.

`hiddenLaw_of`: at a lift with normalized diagonal whose triangle slices
commute (Theorem 33.4), the form of Lemma 32.3 of the
core in the coordinates `(i, p, x, a)` of the chart, together with the block
form of the selected pump and the factor form of the
diagonal blocks (Theorem 34.5), gives `HiddenLaw P L X`. The sign gauge,
the group laws, the character tables and the hidden relabelling are those
of `HiddenGrid.hiddenGroupForm`; the triangle slices of the core are the
unnormalized slices `gridSlice` scaled by `1/√q`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider
open scoped BigOperators Matrix

/-- For a square matrix with `A Aᴴ = c I` and `c ≠ 0`, also `Aᴴ A = c I`. -/
theorem conjTranspose_mul_of_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {c : ℂ} (hc : c ≠ 0) (h : A * Aᴴ = c • 1) : Aᴴ * A = c • 1 := by
  have h1 : A * (c⁻¹ • Aᴴ) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc Aᴴ * A = c • (c⁻¹ • (Aᴴ * A)) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • 1 := by rw [h2]

/-- The regrouping `(i, p, x, a) ↦ (i, (p, x), a)`. -/
def regroup (h s e : ℕ) : Fin h × Fin s × Cube e × Fin h ≃ Fin h × (Fin s × Cube e) × Fin h where
  toFun u := (u.1, (u.2.1, u.2.2.1), u.2.2.2)
  invFun v := (v.1, v.2.1.1, v.2.1.2, v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The hidden relabelling `(i, p, x, a) ↦ (i, p, x, σ_(i,(p,x)) a)`. -/
def hiddenRelabel {h s e : ℕ} (σ : Fin h → Fin s × Cube e → Equiv.Perm (Fin h)) :
    Fin h × Fin s × Cube e × Fin h ≃ Fin h × Fin s × Cube e × Fin h where
  toFun u := (u.1, u.2.1, u.2.2.1, σ u.1 (u.2.1, u.2.2.1) u.2.2.2)
  invFun u := (u.1, u.2.1, u.2.2.1, (σ u.1 (u.2.1, u.2.2.1)).symm u.2.2.2)
  left_inv u := by simp
  right_inv u := by simp

/-- Commutation is preserved by reindexing and scaling. -/
theorem commute_submatrix_smul {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (eq : m ≃ n) (κ : ℂ) {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (κ • A.submatrix eq eq) (κ • B.submatrix eq eq) := by
  apply Commute.smul_left
  apply Commute.smul_right
  change A.submatrix eq eq * B.submatrix eq eq = B.submatrix eq eq * A.submatrix eq eq
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h.eq]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **(for Lemma 35.5)** at the selected pump: the hidden law, with the sizes, the
middle matrices and the non-hidden coordinates of the label passed through. -/
def hiddenLawOf (hdiag : ∀ a, L.core a a = 1)
    (comm : ∀ c d, Commute ((triangleDataOfLift L hdiag).U c) ((triangleDataOfLift L hdiag).U d))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h s e : ℕ) (two_le_h : 2 ≤ h) (one_le_e : 1 ≤ e) (s_pos : 0 < s)
    (order_eq : L.order = h * h * s * 2 ^ e)
    (label : Fin L.order ≃ Fin h × Fin s × Cube e × Fin h)
    (ρ : Fin h → Fin e → ℝ) (ρ_pos : ∀ i c, 0 < ρ i c) (ρ_lt_one : ∀ i c, ρ i c < 1)
    (scale : ℝ) (scale_pos : 0 < scale)
    (pump_form : ∀ u v, X u v = scale *
      (if (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 then
        ∏ c, (if (label u).2.2.1 c = (label v).2.2.1 c then 1 else ρ (label u).1 c) else 0))
    (C : Fin h → Fin h → Matrix (Fin s × Cube e) (Fin s × Cube e) ℂ)
    (C_unimodular : ∀ i j X Y, star (C i j X Y) * C i j X Y = 1)
    (C_hadamard : ∀ i j, C i j * (C i j)ᴴ = ((s * 2 ^ e : ℕ) : ℂ) • 1)
    (C_transpose : ∀ i j, C j i = (C i j)ᵀ)
    (u : Fin h → Fin s × Cube e → Matrix (Fin h) (Fin h) ℂ) (a0 : Fin h)
    (u_unit : ∀ i X a j, star (u i X a j) * u i X a j = 1)
    (u_row : ∀ i X j, u i X a0 j = 1)
    (u_orth : ∀ i X, u i X * (u i X)ᴴ = (h : ℂ) • 1)
    (form : ∀ v w, L.core v w =
      C (label v).1 (label w).1 ((label v).2.1, (label v).2.2.1) ((label w).2.1, (label w).2.2.1) *
        u (label v).1 ((label v).2.1, (label v).2.2.1) (label v).2.2.2 (label w).1 *
        u (label w).1 ((label w).2.1, (label w).2.2.1) (label w).2.2.2 (label v).1)
    (αw βw : Fin h → Fin s × Cube e → ℂ) (Aw : Fin h → Matrix (Fin s) (Fin s) ℂ)
    (Bw : Fin h → Matrix (Cube e) (Cube e) ℂ)
    (αw_unimodular : ∀ i X, star (αw i X) * αw i X = 1)
    (βw_unimodular : ∀ i X, star (βw i X) * βw i X = 1)
    (Aw_unimodular : ∀ i p r, star (Aw i p r) * Aw i p r = 1)
    (Bw_unimodular : ∀ i x y, star (Bw i x y) * Bw i x y = 1)
    (Bw_graded : ∀ i, IsGraded (Bw i))
    (diag_factor : ∀ i X Y, C i i X Y = αw i X * βw i Y * Aw i X.1 Y.1 * Bw i X.2 Y.2) :
    HiddenLaw P L X := by
  classical
  let e0 : Fin L.order ≃ Fin h × (Fin s × Cube e) × Fin h := label.trans (regroup h s e)
  have hMne : Nonempty (Fin s × Cube e) := ⟨(⟨0, s_pos⟩, 0)⟩
  have hN : ((s * 2 ^ e : ℕ) : ℂ) = (Fintype.card (Fin s × Cube e) : ℂ) := by
    simp [Cube, Fintype.card_prod, ZMod.card]
  -- the grid
  let G : HiddenGrid h (Fin s × Cube e) :=
    { H := fun A B => L.core (e0.symm A) (e0.symm B)
      C := C
      u := u
      a0 := a0
      form := fun i X a j Y b => by
        have := form (e0.symm (i, X, a)) (e0.symm (j, Y, b))
        simpa [e0, regroup] using this
      diag := fun v => hdiag _
      C_unit := C_unimodular
      C_colOrth := fun i X Y => by
        have hc : ((s * 2 ^ e : ℕ) : ℂ) ≠ 0 := by
          have : 0 < s * 2 ^ e := Nat.mul_pos s_pos (Nat.two_pow_pos e)
          exact_mod_cast this.ne'
        have h2 := conjTranspose_mul_of_mul_conjTranspose hc (C_hadamard i i)
        have := congrFun (congrFun h2 X) Y
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul] at this
        rw [this, hN]
        split_ifs <;> simp
      u_unit := u_unit
      u_row := u_row
      u_orth := u_orth }
  -- the triangle slices of the grid
  let D := triangleDataOfLift L hdiag
  have hslice : ∀ c, gridSlice G.H c = D.scale • (D.U (e0.symm c)).submatrix e0.symm e0.symm := by
    intro c
    ext A B
    simp only [gridSlice, Matrix.smul_apply, Matrix.submatrix_apply, TriangleData.U,
      triangleSlice, smul_eq_mul]
    have hs := D.scale_ne_zero
    change _ = D.scale * (D.scale⁻¹ * star (D.H _ _) * star (D.H _ _) * D.H _ _)
    field_simp
    rfl
  have gcomm : ∀ c d, Commute (gridSlice G.H c) (gridSlice G.H d) := by
    intro c d
    rw [hslice, hslice]
    exact commute_submatrix_smul e0.symm D.scale (comm _ _)
  have gunit : ∀ c, ∃ κ : ℂ, κ ≠ 0 ∧ gridSlice G.H c * (gridSlice G.H c)ᴴ = κ • 1 := by
    intro c
    refine ⟨D.scale * star D.scale, mul_ne_zero D.scale_ne_zero (star_ne_zero.mpr D.scale_ne_zero), ?_⟩
    rw [hslice, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, D.U_mul_conjTranspose,
      Matrix.submatrix_one_equiv, smul_smul]
  let F := Classical.choice (G.hiddenGroupForm gcomm gunit)
  -- the relabelled chart
  let label' := label.trans (hiddenRelabel F.σ)
  have l1 : ∀ v, (label' v).1 = (label v).1 := fun v => rfl
  have l2 : ∀ v, (label' v).2.1 = (label v).2.1 := fun v => rfl
  have l3 : ∀ v, (label' v).2.2.1 = (label v).2.2.1 := fun v => rfl
  have l4 : ∀ v, (label' v).2.2.2 =
      F.σ (label v).1 ((label v).2.1, (label v).2.2.1) (label v).2.2.2 := fun v => rfl
  exact
    { h := h, s := s, e := e, two_le_h := two_le_h, one_le_e := one_le_e, s_pos := s_pos,
        order_eq := order_eq, label := label', ρ := ρ, ρ_pos := ρ_pos, ρ_lt_one := ρ_lt_one,
        scale := scale, scale_pos := scale_pos,
        pump_form := fun v w => by rw [pump_form, l1, l1, l2, l2, l3, l3],
        gauge := fun v => G.gauge (e0 v),
        gauge_sign := fun v => G.gauge_sign (e0 v),
        C := C, C_unimodular := C_unimodular, C_hadamard := C_hadamard,
        C_transpose := C_transpose,
        mul := F.mul, mul_assoc := F.mul_assoc, mul_comm := F.mul_comm, mul_one := F.mul_one,
        mul_inv := F.mul_inv, mul_inv_compat := F.mul_inv_compat,
        U := F.U, U_one := F.U_one, U_mul := F.U_mul, U_orth := F.U_orth,
        hidden := fun v w => by
          have := F.hidden (label v).1 ((label v).2.1, (label v).2.2.1) (label v).2.2.2
            (label w).1 ((label w).2.1, (label w).2.2.1) (label w).2.2.2
          rw [l1, l1, l2, l2, l3, l3, l4, l4, ← this]
          simp [HiddenGrid.gaugedH, G, e0, regroup],
        αw := αw, βw := βw, Aw := Aw, Bw := Bw, αw_unimodular := αw_unimodular,
        βw_unimodular := βw_unimodular, Aw_unimodular := Aw_unimodular,
        Bw_unimodular := Bw_unimodular, Bw_graded := Bw_graded, diag_factor := diag_factor }


section Exposed

variable (hdiag : ∀ a, L.core a a = 1) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (comm : ∀ c d, Commute ((triangleDataOfLift L hdiag).U c) ((triangleDataOfLift L hdiag).U d))
    (h s e : ℕ) (two_le_h : 2 ≤ h) (one_le_e : 1 ≤ e) (s_pos : 0 < s)
    (order_eq : L.order = h * h * s * 2 ^ e)
    (label : Fin L.order ≃ Fin h × Fin s × Cube e × Fin h)
    (ρ : Fin h → Fin e → ℝ) (ρ_pos : ∀ i c, 0 < ρ i c) (ρ_lt_one : ∀ i c, ρ i c < 1)
    (scale : ℝ) (scale_pos : 0 < scale)
    (pump_form : ∀ u v, X u v = scale *
      (if (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 then
        ∏ c, (if (label u).2.2.1 c = (label v).2.2.1 c then 1 else ρ (label u).1 c) else 0))
    (C : Fin h → Fin h → Matrix (Fin s × Cube e) (Fin s × Cube e) ℂ)
    (C_unimodular : ∀ i j X Y, star (C i j X Y) * C i j X Y = 1)
    (C_hadamard : ∀ i j, C i j * (C i j)ᴴ = ((s * 2 ^ e : ℕ) : ℂ) • 1)
    (C_transpose : ∀ i j, C j i = (C i j)ᵀ)
    (u : Fin h → Fin s × Cube e → Matrix (Fin h) (Fin h) ℂ) (a0 : Fin h)
    (u_unit : ∀ i X a j, star (u i X a j) * u i X a j = 1)
    (u_row : ∀ i X j, u i X a0 j = 1)
    (u_orth : ∀ i X, u i X * (u i X)ᴴ = (h : ℂ) • 1)
    (form : ∀ v w, L.core v w =
      C (label v).1 (label w).1 ((label v).2.1, (label v).2.2.1) ((label w).2.1, (label w).2.2.1) *
        u (label v).1 ((label v).2.1, (label v).2.2.1) (label v).2.2.2 (label w).1 *
        u (label w).1 ((label w).2.1, (label w).2.2.1) (label w).2.2.2 (label v).1)
    (αw βw : Fin h → Fin s × Cube e → ℂ) (Aw : Fin h → Matrix (Fin s) (Fin s) ℂ)
    (Bw : Fin h → Matrix (Cube e) (Cube e) ℂ)
    (αw_unimodular : ∀ i X, star (αw i X) * αw i X = 1)
    (βw_unimodular : ∀ i X, star (βw i X) * βw i X = 1)
    (Aw_unimodular : ∀ i p r, star (Aw i p r) * Aw i p r = 1)
    (Bw_unimodular : ∀ i x y, star (Bw i x y) * Bw i x y = 1)
    (Bw_graded : ∀ i, IsGraded (Bw i))
    (diag_factor : ∀ i X Y, C i i X Y = αw i X * βw i Y * Aw i X.1 Y.1 * Bw i X.2 Y.2)

include hdiag comm two_le_h one_le_e s_pos order_eq ρ_pos ρ_lt_one scale_pos pump_form C_unimodular
  C_hadamard C_transpose u_unit u_row u_orth form αw_unimodular βw_unimodular Aw_unimodular
  Bw_unimodular Bw_graded diag_factor

/-- **(Lemma 35.5)** at the selected pump: the hidden law exists. -/
theorem hiddenLaw_of : Nonempty (HiddenLaw P L X) := ⟨hiddenLawOf
      hdiag comm h s e two_le_h one_le_e s_pos order_eq label ρ ρ_pos ρ_lt_one
      scale scale_pos pump_form C C_unimodular C_hadamard C_transpose u a0 u_unit u_row u_orth form
      αw βw Aw Bw αw_unimodular βw_unimodular Aw_unimodular Bw_unimodular Bw_graded diag_factor⟩

end Exposed

end SymPlGH.Hardness.Ordinary.Chart
