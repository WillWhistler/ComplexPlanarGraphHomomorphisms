module

public import SymPlGH.Hardness.Ordinary.Chart.SeparatedBuild
public import SymPlGH.Hardness.Ordinary.ChartDiamondEntry
public import SymPlGH.Hardness.Ordinary.DiamondGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separated chart (Theorem 35.1)

See Section 35. The
diagonal hidden law, the separated form of its middle blocks, the residual
characters and endpoint fusion give the separated chart
(`DiagonalHiddenLaw.toSeparatedChart`): the hidden labels are relabelled by
`shiftLabel` (outer, residual and active labels unchanged), the gauge is that
of the hidden law, `A_ij(p, r) = C_ij((p, 0), (r, 0))` and
`α_ij = α_{ij,p₀}`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace DiagonalHiddenLaw

variable (D : DiagonalHiddenLaw P L X)

/-- The entries of every middle block are roots of unity, hence algebraic. -/
theorem c_algebraic_all (i j : Fin D.h) (Z W : Fin D.s × Cube D.e) :
    IsAlgebraic ℚ (D.C i j Z W) := by
  obtain ⟨a₁, ha₁⟩ := D.exists_row_of_character i (fun _ => 1) (fun _ _ => by ring) rfl
  obtain ⟨b₁, hb₁⟩ := D.exists_row_of_character j (fun _ => 1) (fun _ _ => by ring) rfl
  have h := D.hidden (D.col i Z a₁) (D.col j W b₁)
  rw [D.label_col, D.label_col] at h
  simp only [ha₁, hb₁, mul_one] at h
  have hD := L.period_pos
  have hpow : D.C i j Z W ^ (2 * L.period) = 1 := by
    rw [← h]
    have hg : (D.gauge (D.col i Z a₁) * D.gauge (D.col j W b₁)) ^ 2 = 1 := by
      rw [mul_pow, sq, sq, D.gauge_mul_self, D.gauge_mul_self, _root_.mul_one]
    have hc : L.core (D.col i Z a₁) (D.col j W b₁) ^ L.period = 1 :=
      OrdinaryLift.core_torsion' (M := edge P) L _ _
    calc (D.gauge (D.col i Z a₁) * D.gauge (D.col j W b₁) * L.core (D.col i Z a₁) (D.col j W b₁)) ^
          (2 * L.period) = ((D.gauge (D.col i Z a₁) * D.gauge (D.col j W b₁)) ^ 2) ^ L.period *
            (L.core (D.col i Z a₁) (D.col j W b₁) ^ L.period) ^ 2 := by ring
      _ = 1 := by rw [hg, hc, one_pow, one_pow, _root_.mul_one]
  refine ⟨Polynomial.X ^ (2 * L.period) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by omega) 1, ?_⟩
  simp [hpow]

/-- Every endpoint phase is the residual ratio times the endpoint phase at the base residual. -/
theorem endpoint_eq_ratio (i j : Fin D.h) (p : Fin D.s) (x : Cube D.e) :
    D.endpoint i j p x = D.resRatio i p x j * D.endpoint i j D.p₀ x := by
  unfold resRatio
  have u := D.endpoint_unimod i j D.p₀ x
  linear_combination (-(D.endpoint i j p x)) * u

variable {D} {perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e)}

/-- **The separated chart** (Theorem 35.1): built from the diagonal
hidden law with the separated form of its middle blocks (`hres`, Section 35),
the residual characters (`hchar`, Lemma 35.10) and endpoint fusion (`hfus`,
Lemma 35.10), and the twin relation of the diamond of the pump (`hdiam`,
Lemma 34.3). -/
def toSeparatedChart (hperm1 : ∀ i, perm i i = 1)
    (hres : ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
      D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
        (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val)
    (hchar : D.ResCharacter) (hfus : ∀ i j k, IsQuadPhase (D.fv i j k D.p₀))
    (nn : ∀ a b, 0 ≤ X a b)
    (hdiam : ∀ u v, realDiam L.core X u = realDiam L.core X v ↔
      (D.label u).1 = (D.label v).1 ∧ (D.label u).2.2.1 = (D.label v).2.2.1) :
    SeparatedChart P L X where
  h := D.h
  s := D.s
  e := D.e
  two_le_h := D.two_le_h
  one_le_e := D.one_le_e
  s_pos := D.s_pos
  order_eq := D.order_eq
  label := D.label.trans (shiftLabel hchar)
  gauge := D.gauge
  gauge_sign := D.gauge_sign
  A := fun i j => Matrix.of fun p r => D.C i j (p, 0) (r, 0)
  A_hadamard := fun i j => by
    ext p p'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply]
    have h := congrFun (congrFun (D.C_hadamard i j) (p, 0)) (p', 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    rw [Fintype.sum_prod_type] at h
    have hrow : ∀ r y, D.C i j (p, 0) (r, y) * star (D.C i j (p', 0) (r, y)) =
        D.C i j (p, 0) (r, 0) * star (D.C i j (p', 0) (r, 0)) := by
      intro r y
      have hz : ∀ (π : Equiv.Perm (Fin D.e)) (y : Cube D.e),
          (-1 : ℂ) ^ (permPairing π 0 y).val = 1 := by intro π y; simp [permPairing]
      rw [hres i j (p, 0) (r, y), hres i j (p', 0) (r, y)]
      dsimp only
      rw [D.endpoint_zero, D.endpoint_zero, hz]
      simp only [star_mul', mul_one]
      have u := D.endpoint_unimod' j i r y
      linear_combination (D.C i j (p, 0) (r, 0) * star (D.C i j (p', 0) (r, 0))) * u
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, card_boolVec, nsmul_eq_mul] at h
    rw [← Finset.mul_sum] at h
    have h2 : ((2 ^ D.e : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos two_pos _).ne'
    by_cases hpp : p = p'
    · subst hpp
      rw [ite_eq_left rfl] at h ⊢
      push_cast at h h2 ⊢
      apply mul_left_cancel₀ h2
      linear_combination h
    · rw [ite_eq_right (fun h' => hpp (congrArg Prod.fst h'))] at h
      rw [ite_eq_right hpp, mul_zero]
      push_cast at h h2
      rw [mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h2
  A_unimodular := fun i j p r => D.C_unimodular i j _ _
  A_transpose := fun i j => by
    ext p r
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [D.C_transpose i j]
    rfl
  A_diag := fun i p => by
    simp only [Matrix.of_apply, D.diag, D.V_diag, add_zero, hamming_zero, pow_zero, mul_one]
  A_algebraic := fun i j p r => D.c_algebraic_all i j _ _
  α := fun i j x => D.endpoint i j D.p₀ x
  α_unimodular := fun i j x => D.endpoint_unimod i j D.p₀ x
  α_zero := fun i j => D.endpoint_zero i j D.p₀
  α_diag := fun i x => D.endpoint_diag i D.p₀ x
  perm := perm
  perm_diag := hperm1
  mul := D.mul
  mul_assoc := D.mul_assoc
  mul_comm := D.mul_comm
  mul_one := D.mul_one
  mul_inv := D.mul_inv
  U := D.U
  U_one := D.U_one
  U_mul := D.U_mul
  U_orth := D.U_orth
  fusion := fun i j k => by
    have h := (hfus i j k).inv
    convert h using 1
    funext x
    unfold fv
    have u1 := D.endpoint_unimod' i (D.mul i j k) D.p₀ x
    have u2 := D.endpoint_unimod i k D.p₀ x
    have u3 := D.endpoint_unimod i j D.p₀ x
    have n1 : D.endpoint i (D.mul i j k) D.p₀ x ≠ 0 := fun h0 => by rw [h0] at u1; simp at u1
    have n2 : star (D.endpoint i k D.p₀ x) ≠ 0 := fun h0 => by rw [h0] at u2; simp at u2
    have n3 : star (D.endpoint i j D.p₀ x) ≠ 0 := fun h0 => by rw [h0] at u3; simp at u3
    apply eq_inv_of_mul_eq_one_left
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq n1]
    linear_combination (D.endpoint i (D.mul i j k) D.p₀ x *
      (star (D.endpoint i j D.p₀ x) * D.endpoint i j D.p₀ x)) * u2 +
      D.endpoint i (D.mul i j k) D.p₀ x * u3
  separated := fun u v => by
    simp only [Equiv.trans_apply, shiftLabel, Equiv.coe_fn_mk, shiftPerm, Equiv.ofBijective_apply,
      Matrix.of_apply]
    rw [D.hidden u v, hres, D.endpoint_eq_ratio, D.endpoint_eq_ratio (D.label v).1 (D.label u).1,
      shiftFun_spec, shiftFun_spec, rowRes_spec, rowRes_spec]
    ring
  ρ := D.ρ
  ρ_pos := D.ρ_pos
  ρ_lt_one := D.ρ_lt_one
  scale := D.scale
  scale_pos := D.scale_pos
  pump_form := fun u v => by
    simp only [Equiv.trans_apply, shiftLabel, Equiv.coe_fn_mk]
    exact D.pump_form u v
  diam_entry := fun u v => by
    rw [realDiam_entry_iff_rows L.core core_unimodular nn u v, hdiam]
    simp only [Equiv.trans_apply, shiftLabel, Equiv.coe_fn_mk]

end DiagonalHiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
