module

public import SymPlGH.Hardness.Ordinary.Chart.Walsh

/-!
# The hidden law of the saturated chart

Section 34 and Lemma 35.5 (the hidden law). At the
selected pump `X` of a nonhard lift with normalized diagonal, the colours are
labelled `(i, p, x, a) ∈ O × [s] × F₂^e × [h]` with `O = [h]`, the pump is
`scale · ⊕_i I_s ⊗ T_i ⊗ J_h` with Ising products `T_i = ⊗_c W(ρ_{i,c})`,
and after a sign gauge `g` and hidden relabellings the core reads

  `g_u g_v S(u, v) = C_ij((p, x), (r, y)) U_i(a, j) U_j(b, i)`

with `C_ij` complex Hadamard of order `n = s 2^e`, `C_ji = C_ijᵀ`, and `U_i`
the character table of a finite abelian group `(O, *_i)` with identity
column `i`, and `τ_ji τ_ij = I` for `τ_ij(l) = j *_i l`. The diagonal blocks
keep the factor form of Lemma 35.3: `C_ii = D_α (A_ii ⊗ B_ii) D_β` with unit
phases and `B_ii` graded in the sense of Lemma 35.4.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

/-- **The hidden law** (Lemma 35.5, with Theorem 34.5): the labels, the
block form of the selected pump, the sign gauge, the middle matrices `C_ij`,
the character tables `U_i` of the groups `(O, *_i)` with the inverse
compatibility, and the factor form of the diagonal blocks with its grading. -/
structure HiddenLaw {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) where
  h : ℕ
  s : ℕ
  e : ℕ
  two_le_h : 2 ≤ h
  one_le_e : 1 ≤ e
  s_pos : 0 < s
  order_eq : L.order = h * h * s * 2 ^ e
  label : Fin L.order ≃ Fin h × Fin s × Cube e × Fin h
  ρ : Fin h → Fin e → ℝ
  ρ_pos : ∀ i c, 0 < ρ i c
  ρ_lt_one : ∀ i c, ρ i c < 1
  scale : ℝ
  scale_pos : 0 < scale
  pump_form : ∀ u v, X u v = scale *
    (if (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 then
      ∏ c, (if (label u).2.2.1 c = (label v).2.2.1 c then 1 else ρ (label u).1 c) else 0)
  gauge : Fin L.order → ℂ
  gauge_sign : ∀ u, gauge u = 1 ∨ gauge u = -1
  C : Fin h → Fin h → Matrix (Fin s × Cube e) (Fin s × Cube e) ℂ
  C_unimodular : ∀ i j X Y, star (C i j X Y) * C i j X Y = 1
  C_hadamard : ∀ i j, C i j * (C i j)ᴴ = ((s * 2 ^ e : ℕ) : ℂ) • 1
  C_transpose : ∀ i j, C j i = (C i j)ᵀ
  mul : Fin h → Fin h → Fin h → Fin h
  mul_assoc : ∀ i j k l, mul i (mul i j k) l = mul i j (mul i k l)
  mul_comm : ∀ i j k, mul i j k = mul i k j
  mul_one : ∀ i j, mul i j i = j
  mul_inv : ∀ i j, ∃ k, mul i j k = i
  mul_inv_compat : ∀ i j k, mul j i (mul i j k) = k
  U : Fin h → Matrix (Fin h) (Fin h) ℂ
  U_one : ∀ i a, U i a i = 1
  U_mul : ∀ i a j k, U i a (mul i j k) = U i a j * U i a k
  U_orth : ∀ i, U i * (U i)ᴴ = (h : ℂ) • 1
  hidden : ∀ u v, gauge u * gauge v * L.core u v =
    C (label u).1 (label v).1 ((label u).2.1, (label u).2.2.1) ((label v).2.1, (label v).2.2.1) *
      U (label u).1 (label u).2.2.2 (label v).1 * U (label v).1 (label v).2.2.2 (label u).1
  αw : Fin h → Fin s × Cube e → ℂ
  βw : Fin h → Fin s × Cube e → ℂ
  Aw : Fin h → Matrix (Fin s) (Fin s) ℂ
  Bw : Fin h → Matrix (Cube e) (Cube e) ℂ
  αw_unimodular : ∀ i X, star (αw i X) * αw i X = 1
  βw_unimodular : ∀ i X, star (βw i X) * βw i X = 1
  Aw_unimodular : ∀ i p r, star (Aw i p r) * Aw i p r = 1
  Bw_unimodular : ∀ i x y, star (Bw i x y) * Bw i x y = 1
  Bw_graded : ∀ i, IsGraded (Bw i)
  diag_factor : ∀ i X Y, C i i X Y = αw i X * βw i Y * Aw i X.1 Y.1 * Bw i X.2 Y.2

/-- The diagonal blocks after the sign gauge of Lemma 35.2:
`C_ii((p, x), (r, y)) = V_i(p, r) i^{|x + y|}`, that is `C_ii = V_i ⊗ W(i)^{⊗e}`,
with `V_i` symmetric complex Hadamard of diagonal one and algebraic entries. -/
structure DiagonalHiddenLaw {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) extends HiddenLaw P L X where
  V : Fin h → Matrix (Fin s) (Fin s) ℂ
  V_unimodular : ∀ i p r, star (V i p r) * V i p r = 1
  V_hadamard : ∀ i, V i * (V i)ᴴ = (s : ℂ) • 1
  V_transpose : ∀ i, (V i)ᵀ = V i
  V_diag : ∀ i p, V i p p = 1
  V_algebraic : ∀ i p r, IsAlgebraic ℚ (V i p r)
  diag : ∀ i X Y, C i i X Y = V i X.1 Y.1 * Complex.I ^ hamming (X.2 + Y.2)

end SymPlGH.Hardness.Ordinary.Chart
