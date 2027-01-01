module

public import SymPlGH.Hardness.Ordinary.Chart.Walsh
public import SymPlGH.Hardness.Ordinary.Chart.Endpoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The factor form of the saturated chart

See Section 34. At the selected pump `X` of a nonhard
lift with normalized diagonal the colours are labelled
`(i, p, x, a) ∈ [h] × [s] × F₂^e × [h]` (`i` the class of `D(E)`, `(i, p)` the
class of `F`, `(i, x)` the class of `D(F)`, `(i, p, x)` the class of `E`), so
that `q = h² s 2^e`, and

* on each support component `(i, p)` the pump is `scale · J_h ⊗ ⊗_c W(ρ'_{i,p,c})`
  in the coherent Hamming coordinates `x` Lemma 35.4;
* the core has the factor form
  `S((i,p,x,a),(j,r,y,b)) = γ_ij(p,x) A_ij(p,r) B_ij(x,y) γ_ji(r,y) U_{i,(p,x)}(a,j) U_{j,(r,y)}(b,i)`
  with `A_ij`, `B_ij`, `U_{i,(p,x)}` complex Hadamard, unit phases `γ`,
  `U_{i,(p,x)}(0, j) = 1`, transpose partners `A_ji = A_ijᵀ`, `B_ji = B_ijᵀ`;
* every `B_ij` is graded (Lemma 35.4).

`CommonActiveMatrix` is Lemma 34.6, `T_{i,p} = T_i`, read in the label of
the chart; with it the pump has the form `pump_form` of `SeparatedChart`
(`pumpForm_of_commonActive`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

/-- **The factor form of the saturated chart** (for Lemma 35.3). -/
structure FactorForm {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) where
  h : ℕ
  s : ℕ
  e : ℕ
  two_le_h : 2 ≤ h
  one_le_e : 1 ≤ e
  s_pos : 0 < s
  order_eq : L.order = h * h * s * 2 ^ e
  label : Fin L.order ≃ Fin h × Fin s × Cube e × Fin h
  twin_iff : ∀ u v, X u = X v ↔ (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 ∧
    (label u).2.2.1 = (label v).2.2.1
  supp_iff : ∀ u v, X u v ≠ 0 ↔ (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1
  diam_twin : ∀ w w', realDiam L.core X w = realDiam L.core X w' ↔
    (label w).1 = (label w').1 ∧ (label w).2.2.1 = (label w').2.2.1
  ρ' : Fin h → Fin s → Fin e → ℝ
  ρ'_pos : ∀ i p c, 0 < ρ' i p c
  ρ'_lt_one : ∀ i p c, ρ' i p c < 1
  ρ'_algebraic : ∀ i p c, IsAlgebraic ℚ (ρ' i p c)
  scale : ℝ
  scale_pos : 0 < scale
  block_form : ∀ u v, (label u).1 = (label v).1 → (label u).2.1 = (label v).2.1 →
    X u v = scale * isingEntry (ρ' (label u).1 (label u).2.1) (label u).2.2.1 (label v).2.2.1
  γ : Fin h → Fin h → Fin s × Cube e → ℂ
  A : Fin h → Fin h → Matrix (Fin s) (Fin s) ℂ
  B : Fin h → Fin h → Matrix (Cube e) (Cube e) ℂ
  U : Fin h → Fin s × Cube e → Matrix (Fin h) (Fin h) ℂ
  γ_unit : ∀ i j X, star (γ i j X) * γ i j X = 1
  A_unit : ∀ i j p r, star (A i j p r) * A i j p r = 1
  B_unit : ∀ i j x y, star (B i j x y) * B i j x y = 1
  U_unit : ∀ i X a j, star (U i X a j) * U i X a j = 1
  A_hadamard : ∀ i j, A i j * (A i j)ᴴ = (s : ℂ) • 1
  B_hadamard : ∀ i j, B i j * (B i j)ᴴ = ((2 ^ e : ℕ) : ℂ) • 1
  U_hadamard : ∀ i X, U i X * (U i X)ᴴ = (h : ℂ) • 1
  U_row : ∀ i X j, U i X ⟨0, by omega⟩ j = 1
  A_transpose : ∀ i j, A j i = (A i j)ᵀ
  B_transpose : ∀ i j, B j i = (B i j)ᵀ
  factor : ∀ u v, L.core u v =
    γ (label u).1 (label v).1 ((label u).2.1, (label u).2.2.1) *
      A (label u).1 (label v).1 (label u).2.1 (label v).2.1 *
      B (label u).1 (label v).1 (label u).2.2.1 (label v).2.2.1 *
      γ (label v).1 (label u).1 ((label v).2.1, (label v).2.2.1) *
      U (label u).1 ((label u).2.1, (label u).2.2.1) (label u).2.2.2 (label v).1 *
      U (label v).1 ((label v).2.1, (label v).2.2.1) (label v).2.2.2 (label u).1
  B_graded : ∀ i j, IsGraded (B i j)
  algebraic : (∀ i j X, IsAlgebraic ℚ (γ i j X)) ∧ (∀ i j p r, IsAlgebraic ℚ (A i j p r)) ∧
    (∀ i j x y, IsAlgebraic ℚ (B i j x y)) ∧ (∀ i X a j, IsAlgebraic ℚ (U i X a j))

/-- **(Lemma 34.6)** read in a label of the chart: on every support component
`(i, p)` the block of the pump depends only on `(i, x, y)`, not on `p`
(`T_{i,p} = T_i`). -/
def CommonActiveMatrix {n h s e : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h) : Prop :=
  ∀ u v u' v', (label u).1 = (label u').1 → (label u).2.1 = (label v).2.1 →
    (label u').2.1 = (label v').2.1 → (label u).1 = (label v).1 → (label u').1 = (label v').1 →
    (label u).2.2.1 = (label u').2.2.1 → (label v).2.2.1 = (label v').2.2.1 → X u v = X u' v'

/-- **(for Theorem 35.1)** as one statement: at a nonhard lift with normalized
diagonal and order at least two, the selected pump has a factor form. -/
def FactorFormTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → Nonempty (FactorForm P L X)

namespace FactorForm

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (F : FactorForm P L X)

/-- The Ising entry against a unit vector is the slope of its coordinate. -/
theorem isingEntry_zero_unitVec {e : ℕ} (ρ : Fin e → ℝ) (c : Fin e) :
    isingEntry ρ 0 (unitVec c) = ρ c := by
  unfold isingEntry unitVec
  rw [Finset.prod_eq_single c]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

/-- **(Lemma 34.6) ⇒ the block form of the pump**: with `CommonActiveMatrix`
the slopes depend only on the outer label, and the pump has the form
`pump_form` of `SeparatedChart`. -/
theorem pumpForm_of_commonActive (hcom : CommonActiveMatrix X F.label) :
    ∃ ρ : Fin F.h → Fin F.e → ℝ, (∀ i c, 0 < ρ i c) ∧ (∀ i c, ρ i c < 1) ∧
      (∀ i c, IsAlgebraic ℚ (ρ i c)) ∧ ∀ u v, X u v = F.scale *
        (if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
          ∏ c, (if (F.label u).2.2.1 c = (F.label v).2.2.1 c then 1 else ρ (F.label u).1 c)
        else 0) := by
  let p₀ : Fin F.s := ⟨0, F.s_pos⟩
  let a₀ : Fin F.h := ⟨0, by have := F.two_le_h; omega⟩
  have hρ : ∀ i p, F.ρ' i p = F.ρ' i p₀ := by
    intro i p
    funext c
    let u := F.label.symm (i, p, 0, a₀)
    let v := F.label.symm (i, p, unitVec c, a₀)
    let u' := F.label.symm (i, p₀, 0, a₀)
    let v' := F.label.symm (i, p₀, unitVec c, a₀)
    have e := hcom u v u' v' (by simp [u, u']) (by simp [u, v]) (by simp [u', v'])
      (by simp [u, v]) (by simp [u', v']) (by simp [u, u']) (by simp [v, v'])
    rw [F.block_form u v (by simp [u, v]) (by simp [u, v]),
      F.block_form u' v' (by simp [u', v']) (by simp [u', v'])] at e
    simp only [u, v, u', v', Equiv.apply_symm_apply, isingEntry_zero_unitVec] at e
    exact mul_left_cancel₀ F.scale_pos.ne' e
  refine ⟨fun i => F.ρ' i p₀, fun i c => F.ρ'_pos i p₀ c, fun i c => F.ρ'_lt_one i p₀ c,
    fun i c => F.ρ'_algebraic i p₀ c, fun u v => ?_⟩
  split_ifs with huv
  · rw [F.block_form u v huv.1 huv.2, hρ]
    rfl
  · rw [mul_zero]
    by_contra hne
    exact huv ((F.supp_iff u v).mp hne)

end FactorForm

end SymPlGH.Hardness.Ordinary.Chart
