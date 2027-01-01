module

public import SymPlGH.Even.Direct.Leaf.LeafMatrix

/-!
# Products of corner matrices

See Section 14. The corners of
one shore are orthogonal rank-one projections (`P_i P_t = [t = i] P_i`, `Q_j Q_t = [t = j] Q_j`, the
columns of the Hadamard matrix being orthogonal), and a corner of one shore before a corner of the
other is expanded in the reversed order with the coefficients of the crossing `s_1` (Lemma 14.4):

  `Q_y P_x = Σ_{c,f} s_1(f, c; y, x) P_f Q_c`.

* `ReplayTable.qm_mul_Qm`, `ReplayTable.Qm_mul_Pm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The columns of `H` are orthogonal with squared norm `q`. -/
theorem col_orth_fin (a b : Fin T.q) : ∑ c : Fin T.q, star (T.H c a) * T.H c b = if a = b then (T.q : K) else 0 := by
  have h := congrFun (congrFun T.hadamard.conjTranspose_mul a) b
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,Fintype.card_fin] using h

/-- The corner matrices `Qm` are orthogonal idempotents. -/
theorem qm_mul_Qm (j t : Fin T.q) : T.Qm j * T.Qm t = if t = j then T.Qm j else 0 := by
  ext a b
  have hq := T.q_nonzero
  simp only [Matrix.mul_apply,checkerboardColumnProjection_apply,Fintype.card_fin]
  have expand : ∀ c : Fin T.q, (T.q : K)⁻¹ * (T.H a j * star (T.H c j)) * ((T.q : K)⁻¹ * (T.H c t * star (T.H b t))) =
      ((T.q : K)⁻¹ * (T.q : K)⁻¹ * T.H a j * star (T.H b t)) * (star (T.H c j) * T.H c t) := fun c => by ring
  simp only [expand,← Finset.mul_sum,T.col_orth_fin]
  split_ifs with h₁ h₂ h₂
  · subst h₁
    simp only [checkerboardColumnProjection_apply,Fintype.card_fin]
    field_simp
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

/-- **A corner `Q` before a corner `P`** (Lemma 14.4): `Q_y P_x = Σ_{c,f} s_1(f, c; y, x) P_f Q_c`. -/
theorem Qm_mul_Pm (y x : Fin T.q) :
    T.Qm y * T.Pm x = ∑ c : Fin T.q, ∑ f : Fin T.q,
      crossingEntry T.H f.val c.val y.val x.val • (T.Pm f * T.Qm c) := by
  ext a b
  have hq := T.q_nonzero
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,checkerboardRowProjection_apply,
    checkerboardColumnProjection_apply,Fintype.card_fin]
  have left : ∑ m : Fin T.q, (T.q : K)⁻¹ * (T.H a y * star (T.H m y)) * (if m = x ∧ b = x then (1 : K) else 0) =
      if b = x then (T.q : K)⁻¹ * (T.H a y * star (T.H x y)) else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases h : b = x <;> simp [h]
    · intro m _ hm; simp [hm]
    · simp
  have right : ∑ c : Fin T.q, ∑ f : Fin T.q, crossingEntry T.H f.val c.val y.val x.val *
      ∑ m : Fin T.q, (if a = f ∧ m = f then (1 : K) else 0) * ((T.q : K)⁻¹ * (T.H m c * star (T.H b c))) =
      ∑ c : Fin T.q, crossingEntry T.H a.val c.val y.val x.val * ((T.q : K)⁻¹ * (T.H a c * star (T.H b c))) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro m _ hm; simp [hm]
      · simp
    · intro f _ hf
      rw [Finset.sum_eq_zero]
      · simp
      · intro m _; simp [Ne.symm hf]
    · simp
  rw [left,right]
  have term : ∀ c : Fin T.q, crossingEntry T.H a.val c.val y.val x.val * ((T.q : K)⁻¹ * (T.H a c * star (T.H b c))) =
      ((T.q : K)⁻¹ * (T.q : K)⁻¹ * star (T.H x y) * T.H a y) * (T.H x c * star (T.H b c)) := by
    intro c
    simp only [crossingEntry,natEntry,a.isLt,c.isLt,y.isLt,x.isLt,and_self,dite_true,Fin.eta]
    linear_combination ((T.q : K)⁻¹ * (T.q : K)⁻¹ * star (T.H x y) * T.H a y * (T.H x c * star (T.H b c))) *
      T.unit_entry a c
  simp only [term,← Finset.mul_sum,T.row_orth_fin]
  split_ifs with h₁ h₂ h₂
  · subst h₂; field_simp
  · exact absurd h₁ (fun e => h₂ e.symm)
  · exact absurd h₂.symm h₁
  · simp

end ReplayTable

end SymPlGH.Record.Direct
