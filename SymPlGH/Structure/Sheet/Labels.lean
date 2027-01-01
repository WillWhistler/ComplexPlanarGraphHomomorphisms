module

public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Structure.Lift.Tests
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Labels of a presentation are the proportional classes

Section 40 and Corollary 4.6: in a presentation two rows are
proportional exactly when they carry the same core label and word. Rows of
different core labels are separated by orthogonality of the Hadamard core,
and rows of different words by a single flip, since no parameter is `±1`.

`GridPresentation.transpose` presents the transposed table, so every
statement about rows gives the one about columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate Matrix

/-- A complex number of finite order is nonzero. -/
theorem ne_zero_of_isOfFinOrder {z : ℂ} (h : IsOfFinOrder z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨n, hn, one⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [zero_pow hn.ne'] at one
  exact zero_ne_one one

section Words

variable {E : Type} [Fintype E]

/-- For nonzero parameters every word factor is nonzero. -/
theorem wordFactor_ne_zero {κ : E → ℂ} (hκ : ∀ j, κ j ≠ 0) (s u : E → Bool) :
    wordFactor κ s u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    · exact one_ne_zero
    · exact hκ j

/-- The word factor of a word with itself is 1. -/
theorem wordFactor_self (κ : E → ℂ) (s : E → Bool) : wordFactor κ s s = 1 := by
  simp [wordFactor]

/-- The word factor is symmetric. -/
theorem wordFactor_comm (κ : E → ℂ) (s u : E → Bool) : wordFactor κ s u = wordFactor κ u s := by
  unfold wordFactor
  apply Finset.prod_congr rfl
  intro j _
  simp only [eq_comm]

/-- Flipping one coordinate changes the word factor by the corresponding disagreement factor. -/
theorem wordFactor_flip [DecidableEq E] (κ : E → ℂ) (s u : E → Bool) (j : E) :
    wordFactor κ s (Function.update u j (!u j)) * (if s j = u j then 1 else κ j) =
      wordFactor κ s u * (if s j = (!u j) then 1 else κ j) := by
  unfold wordFactor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have rest : ∏ x ∈ Finset.univ.erase j,
      (if s x = Function.update u j (!u j) x then (1 : ℂ) else κ x) =
      ∏ x ∈ Finset.univ.erase j, (if s x = u x then (1 : ℂ) else κ x) :=
    Finset.prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [rest, Function.update_self]
  ring

end Words

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

namespace GridPresentation

variable (G : GridPresentation A)

/-- Every core entry of the presentation is nonzero. -/
theorem core_ne_zero (a b : G.Core) : G.core a b ≠ 0 := ne_zero_of_isOfFinOrder (G.core_torsion a b)

/-- The equation of proportional rows on all labels of the opposite shore. -/
private theorem proportional_labels {x x' : Fin l} {c : ℂ} (hrow : ∀ y, A x y = c * A x' y)
    (b : G.Core) (u : G.Axis → Bool) :
    G.leftPhase x * G.core (G.leftCore x) b * wordFactor G.axis (G.leftWord x) u =
      c * G.leftPhase x' * G.core (G.leftCore x') b * wordFactor G.axis (G.leftWord x') u := by
  obtain ⟨y, hb, hu⟩ := G.right_onto b u
  have h := hrow y
  rw [G.entry, G.entry, hb, hu] at h
  apply mul_left_cancel₀ (mul_ne_zero G.scale_ne_zero
    (ne_zero_of_isOfFinOrder (G.rightPhase_torsion y)))
  linear_combination h

/-- Section 40: rows are proportional exactly when their labels agree. -/
theorem rowsProportional_iff (x x' : Fin l) :
    RowsProportional A x x' ↔ G.leftCore x = G.leftCore x' ∧ G.leftWord x = G.leftWord x' := by
  have θ := fun z => ne_zero_of_isOfFinOrder (G.leftPhase_torsion z)
  constructor
  · rintro ⟨c, hc, hrow⟩
    have key := G.proportional_labels hrow
    have hcore : G.leftCore x = G.leftCore x' := by
      by_contra ha
      let d := c * G.leftPhase x' * wordFactor G.axis (G.leftWord x') (G.leftWord x) /
        G.leftPhase x
      have hd : d ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hc (θ x'))
        (wordFactor_ne_zero G.axis_ne_zero _ _)) (θ x)
      have row : ∀ b, G.core (G.leftCore x) b = d * G.core (G.leftCore x') b := by
        intro b
        have h := key b (G.leftWord x)
        rw [wordFactor_self, mul_one] at h
        simp only [d]
        field_simp [θ x]
        linear_combination h
      have off := congrFun (congrFun G.hadamard (G.leftCore x)) (G.leftCore x')
      have diag := congrFun (congrFun G.hadamard (G.leftCore x')) (G.leftCore x')
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ha, ↓reduceIte, mul_zero, mul_one] at off diag
      simp only [row, mul_assoc, ← Finset.mul_sum, diag] at off
      have : Nonempty G.Core := ⟨G.leftCore x⟩
      have card : (Fintype.card G.Core : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_ne_zero hd card off
    refine ⟨hcore, ?_⟩
    by_contra hs
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
    let e := c * G.leftPhase x' / G.leftPhase x
    have word : ∀ u, wordFactor G.axis (G.leftWord x) u =
        e * wordFactor G.axis (G.leftWord x') u := by
      intro u
      have h := key (G.leftCore x) u
      rw [← hcore] at h
      have hcoreNZ := G.core_ne_zero (G.leftCore x) (G.leftCore x)
      simp only [e]
      field_simp [θ x]
      apply mul_left_cancel₀ hcoreNZ
      linear_combination h
    set s := G.leftWord x
    set s' := G.leftWord x'
    have flipped : s' j = !s j := by
      cases h1 : s j <;> cases h2 : s' j <;> simp_all
    have at_s := word s
    rw [wordFactor_self] at at_s
    have at_flip := word (Function.update s j (!s j))
    have flip_s := wordFactor_flip G.axis s s j
    have flip_s' := wordFactor_flip G.axis s' s j
    have n1 : ¬ (s j = !s j) := by cases s j <;> decide
    have n2 : ¬ (s' j = s j) := fun h => hj h.symm
    simp only [wordFactor_self, n1, n2, eq_true flipped, ↓reduceIte, mul_one, one_mul]
      at flip_s flip_s'
    rw [flip_s] at at_flip
    have square : G.axis j * G.axis j = 1 := by
      calc G.axis j * G.axis j = e * wordFactor G.axis s' (Function.update s j (!s j)) *
            G.axis j := by rw [← at_flip]
        _ = e * (wordFactor G.axis s' (Function.update s j (!s j)) * G.axis j) := by ring
        _ = 1 := by rw [flip_s', ← at_s]
    have factor : (G.axis j - 1) * (G.axis j + 1) = 0 := by linear_combination square
    rcases mul_eq_zero.mp factor with h | h
    · exact G.axis_ne_one j (sub_eq_zero.mp h)
    · exact G.axis_ne_neg_one j (eq_neg_of_add_eq_zero_left h)
  · rintro ⟨hc, hw⟩
    refine ⟨G.leftPhase x / G.leftPhase x', div_ne_zero (θ x) (θ x'), fun y => ?_⟩
    rw [G.entry, G.entry, hc, hw]
    field_simp [θ x']

/-- The class of a row is the fibre of its label. -/
theorem rowClassSize_eq (x : Fin l) :
    rowClassSize A x = (Finset.univ.filter
      (fun x' => G.leftCore x' = G.leftCore x ∧ G.leftWord x' = G.leftWord x)).card := by
  classical
  unfold rowClassSize
  congr 1
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact G.rowsProportional_iff x' x

/-- The core of a grid satisfies `Cᴴ C = |Core|`. -/
theorem core_conjTranspose_mul :
    G.coreᴴ * G.core = (Fintype.card G.Core : ℂ) • (1 : Matrix G.Core G.Core ℂ) := by
  by_cases empty : IsEmpty G.Core
  · ext a
    exact (IsEmpty.false a).elim
  have : Nonempty G.Core := not_isEmpty_iff.mp empty
  have card : (Fintype.card G.Core : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have right : G.core * ((Fintype.card G.Core : ℂ)⁻¹ • G.coreᴴ) = 1 := by
    rw [Matrix.mul_smul, G.hadamard, smul_smul, inv_mul_cancel₀ card, one_smul]
  have left := mul_eq_one_comm.mp right
  rw [Matrix.smul_mul] at left
  calc G.coreᴴ * G.core = (Fintype.card G.Core : ℂ) •
        ((Fintype.card G.Core : ℂ)⁻¹ • (G.coreᴴ * G.core)) := by
        rw [smul_smul, mul_inv_cancel₀ card, one_smul]
    _ = _ := by rw [left]

/-- The presentation of the transposed table. -/
def transpose : GridPresentation (transposeTable A) where
  Core := G.Core
  Axis := G.Axis
  leftCore := G.rightCore
  leftWord := G.rightWord
  rightCore := G.leftCore
  rightWord := G.leftWord
  left_onto := G.right_onto
  right_onto := G.left_onto
  scale := G.scale
  scale_ne_zero := G.scale_ne_zero
  leftPhase := G.rightPhase
  rightPhase := G.leftPhase
  leftPhase_torsion := G.rightPhase_torsion
  rightPhase_torsion := G.leftPhase_torsion
  core := G.coreᵀ
  core_torsion := fun a b => G.core_torsion b a
  hadamard := by
    ext a b
    have h := congrFun (congrFun G.core_conjTranspose_mul b) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
    rw [show (∑ k, G.core k a * star (G.core k b)) = ∑ k, star (G.core k b) * G.core k a from
      Finset.sum_congr rfl fun k _ => mul_comm _ _, h]
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [hab, Ne.symm hab, ↓reduceIte]
  axis := G.axis
  axis_ne_zero := G.axis_ne_zero
  axis_ne_one := G.axis_ne_one
  axis_ne_neg_one := G.axis_ne_neg_one
  entry := by
    intro y x
    change A x y = _
    rw [G.entry, wordFactor_comm, Matrix.transpose_apply]
    ring
  leftMoment := G.rightMoment
  rightMoment := G.leftMoment

end GridPresentation

end SymPlGH.Structure

end
