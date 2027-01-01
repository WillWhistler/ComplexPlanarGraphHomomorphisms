module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitSchur

/-!
# Matrices commuting with the units, the tags, the toggle and the parity of a gauge of type Q

See Section 17.

In the coordinates of a coherent matrix-unit gauge with a multiplicity number of two values (the bit), a matrix
commuting with the units and the tags is the identity on the rows and columns times a matrix on the bits of each tag
(`eq_of_comm_units`). If it also commutes with the parity of the bit and with an involutive toggle of the bit, it is
diagonal with an entry depending only on the tag (`eq_diagonal_of_comm_toggle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix

variable {ι G' Blk : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G'] [DecidableEq Blk] {B : ℕ}
  (fam : ι → G') (mult : ι → Fin 2) (row col : ι → Fin B)

/-- The toggle of the bit in gauge coordinates: the tag, the row and the column kept. -/
def bitToggle : Matrix ι ι ℂ := Matrix.of fun c' c =>
  if fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧ col c' = col c then 1 else 0

/-- The parity of the bit in gauge coordinates. -/
def bitParity : Matrix ι ι ℂ := diagonal fun c => (-1 : ℂ) ^ (mult c).val

variable {fam mult row col} {blkOf : G' → Blk × Blk}
  (hinj : ∀ c c', fam c = fam c' → mult c = mult c' → row c = row c' → col c = col c' → c = c')
  (hrows : ∀ c r, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = r ∧ col c' = col c)
  (hcols : ∀ c q, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = row c ∧ col c' = q)
  (W : Matrix ι ι ℂ)
  (hL : ∀ i r s, unitL fam mult row col blkOf i r s * W = W * unitL fam mult row col blkOf i r s)
  (hR : ∀ i r s, unitR fam mult row col blkOf i r s * W = W * unitR fam mult row col blkOf i r s)
  (hF : ∀ g, famProj fam g * W = W * famProj fam g)
  (hP : bitParity mult * W = W * bitParity mult)
  (hT : bitToggle fam mult row col * W = W * bitToggle fam mult row col)
  (hT2 : bitToggle fam mult row col * bitToggle fam mult row col = 1)

/-- Distinct elements of `Fin 2` differ by one. -/
theorem fin2_eq_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : a = b + 1 := by
  revert a b
  decide

include hP in
/-- A nonzero entry preserves the multiplicity bit. -/
theorem mult_eq_of_ne_zero {c' c : ι} (h : W c' c ≠ 0) : mult c' = mult c := by
  have e := congrFun (congrFun hP c') c
  simp only [bitParity, diagonal_mul, mul_diagonal] at e
  by_contra hne
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have h2 : W c' c = -W c' c := by
    rcases h01 (mult c') with h1 | h1 <;> rcases h01 (mult c) with h3 | h3
    · exact absurd (h1.trans h3.symm) hne
    · rw [h1, h3] at e
      simpa using e
    · rw [h1, h3] at e
      simpa using e.symm
    · exact absurd (h1.trans h3.symm) hne
  have h3 : (2 : ℂ) * W c' c = 0 := by
    rw [two_mul]
    nth_rewrite 2 [h2]
    exact add_neg_cancel _
  rcases mul_eq_zero.mp h3 with h4 | h4
  · norm_num at h4
  · exact h h4

include hT2 in
/-- Every coordinate has a toggled partner. -/
theorem exists_toggle (c : ι) :
    ∃ d, fam d = fam c ∧ mult d = mult c + 1 ∧ row d = row c ∧ col d = col c := by
  have e := congrFun (congrFun hT2 c) c
  rw [Matrix.mul_apply, one_apply_eq] at e
  by_contra hne
  simp only [not_exists, not_and] at hne
  have : ∑ d, bitToggle fam mult row col c d * bitToggle fam mult row col d c = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    have : bitToggle fam mult row col d c = 0 := by
      simp only [bitToggle, of_apply]
      split_ifs with hh
      · exact absurd hh.2.2.2 (hne d hh.1 hh.2.1 hh.2.2.1)
      · rfl
    rw [this, mul_zero]
  rw [this] at e
  exact zero_ne_one e

include hinj hrows hcols hL hR hF hP hT hT2 in
/-- **A matrix commuting with the units, the tags, the parity and an involutive toggle of the bit** is diagonal with
an entry depending only on the tag. -/
theorem eq_diagonal_of_comm_toggle : ∃ lam : G' → ℂ, W = diagonal fun c => lam (fam c) := by
  classical
  have hoff : ∀ c' c, c' ≠ c → W c' c = 0 := fun c' c hne => by
    by_contra h
    exact hne (hinj c' c (fam_eq_of_ne_zero W hF h) (mult_eq_of_ne_zero W hP h)
      (row_eq_of_ne_zero hinj hrows W hL h) (col_eq_of_ne_zero hinj hcols W hR h))
  have htog : ∀ c d, fam d = fam c → mult d = mult c + 1 → row d = row c → col d = col c → W c c = W d d := by
    intro c d h1 h2 h3 h4
    have e := congrFun (congrFun hT d) c
    rw [Matrix.mul_apply, Finset.sum_eq_single c, Matrix.mul_apply, Finset.sum_eq_single d] at e
    · have ht : bitToggle fam mult row col d c = 1 := by simp [bitToggle, h1, h2, h3, h4]
      rw [ht, one_mul, mul_one] at e
      exact e
    · intro x _ hx
      rw [hoff d x (Ne.symm hx), zero_mul]
    · simp
    · intro x _ hx
      rw [hoff x c hx, mul_zero]
    · simp
  have hsame : ∀ c d, fam c = fam d → W c c = W d d := by
    intro c d hf
    by_cases hm : mult c = mult d
    · exact apply_eq_of_aligned hinj hrows hcols W hL hR rfl rfl hf hm hm rfl rfl rfl rfl
    · obtain ⟨c₁, h1, h2, h3, h4⟩ := exists_toggle hT2 c
      rw [htog c c₁ h1 h2 h3 h4]
      have hm' : mult c₁ = mult d := by rw [h2, fin2_eq_add_one_of_ne (Ne.symm hm)]
      exact apply_eq_of_aligned hinj hrows hcols W hL hR rfl rfl (h1.trans hf) hm' hm' rfl rfl rfl rfl
  refine ⟨fun g => if h : ∃ c, fam c = g then W h.choose h.choose else 0, ?_⟩
  ext c' c
  by_cases hc : c' = c
  · subst hc
    have hex : ∃ x, fam x = fam c' := ⟨c', rfl⟩
    simp only [diagonal_apply_eq, hex, ↓reduceDIte]
    exact hsame _ _ hex.choose_spec.symm
  · rw [hoff c' c hc, diagonal_apply_ne _ hc]

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
