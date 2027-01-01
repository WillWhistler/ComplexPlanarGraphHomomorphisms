module

public import SymPlGH.Evaluation.Ordinary.OddStrand

/-!
# The neutral passage of a state on the even pair: the coefficients

See Section 17. For a unit state `t` of the even pair `Y = A A`,
the strand passes `t` by the cabled four-cycle `c = c_(A, A A)`, and `W := c (1 ⊗ t)` has blocks
`W_y` (`y` a coordinate of `Y`): `W x = Σ_y y ⊗ W_y x`. Then
* `W` is an isometry (`stateW_isometry`), from the unitarity of the cable;
* `Σ_y W_y W_y* = I` (`stateW_unital`), from the unitarity of the rotated four-cycle (the mate of
  `R` is `R*`, `four_mate`);
* `W_y η = t_y η` (`stateW_anchor`), the unit flip of `η` through the cable;
* `Σ_y W_y = (Σ_y t_y) I` (`stateW_sum`), the passage of `η ⊗ η`.
The pair cable is unitary (`pairCable_unitary`, as two crossings) and so is its mate
(`cableMate_unitary`, as two conjugate crossings).
These are the inputs of the anchored expectation of the passage of a state (Section 17).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n)

/-- The conjugate four-cycle is the four-cycle read on rotated ports. -/
theorem four_conj_rot (d e a b : Fin n) :
    star (fourCycle D (d, e) (a, b)) = fourCycle D (d, a) (e, b) := by
  simp only [fourCycle, star_div₀, star_mul', star_star, star_natCast]
  ring

/-- The strand passing the even pair (the cabled four-cycle `c_(A, A A)`):
`((y₁, y₂), e') ← (e, (x₁, x₂))`. -/
def pairCable : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  fun o i => ∑ e₁, fourCycle D (o.1.1, e₁) (i.1, i.2.1) * fourCycle D (o.1.2, o.2) (e₁, i.2.2)

/-- The passage of a state `t` of the even pair: `W x = c (x ⊗ t)`. -/
def stateW (t : Fin n × Fin n → ℂ) : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ :=
  fun o e => ∑ x, pairCable D o (e, x) * t x

/-- The sums of the four-cycle over its first output: `Σ_d R((d, e'), (a, b)) = [e' = a]`. -/
theorem four_sum_out (e' a b : Fin n) :
    ∑ d, fourCycle D (d, e') (a, b) = if e' = a then 1 else 0 := by
  have hn := D.n_ne_zero
  have e : ∀ d, fourCycle D (d, e') (a, b) =
      (D.H a b * star (D.H e' b) / n) * (D.H d e' * star (D.H d a)) := fun d => by
    simp only [fourCycle]; ring
  simp only [e, ← Finset.mul_sum, H_cols]
  split_ifs with h
  · subst h
    field_simp
    exact D.entry_unit e' b
  · simp

/-- The first crossing of the pair cable. -/
def cableFirst : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ :=
  (fourCycle D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm

/-- The second crossing of the pair cable. -/
def cableSecond : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D).submatrix (Equiv.prodAssoc _ _ _) id

/-- The pair cable is the second cable factor after the first. -/
theorem pairCable_eq : pairCable D = cableSecond D * cableFirst D := by
  ext ⟨⟨y₁, y₂⟩, e'⟩ ⟨e, x₁, x₂⟩
  simp only [pairCable, cableSecond, cableFirst, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The first cable factor is unitary. -/
theorem cableFirst_unitary : (cableFirst D)ᴴ * cableFirst D = 1 := by
  rw [cableFirst, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, fourCycle_unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- The second cable factor is unitary. -/
theorem cableSecond_unitary : (cableSecond D)ᴴ * cableSecond D = 1 := by
  rw [cableSecond, Matrix.conjTranspose_submatrix,
    show ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D)ᴴ.submatrix id (Equiv.prodAssoc _ _ _) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D).submatrix (Equiv.prodAssoc _ _ _) id =
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D)ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D)).submatrix id id from
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _) _,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, fourCycle_unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  rfl

/-- **The pair cable is unitary.** -/
theorem pairCable_unitary : (pairCable D)ᴴ * pairCable D = 1 := by
  rw [pairCable_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cableSecond D)ᴴ, cableSecond_unitary, Matrix.one_mul, cableFirst_unitary]

/-- The conjugate four-cycle is unitary. -/
theorem fourConj_unitary : ((fourCycle D).map star)ᴴ * (fourCycle D).map star = 1 := by
  ext i j
  have h := congrFun (congrFun (fourCycle_unitary D) i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at h ⊢
  have e : ∑ k, fourCycle D k i * star (fourCycle D k j) =
      star (∑ k, star (fourCycle D k i) * fourCycle D k j) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul', star_star, mul_comm]
  rw [e, h]
  simp [Matrix.one_apply]

/-- The mate of the pair cable: the probe ends bent, `((y₁, y₂), e) ← (e', (x₁, x₂))`. -/
def cableMate : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  fun o i => pairCable D ((o.1.1, o.1.2), i.1) (o.2, i.2)

/-- The first crossing of the mate (with the second strand). -/
def mateFirst : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ :=
  fun o i => if o.1 = i.2.1 then star (fourCycle D (o.2.1, o.2.2) (i.1, i.2.2)) else 0

/-- The second crossing of the mate (with the first strand). -/
def mateSecond : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ :=
  fun o i => if o.1.2 = i.2.1 then star (fourCycle D (o.1.1, o.2) (i.2.2, i.1)) else 0

/-- The cable mate is the second mate factor after the first. -/
theorem cableMate_eq : cableMate D = mateSecond D * mateFirst D := by
  ext ⟨⟨y₁, y₂⟩, e⟩ ⟨e', x₁, x₂⟩
  simp only [cableMate, pairCable, mateSecond, mateFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, four_conj_rot]


/-- Reordering the input of the first mate crossing. -/
def mateIn : Fin n × (Fin n × Fin n) ≃ Fin n × (Fin n × Fin n) where
  toFun i := (i.2.1, (i.1, i.2.2))
  invFun i := (i.2.1, (i.1, i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first mate factor is the conjugate four-cycle on the second rail, reindexed. -/
theorem mateFirst_eq : mateFirst D =
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D).map star).submatrix id (mateIn (n := n)) := by
  ext ⟨x₁', y₂, f⟩ ⟨e', x₁, x₂⟩
  simp [mateFirst, mateIn, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The first mate factor is unitary. -/
theorem mateFirst_unitary : (mateFirst D)ᴴ * mateFirst D = 1 := by
  rw [mateFirst_eq, Matrix.conjTranspose_submatrix,
    show ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D).map star)ᴴ.submatrix (mateIn (n := n)) id *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D).map star).submatrix id (mateIn (n := n)) =
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D).map star)ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D).map star)).submatrix mateIn mateIn from
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, fourConj_unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- Reordering the input of the second mate crossing. -/
def mateIn₂ : Fin n × (Fin n × Fin n) ≃ (Fin n × Fin n) × Fin n where
  toFun i := ((i.2.2, i.1), i.2.1)
  invFun p := (p.1.2, (p.2, p.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reordering the output of the second mate crossing. -/
def mateOut₂ : (Fin n × Fin n) × Fin n ≃ (Fin n × Fin n) × Fin n where
  toFun o := ((o.1.1, o.2), o.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second mate factor is the conjugate four-cycle on the first rail, reindexed. -/
theorem mateSecond_eq : mateSecond D =
    ((fourCycle D).map star ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix (mateOut₂ (n := n))
      (mateIn₂ (n := n)) := by
  ext ⟨⟨y₁, y₂⟩, e⟩ ⟨x₁, y₂', f⟩
  simp [mateSecond, mateIn₂, mateOut₂, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]

/-- The second mate factor is unitary. -/
theorem mateSecond_unitary : (mateSecond D)ᴴ * mateSecond D = 1 := by
  rw [mateSecond_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, fourConj_unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- **The mate of the pair cable is unitary.** -/
theorem cableMate_unitary : (cableMate D)ᴴ * cableMate D = 1 := by
  rw [cableMate_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mateSecond D)ᴴ, mateSecond_unitary, Matrix.one_mul, mateFirst_unitary]


/-- The state `t` beside the strand: `e ↦ e ⊗ t`. -/
def stateCol (t : Fin n × Fin n → ℂ) : Matrix (Fin n × (Fin n × Fin n)) (Fin n) ℂ :=
  fun i e => if i.1 = e then t i.2 else 0

/-- The column of a unit state is an isometry. -/
theorem stateCol_isometry {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (stateCol t)ᴴ * stateCol t = 1 := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stateCol, Fintype.sum_prod_type,
    star_ite_odd, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.one_apply]
  by_cases h : e₁ = e₂
  · subst h; simp [← ht, Fintype.sum_prod_type]
  · simp [h, Ne.symm h]

/-- The passage of a state on the even pair is the pair cable applied to the state column. -/
theorem stateW_eq (t : Fin n × Fin n → ℂ) : stateW D t = pairCable D * stateCol t := by
  ext o e
  simp only [stateW, stateCol, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **`W` is an isometry.** -/
theorem stateW_isometry {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (stateW D t)ᴴ * stateW D t = 1 := by
  rw [stateW_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pairCable D)ᴴ,
    pairCable_unitary, Matrix.one_mul, stateCol_isometry ht]

/-- The mate of `W`: `((y, e), e') ↦ W((y, e'), e)`. -/
def stateWm (t : Fin n × Fin n → ℂ) : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ :=
  fun o e' => stateW D t (o.1, e') o.2

/-- The mate passage of a state is the cable mate applied to the state column. -/
theorem stateWm_eq (t : Fin n × Fin n → ℂ) : stateWm D t = cableMate D * stateCol t := by
  ext o e'
  simp only [stateWm, stateW, cableMate, stateCol, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **`Σ_y W_y W_y* = I`**, from the unitarity of the mate of the cable. -/
theorem stateW_unital {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) (e' e'' : Fin n) :
    ∑ y, ∑ e, stateW D t (y, e') e * star (stateW D t (y, e'') e) = if e' = e'' then 1 else 0 := by
  have h : (cableMate D * stateCol t)ᴴ * (cableMate D * stateCol t) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cableMate D)ᴴ,
      cableMate_unitary, Matrix.one_mul, stateCol_isometry ht]
  rw [← stateWm_eq] at h
  have h' := congrFun (congrFun h e') e''
  rw [Matrix.one_apply] at h'
  have e : ∑ y, ∑ e, stateW D t (y, e') e * star (stateW D t (y, e'') e) =
      star (∑ y, ∑ e, star (stateW D t (y, e') e) * stateW D t (y, e'') e) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [star_mul', star_star, mul_comm]
  have h'' : ∑ y, ∑ e, star (stateW D t (y, e') e) * stateW D t (y, e'') e =
      if e' = e'' then 1 else 0 := by
    have h3 := h'
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h3
    simpa only [Matrix.conjTranspose_apply, stateWm] using h3
  rw [e, h'']
  split_ifs <;> simp


/-- The pair cable at fixed outer indices, summed over the incoming strand index. -/
theorem pairCable_sum_in (y₁ y₂ e' x₁ x₂ : Fin n) :
    ∑ e, pairCable D ((y₁, y₂), e') (e, (x₁, x₂)) =
      if y₁ = x₁ ∧ y₂ = x₂ then 1 else 0 := by
  simp only [pairCable]
  rw [Finset.sum_comm]
  have h1 : ∀ f, ∑ e, fourCycle D (y₁, f) (e, x₁) * fourCycle D (y₂, e') (f, x₂) =
      (if y₁ = x₁ then 1 else 0) * fourCycle D (y₂, e') (f, x₂) := fun f => by
    rw [← Finset.sum_mul, fourCycle_unit_left]
  simp only [h1, ← Finset.mul_sum, fourCycle_unit_left]
  split_ifs <;> simp_all

/-- **The unit flip through the cable**: `W_y η = t_y η`. -/
theorem stateW_anchor (t : Fin n × Fin n → ℂ) (y : Fin n × Fin n) (e' : Fin n) :
    ∑ e, stateW D t (y, e') e = t y := by
  obtain ⟨y₁, y₂⟩ := y
  simp only [stateW]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [pairCable_sum_in, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The pair cable summed over the outgoing pair. -/
theorem pairCable_sum_out (e' e x₁ x₂ : Fin n) :
    ∑ y₁, ∑ y₂, pairCable D ((y₁, y₂), e') (e, (x₁, x₂)) = if e' = e then 1 else 0 := by
  simp only [pairCable]
  have h : ∀ y₁, ∑ y₂, ∑ f, fourCycle D (y₁, f) (e, x₁) * fourCycle D (y₂, e') (f, x₂) =
      ∑ f, fourCycle D (y₁, f) (e, x₁) * (if e' = f then 1 else 0) := fun y₁ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, four_sum_out]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact four_sum_out D e' e x₁


/-- **The passage of `η ⊗ η`**: `Σ_y W_y = (Σ_y t_y) I`. -/
theorem stateW_sum (t : Fin n × Fin n → ℂ) (e' e : Fin n) :
    ∑ y₁, ∑ y₂, stateW D t ((y₁, y₂), e') e = (∑ x, t x) * if e' = e then 1 else 0 := by
  simp only [stateW]
  have key : ∀ x : Fin n × Fin n, ∑ y₁, ∑ y₂, pairCable D ((y₁, y₂), e') (e, x) * t x =
      (if e' = e then 1 else 0) * t x := fun x => by
    rw [← pairCable_sum_out D e' e x.1 x.2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
  calc _ = ∑ y₁, ∑ x, ∑ y₂, pairCable D ((y₁, y₂), e') (e, x) * t x :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ y₁, ∑ y₂, pairCable D ((y₁, y₂), e') (e, x) * t x := Finset.sum_comm
    _ = _ := by
        simp only [key, ← Finset.mul_sum]
        ring

end SymPlGH.Evaluation.Ordinary
