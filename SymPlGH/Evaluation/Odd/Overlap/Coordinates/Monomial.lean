module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.SiteCoords

/-!
# Shift–clock monomials in coordinates

See Section 15.

On one spin space with coordinates `C : SiteCoords`, a matrix `X` is the monomial `(s, κ, ℓ)`
when `X_{k k'} = κ ζ^{⟨ℓ, coord k'⟩}` if `coord k = coord k' + s` and `0` otherwise
(`SMon`). Basis elements in the new basis are monomials (`smon_basis`), so is the grading
(`smon_grading`), and products of monomials are monomials (`SMon.mul`). A unitary monomial has
`|κ| = 1` (`SMon.norm_one`).

On words the coordinates are concatenated in `ℕ → ZMod M` (`joinG`, `headG`, `tailG`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix

/-- The pairing `⟨ℓ, x⟩ = ∑ ℓ_i x_i`. -/
def dotM {n M : ℕ} (ℓ x : Fin n → ZMod M) : ZMod M := ∑ i, ℓ i * x i

/-- The modular dot product is additive in its second argument. -/
theorem dotM_add_right {n M : ℕ} (ℓ x y : Fin n → ZMod M) :
    dotM ℓ (x + y) = dotM ℓ x + dotM ℓ y := by
  simp only [dotM, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The pairing `dotM` is additive in its first argument. -/
theorem dotM_add_left {n M : ℕ} (ℓ ℓ' x : Fin n → ZMod M) :
    dotM (ℓ + ℓ') x = dotM ℓ x + dotM ℓ' x := by
  simp only [dotM, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The pairing `dotM` with zero is zero. -/
theorem dotM_zero_right {n M : ℕ} (ℓ : Fin n → ZMod M) : dotM ℓ 0 = 0 := by simp [dotM]

/-- The modular dot product commutes with natural multiples in its first argument. -/
theorem dotM_nsmul_left {n M : ℕ} (k : ℕ) (ℓ x : Fin n → ZMod M) :
    dotM (k • ℓ) x = k • dotM ℓ x := by
  simp only [dotM, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- The pairing as an additive map in the second argument. -/
def dotHom {n M : ℕ} (ℓ : Fin n → ZMod M) : (Fin n → ZMod M) →+ ZMod M where
  toFun := dotM ℓ
  map_zero' := dotM_zero_right ℓ
  map_add' := dotM_add_right ℓ

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}
  {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {u : D → Matrix r r ℂ} {deg : D → ZMod 2} {M : ℕ} [NeZero M]

/-- `X` is the monomial with shift `s`, scalar `κ` and character `ζ^{⟨ℓ, ·⟩}`. -/
def SMon (C : SiteCoords u par deg M) (X : Matrix r r ℂ) (s : Fin C.rank → ZMod M) (κ : ℂ)
    (ℓ : Fin C.rank → ZMod M) : Prop :=
  ∀ k k', X k k' = if C.coord k = C.coord k' + s then κ * ex M (dotM ℓ (C.coord k')) else 0

variable (C : SiteCoords u par deg M)

/-- Each basis element is a shift-clock monomial in the coordinates. -/
theorem smon_basis (g : D) :
    SMon C (C.matᴴ * u g * C.mat) (C.shift g) (C.κ g) (C.form g) := fun k k' => by
  rw [C.monomial g k k']
  rfl

/-- The grading `diag (-1)^{δ par'}` is a monomial. -/
theorem smon_grading (hM : 2 ∣ M) (δ : ZMod 2) :
    SMon C (diagonal fun k => Algebra.Super.sgn (δ * C.par' k)) 0 (ex M (δ.val • C.signC))
      (δ.val • C.signE) := by
  intro k k'
  rw [add_zero, diagonal_apply]
  simp only [C.inj.eq_iff]
  split_ifs with h
  · subst h
    rw [dotM_nsmul_left, ← ex_add, ← smul_add]
    have hs := C.sign k
    unfold dotM
    rw [← hs]
    rcases Algebra.Super.zmod2_cases δ with e | e <;> rw [e]
    · simp [Algebra.Super.sgn_zero, ex_zero]
    · rw [one_mul, ZMod.val_one, one_smul]
      rw [show ((M / 2 : ℕ) : ZMod M) * ((C.par' k).val : ZMod M) =
          ((M / 2 : ℕ) : ZMod M) * (((C.par' k).val : ℕ) : ZMod M) from rfl, ex_half_mul hM]
      rcases Algebra.Super.zmod2_cases (C.par' k) with e2 | e2 <;> rw [e2]
      · simp [Algebra.Super.sgn_zero]
      · rw [Algebra.Super.sgn_one, ZMod.val_one, pow_one]
  · rfl

/-- Products of shift-clock monomials are shift-clock monomials. -/
theorem SMon.mul {X Y : Matrix r r ℂ} {s₁ s₂ : Fin C.rank → ZMod M} {κ₁ κ₂ : ℂ}
    {ℓ₁ ℓ₂ : Fin C.rank → ZMod M} (hX : SMon C X s₁ κ₁ ℓ₁) (hY : SMon C Y s₂ κ₂ ℓ₂)
    (hs₂ : s₂ ∈ C.H) :
    SMon C (X * Y) (s₁ + s₂) (κ₁ * κ₂ * ex M (dotM ℓ₁ s₂)) (ℓ₁ + ℓ₂) := by
  intro k k''
  obtain ⟨k₀, hk₀⟩ := (C.mem_h _).mp (C.H.add_mem ((C.mem_h _).mpr ⟨k'', rfl⟩) hs₂)
  rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
  · rw [hX, hY, if_true_of hk₀, hk₀, dotM_add_right, ex_add, dotM_add_left, ex_add]
    have cond : C.coord k = C.coord k'' + s₂ + s₁ ↔ C.coord k = C.coord k'' + (s₁ + s₂) := by
      rw [add_assoc, add_comm s₂ s₁]
    by_cases h : C.coord k = C.coord k'' + s₂ + s₁
    · rw [if_true_of h, if_true_of (cond.mp h)]; ring
    · rw [if_false_of h, if_false_of (fun h' => h (cond.mpr h')), zero_mul]
  · intro k' _ hk'
    rw [hY, if_false_of (fun h => hk' (C.inj (h.trans hk₀.symm))), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A unitary monomial has a scalar of modulus one. -/
theorem SMon.norm_one [Nonempty r] {X : Matrix r r ℂ} {s : Fin C.rank → ZMod M} {κ : ℂ}
    {ℓ : Fin C.rank → ZMod M} (hX : SMon C X s κ ℓ) (hs : s ∈ C.H) (hu : Xᴴ * X = 1) :
    star κ * κ = 1 := by
  obtain ⟨k'⟩ := ‹Nonempty r›
  obtain ⟨k₀, hk₀⟩ := (C.mem_h _).mp (C.H.add_mem ((C.mem_h _).mpr ⟨k', rfl⟩) hs)
  have e := congrFun (congrFun hu k') k'
  rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_single k₀] at e
  · rw [conjTranspose_apply, hX, if_true_of hk₀, star_mul] at e
    have := star_ex_mul_ex (dotM ℓ (C.coord k'))
    linear_combination e - (star κ * κ) * this + (star κ * κ - star κ * κ) * this
  · intro k _ hk
    rw [conjTranspose_apply, hX, if_false_of (fun h => hk (C.inj (h.trans hk₀.symm))), star_zero,
      zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The scalar of a basis element in the new basis has modulus one. -/
theorem SiteCoords.κ_norm [Nonempty r] (g : D) (hu : (u g)ᴴ * u g = 1) :
    star (C.κ g) * C.κ g = 1 := by
  apply (smon_basis C g).norm_one C (C.shift_mem g)
  have hB : C.mat * C.matᴴ = 1 := mul_eq_one_comm.mp C.unitary
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc C.matᴴ * ((u g)ᴴ * C.mat) * (C.matᴴ * u g * C.mat)
      = C.matᴴ * (u g)ᴴ * (C.mat * C.matᴴ) * u g * C.mat := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hB, Matrix.mul_one, Matrix.mul_assoc C.matᴴ, hu, Matrix.mul_one, C.unitary]

/-- The grading in the new basis is the grading of the new parities. -/
theorem SiteCoords.grading_conj (e : ZMod 2) :
    C.matᴴ * diagonal (fun i => Algebra.Super.sgn (e * par i)) * C.mat =
      diagonal fun k => Algebra.Super.sgn (e * C.par' k) := by
  ext k k'
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [mul_diagonal, conjTranspose_apply]
  have step : ∀ i, star (C.mat i k) * Algebra.Super.sgn (e * par i) * C.mat i k' =
      Algebra.Super.sgn (e * C.par' k') * (star (C.mat i k) * C.mat i k') := by
    intro i
    by_cases h : C.mat i k' = 0
    · rw [h]; ring
    · rw [C.homogeneous i k' h]; ring
  rw [Finset.sum_congr rfl fun i _ => step i, ← Finset.mul_sum]
  have := congrFun (congrFun C.unitary k) k'
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [conjTranspose_apply] at this
  rw [this]
  split_ifs with h
  · subst h; rw [mul_one]
  · rw [mul_zero]

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
