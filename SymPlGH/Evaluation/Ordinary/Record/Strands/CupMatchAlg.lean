module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic
public import SymPlGH.Core.AlgebraicHermitianProjectionCoordinates
public import SymPlGH.Even.Direct.LetterCoordinates

/-!
# Orthonormal bases matched by a unitary pairing

See Section 17. A cup of a letter pairs the coordinates of `x*` at `(a, b)`
with those of `x` at `(b, a)` by a unitary matrix `c`. Given an orthonormal basis `W` on the second space, the basis
`V = P_π W̄ cᴴ` on the first (`partnerGauge`, for a bijection `π` of the coordinates, `matchMat`) is orthonormal and
turns the pairing into the matching of `π`: `V c Wᵀ = P_π` (`partnerGauge_cup`), and the transposed pairing into the
transposed matching (`partnerGauge_cup_rev`). When the pairing carries a family of projections diagonal in `W` to the
transposed family through an involution of the indices, `V` diagonalizes the family on the first space
(`partnerGauge_diag`). On a space paired with itself by a symmetric unitary pairing supported on an involution of the
coordinates of `W`, phases of modulus one on the coordinates turn the pairing into the matching of the involution
(`exists_selfPhase`). Algebraic data give algebraic bases.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

section Match

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The matrix of a bijection of coordinates.** -/
def matchMat (π : α ≃ β) : Matrix β α ℂ := fun j i => if j = π i then 1 else 0

omit [Fintype α] [DecidableEq α] [Fintype β] in
/-- The adjoint of a matching matrix is its transpose. -/
theorem matchMat_conjTranspose (π : α ≃ β) : (matchMat π)ᴴ = (matchMat π).transpose := by
  ext i j
  simp only [matchMat, conjTranspose_apply, transpose_apply]
  split_ifs <;> simp

omit [Fintype α] in
/-- The matching matrix is an isometry. -/
theorem matchMat_conjTranspose_mul (π : α ≃ β) : (matchMat π)ᴴ * matchMat π = 1 := by
  ext i i'
  simp only [matchMat_conjTranspose, Matrix.mul_apply, transpose_apply, matchMat, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (π i')]
  simp only [Finset.mem_univ, ↓reduceIte, π.injective.eq_iff]
  exact if_congr eq_comm rfl rfl

omit [DecidableEq α] [Fintype β] in
/-- The matching matrix is a coisometry. -/
theorem matchMat_mul_conjTranspose (π : α ≃ β) : matchMat π * (matchMat π)ᴴ = 1 := by
  ext j j'
  simp only [matchMat_conjTranspose, Matrix.mul_apply, transpose_apply, matchMat, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (π.symm j)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    by_cases h : j = j'
    · simp [h]
    · simp [h, Ne.symm h]
  · intro i _ hi
    rw [ite_eq_right fun e => hi (by rw [e, Equiv.symm_apply_apply])]
  · simp

omit [Fintype α] [DecidableEq α] in
/-- The matrices of bijections compose as the bijections. -/
theorem matchMat_mul {γ : Type} [Fintype γ] [DecidableEq γ] (π₁ : β ≃ γ) (π₂ : α ≃ β) :
    matchMat π₁ * matchMat π₂ = matchMat (π₂.trans π₁) := by
  ext k i
  simp only [Matrix.mul_apply, matchMat, mul_ite, mul_one, mul_zero, Equiv.trans_apply]
  rw [Finset.sum_ite_eq' Finset.univ (π₂ i)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact if_congr Iff.rfl rfl rfl

/-- The transpose of a unitary matrix is unitary. -/
theorem transpose_unitary (c : Matrix β α ℂ) (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) :
    (cᵀ)ᴴ * cᵀ = 1 ∧ cᵀ * (cᵀ)ᴴ = 1 := by
  have e : (cᵀ)ᴴ = (cᴴ)ᵀ := by ext i j; simp
  rw [e, ← transpose_mul, ← transpose_mul, hc.2, hc.1, transpose_one, transpose_one]
  exact ⟨rfl, rfl⟩

/-- **A unitary pairing joins coordinate sets of equal size.** -/
theorem card_eq_of_unitary (c : Matrix β α ℂ) (h1 : cᴴ * c = 1) (h2 : c * cᴴ = 1) :
    Fintype.card α = Fintype.card β := by
  have e1 : Fintype.card α ≤ Fintype.card β := by
    have := rank_mul_le_left cᴴ c
    rw [h1, rank_one] at this
    exact this.trans (rank_le_card_width cᴴ)
  have e2 : Fintype.card β ≤ Fintype.card α := by
    have := rank_mul_le_left c cᴴ
    rw [h2, rank_one] at this
    exact this.trans (rank_le_card_width c)
  omega

/-- **The basis of the partner coordinates across a pairing**: `P_π W̄ cᴴ`. -/
def partnerGauge (π : α ≃ β) (W : Matrix α α ℂ) (c : Matrix β α ℂ) : Matrix β β ℂ :=
  matchMat π * W.map star * cᴴ

omit [Fintype α] [DecidableEq α] in
/-- The adjoint of the entrywise conjugate is the transpose. -/
theorem map_star_conjTranspose (W : Matrix α α ℂ) : (W.map star)ᴴ = Wᵀ := by
  ext i j
  simp

omit [Fintype α] in
/-- The identity matrix is real. -/
theorem star_one_apply (i j : α) : star ((1 : Matrix α α ℂ) i j) = (1 : Matrix α α ℂ) i j := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- For a coisometry `W`, the conjugate of `W` times its transpose is the identity. -/
theorem map_star_mul_transpose (W : Matrix α α ℂ) (hW : W * Wᴴ = 1) : W.map star * Wᵀ = 1 := by
  ext i j
  have h := congrArg star (congrFun (congrFun hW i) j)
  rw [star_one_apply] at h
  rw [← h]
  simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star, map_apply, transpose_apply]

/-- For an isometry `W`, the transpose of `W` times its conjugate is the identity. -/
theorem transpose_mul_map_star (W : Matrix α α ℂ) (hW : Wᴴ * W = 1) : Wᵀ * W.map star = 1 := by
  ext i j
  have h := congrArg star (congrFun (congrFun hW i) j)
  rw [star_one_apply] at h
  rw [← h]
  simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star, map_apply, transpose_apply]

/-- The partner gauge of unitary data is unitary. -/
theorem partnerGauge_unitary (π : α ≃ β) (W : Matrix α α ℂ) (c : Matrix β α ℂ)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) :
    (partnerGauge π W c)ᴴ * partnerGauge π W c = 1 ∧ partnerGauge π W c * (partnerGauge π W c)ᴴ = 1 := by
  simp only [partnerGauge, conjTranspose_mul, conjTranspose_conjTranspose, map_star_conjTranspose]
  refine ⟨?_, ?_⟩
  · calc c * (Wᵀ * (matchMat π)ᴴ) * (matchMat π * W.map star * cᴴ)
        = c * Wᵀ * ((matchMat π)ᴴ * matchMat π) * W.map star * cᴴ := by simp only [Matrix.mul_assoc]
      _ = c * (Wᵀ * W.map star) * cᴴ := by rw [matchMat_conjTranspose_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [transpose_mul_map_star W hW.1, Matrix.mul_one, hc.2]
  · calc matchMat π * W.map star * cᴴ * (c * (Wᵀ * (matchMat π)ᴴ))
        = matchMat π * W.map star * (cᴴ * c) * Wᵀ * (matchMat π)ᴴ := by simp only [Matrix.mul_assoc]
      _ = matchMat π * (W.map star * Wᵀ) * (matchMat π)ᴴ := by rw [hc.1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [map_star_mul_transpose W hW.2, Matrix.mul_one, matchMat_mul_conjTranspose]

/-- **The partner basis turns the pairing into the matching.** -/
theorem partnerGauge_cup (π : α ≃ β) (W : Matrix α α ℂ) (c : Matrix β α ℂ) (hW : W * Wᴴ = 1)
    (hc : cᴴ * c = 1) : partnerGauge π W c * c * Wᵀ = matchMat π := by
  simp only [partnerGauge]
  calc matchMat π * W.map star * cᴴ * c * Wᵀ = matchMat π * W.map star * (cᴴ * c) * Wᵀ := by
        simp only [Matrix.mul_assoc]
    _ = matchMat π := by rw [hc, Matrix.mul_one, Matrix.mul_assoc, map_star_mul_transpose W hW, Matrix.mul_one]

/-- **The partner basis turns the transposed pairing into the transposed matching.** -/
theorem partnerGauge_cup_rev (π : α ≃ β) (W : Matrix α α ℂ) (c : Matrix β α ℂ) (hW : W * Wᴴ = 1)
    (hc : cᴴ * c = 1) : W * cᵀ * (partnerGauge π W c)ᵀ = (matchMat π)ᵀ := by
  have h := congrArg Matrix.transpose (partnerGauge_cup π W c hW hc)
  simp only [transpose_mul, transpose_transpose] at h
  rw [← h]
  simp only [Matrix.mul_assoc]

/-- **The partner basis diagonalizes a family carried across the pairing**: when the pairing carries the family on
the first space to the transposed family on the second through an involution of the indices, and `W` diagonalizes
the family on the second space with indices `fam`, the partner basis diagonalizes the family on the first space with
the indices of the partners, carried by the involution. -/
theorem partnerGauge_diag {G : Type} [DecidableEq G] (π : α ≃ β) (W : Matrix α α ℂ) (c : Matrix β α ℂ)
    (hc : cᴴ * c = 1) (ι : G → G) (hι : Function.Involutive ι) (Tα : G → Matrix α α ℂ) (Tβ : G → Matrix β β ℂ)
    (fam : α → G) (hdiag : ∀ h, W * Tα h * Wᴴ = diagonal fun i => if fam i = h then 1 else 0)
    (hcomm : ∀ g, Tβ g * c = c * (Tα (ι g))ᵀ) (g : G) :
    partnerGauge π W c * Tβ g * (partnerGauge π W c)ᴴ =
      diagonal fun j => if ι (fam (π.symm j)) = g then 1 else 0 := by
  have hT : cᴴ * Tβ g * c = (Tα (ι g))ᵀ := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hc, Matrix.one_mul]
  have hW' : W.map star * (Tα (ι g))ᵀ * Wᵀ = diagonal fun i => if fam i = ι g then (1 : ℂ) else 0 := by
    have h := congrArg Matrix.transpose (hdiag (ι g))
    simp only [transpose_mul, diagonal_transpose] at h
    rw [← h]
    have e : (Wᴴ)ᵀ = W.map star := by ext i j; simp
    rw [e, Matrix.mul_assoc]
  simp only [partnerGauge, conjTranspose_mul, conjTranspose_conjTranspose, map_star_conjTranspose]
  calc matchMat π * W.map star * cᴴ * Tβ g * (c * (Wᵀ * (matchMat π)ᴴ))
      = matchMat π * (W.map star * (cᴴ * Tβ g * c) * Wᵀ) * (matchMat π)ᴴ := by simp only [Matrix.mul_assoc]
    _ = matchMat π * (diagonal fun i => if fam i = ι g then (1 : ℂ) else 0) * (matchMat π)ᴴ := by rw [hT, hW']
    _ = diagonal fun j => if ι (fam (π.symm j)) = g then 1 else 0 := by
      ext j j'
      simp only [matchMat_conjTranspose, Matrix.mul_apply, transpose_apply, diagonal_apply, matchMat, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single (π.symm j')]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        rw [Finset.sum_eq_single (π.symm j')]
        · have hiff : fam (π.symm j') = ι g ↔ ι (fam (π.symm j')) = g :=
            ⟨fun e => by rw [e, hι g], fun e => by rw [← e, hι]⟩
          by_cases h : j = j'
          · subst h
            simp only [Equiv.apply_symm_apply, ↓reduceIte, if_congr hiff rfl rfl]
          · simp [h]
        · intro i _ hi
          split_ifs <;> simp_all
        · simp
      · intro i _ hi
        rw [ite_eq_right fun e => hi (by rw [e, Equiv.symm_apply_apply])]
      · simp

end Match

section Self

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **A unitary matrix with one nonzero entry in a row has an entry of modulus one there.** -/
theorem normSq_entry_of_unitary (c : Matrix α α ℂ) (hu : c * cᴴ = 1) (p : α → α)
    (hsupp : ∀ i j, c i j ≠ 0 → j = p i) (i : α) : c i (p i) * star (c i (p i)) = 1 := by
  have h := congrFun (congrFun hu i) i
  rw [one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single (p i)] at h
  · simpa using h
  · intro j _ hj
    have : c i j = 0 := by
      by_contra hne
      exact hj (hsupp i j hne)
    simp [this]
  · simp

/-- **Phases turning a symmetric unitary pairing supported on an involution into its matching**: on a space paired
with itself by a symmetric unitary matrix whose entries vanish off the graph of an involution, there are phases of
modulus one with `D c D` the matrix of the involution; for algebraic entries the phases are algebraic. -/
theorem exists_selfPhase (c : Matrix α α ℂ) (hu : c * cᴴ = 1) (hsym : cᵀ = c) (p : α → α)
    (hp : Function.Involutive p) (hsupp : ∀ i j, c i j ≠ 0 → j = p i) :
    ∃ d : α → ℂ, (∀ i, d i * star (d i) = 1) ∧ ((∀ i j, c i j ∈ algNum) → ∀ i, d i ∈ algNum) ∧
      diagonal d * c * diagonal d = fun i j => if j = p i then 1 else 0 := by
  classical
  have hn := normSq_entry_of_unitary c hu p hsupp
  have hne : ∀ i, c i (p i) ≠ 0 := fun i h0 => by
    have := hn i
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hs : ∀ i j, c j i = c i j := fun i j => by
    have := congrFun (congrFun hsym i) j
    rwa [transpose_apply] at this
  have hsq : ∀ z : ℂ, ∃ w : ℂ, w * w = z := fun z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
    exact ⟨w, by rw [← hw, pow_two]⟩
  let e := Fintype.equivFin α
  let d : α → ℂ := fun i =>
    if (e i : ℕ) < e (p i) then 1 else if (e (p i) : ℕ) < e i then (c (p i) i)⁻¹ else (hsq (c i i)⁻¹).choose
  have hfix : ∀ i, ¬ (e i : ℕ) < e (p i) → ¬ (e (p i) : ℕ) < e i → p i = i := fun i h1 h2 =>
    e.injective (Fin.ext (by omega))
  refine ⟨d, fun i => ?_, fun halg i => ?_, ?_⟩
  · simp only [d]
    split_ifs with h1 h2
    · simp
    · rw [star_inv₀, ← mul_inv, hs, hn i, inv_one]
    · have hpi := hfix i h1 h2
      set w := (hsq (c i i)⁻¹).choose with hw
      have hww : w * w = (c i i)⁻¹ := (hsq (c i i)⁻¹).choose_spec
      have hci : c i i * star (c i i) = 1 := by simpa [hpi] using hn i
      have h4 : (w * star w) * (w * star w) = 1 := by
        have : (w * star w) * (w * star w) = (w * w) * star (w * w) := by rw [star_mul']; ring
        rw [this, hww, star_inv₀, ← mul_inv, hci, inv_one]
      rw [Complex.star_def, Complex.mul_conj] at h4 ⊢
      have hr : Complex.normSq w * Complex.normSq w = 1 := by exact_mod_cast h4
      have hnn := Complex.normSq_nonneg w
      have h1' : Complex.normSq w = 1 := by nlinarith
      rw [h1']
      simp
  · simp only [d]
    split_ifs with h1 h2
    · exact one_mem _
    · exact inv_mem (halg _ _)
    · refine mem_algNum_of_pow (k := 2) (by norm_num) ?_
      rw [pow_two, (hsq (c i i)⁻¹).choose_spec]
      exact inv_mem (halg _ _)
  · have hd1 : ∀ i, (e i : ℕ) < e (p i) → d i = 1 := fun i h => by simp only [d]; rw [ite_eq_left h]
    have hd2 : ∀ i, (e (p i) : ℕ) < e i → d i = (c (p i) i)⁻¹ := fun i h => by
      simp only [d]
      rw [ite_eq_right (by omega), ite_eq_left h]
    have hd3 : ∀ i, p i = i → d i = (hsq (c i i)⁻¹).choose := fun i h => by
      simp only [d]
      rw [h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    ext i j
    simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq']
    by_cases hj : j = p i
    · subst hj
      rw [ite_eq_left rfl]
      have hpp : p (p i) = i := hp i
      by_cases h1 : (e i : ℕ) < e (p i)
      · have h3 : (e (p (p i)) : ℕ) < e (p i) := by rw [hpp]; exact h1
        rw [hd1 i h1, hd2 (p i) h3, hpp, one_mul, mul_inv_cancel₀ (hne i)]
      · by_cases h2 : (e (p i) : ℕ) < e i
        · have h3 : (e (p i) : ℕ) < e (p (p i)) := by rw [hpp]; exact h2
          rw [hd2 i h2, hd1 (p i) h3, hs, mul_one, inv_mul_cancel₀ (hne i)]
        · have hpi := hfix i h1 h2
          have hw := (hsq (c i i)⁻¹).choose_spec
          have hci : c i i ≠ 0 := by simpa [hpi] using hne i
          have hdp : d (p i) = d i := by rw [hpi]
          rw [hdp, hpi, hd3 i hpi]
          calc (hsq (c i i)⁻¹).choose * c i i * (hsq (c i i)⁻¹).choose
              = ((hsq (c i i)⁻¹).choose * (hsq (c i i)⁻¹).choose) * c i i := by ring
            _ = 1 := by rw [hw, inv_mul_cancel₀ hci]
    · rw [ite_eq_right hj]
      have : c i j = 0 := by
        by_contra hne'
        exact hj (hsupp i j hne')
      rw [this, mul_zero, zero_mul]

/-- **The pairing in a basis diagonalizing a family carried across it is supported on the carried indices.** -/
theorem pair_supp {G : Type} [DecidableEq G] (W c : Matrix α α ℂ) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (ι : G → G)
    (T : G → Matrix α α ℂ) (fam : α → G)
    (hdiag : ∀ h, W * T h * Wᴴ = diagonal fun i => if fam i = h then 1 else 0)
    (hcomm : ∀ g, T g * c = c * (T (ι g))ᵀ) (i j : α) (h : (W * c * Wᵀ) i j ≠ 0) : fam j = ι (fam i) := by
  have hW' : ∀ g, W.map star * (T g)ᵀ * Wᵀ = diagonal fun i => if fam i = g then (1 : ℂ) else 0 := fun g => by
    have h := congrArg Matrix.transpose (hdiag g)
    simp only [transpose_mul, diagonal_transpose] at h
    rw [← h]
    have e : (Wᴴ)ᵀ = W.map star := by ext i j; simp
    rw [e, Matrix.mul_assoc]
  have hc' : ∀ g, (diagonal fun k => if fam k = g then (1 : ℂ) else 0) * (W * c * Wᵀ) =
      W * c * Wᵀ * diagonal fun k => if fam k = ι g then (1 : ℂ) else 0 := fun g => by
    rw [← hdiag g, ← hW' (ι g)]
    calc W * T g * Wᴴ * (W * c * Wᵀ) = W * (T g * (Wᴴ * W) * c) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * (c * (T (ι g))ᵀ) * Wᵀ := by rw [hW.1, Matrix.mul_one, hcomm]
      _ = W * c * (Wᵀ * W.map star) * (T (ι g))ᵀ * Wᵀ := by
          rw [transpose_mul_map_star W hW.1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = W * c * Wᵀ * (W.map star * (T (ι g))ᵀ * Wᵀ) := by simp only [Matrix.mul_assoc]
  have e := congrFun (congrFun (hc' (fam i)) i) j
  simp only [diagonal_mul, mul_diagonal, ↓reduceIte, one_mul] at e
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at e
  exact h e

/-- **A self-paired space has a basis matched by the pairing and diagonalizing the family**: given a basis `W`
diagonalizing a family of projections with injective indices, and a symmetric unitary pairing carrying the family to
the transposed family through an involution, phases of modulus one on `W` give a basis `V` with the same indices in
which the pairing is the matching of the involution of the indices; for algebraic data `V` is algebraic. -/
theorem exists_selfGauge {G : Type} [DecidableEq G] (W c : Matrix α α ℂ) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1) (hsym : cᵀ = c) (ι : G → G) (hι : Function.Involutive ι)
    (T : G → Matrix α α ℂ) (fam : α → G) (hfam : Function.Injective fam)
    (hdiag : ∀ h, W * T h * Wᴴ = diagonal fun i => if fam i = h then 1 else 0)
    (hcomm : ∀ g, T g * c = c * (T (ι g))ᵀ) :
    ∃ (V : Matrix α α ℂ) (p : α → α), (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ h, V * T h * Vᴴ = diagonal fun i => if fam i = h then 1 else 0) ∧ (∀ i, fam (p i) = ι (fam i)) ∧
      V * c * Vᵀ = (fun i j => if j = p i then 1 else 0) ∧
      ((∀ i j, W i j ∈ algNum) → (∀ i j, c i j ∈ algNum) → ∀ i j, V i j ∈ algNum) := by
  classical
  set c' := W * c * Wᵀ with hc'def
  have hu : c' * c'ᴴ = 1 := by
    simp only [hc'def, conjTranspose_mul]
    have e : (Wᵀ)ᴴ = W.map star := by ext i j; simp
    rw [e]
    calc W * c * Wᵀ * (W.map star * (cᴴ * Wᴴ)) = W * c * (Wᵀ * W.map star) * cᴴ * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [transpose_mul_map_star W hW.1, Matrix.mul_one, Matrix.mul_assoc W c, hc.2, Matrix.mul_one,
          hW.2]
  have hsym' : c'ᵀ = c' := by
    simp only [hc'def, transpose_mul, transpose_transpose, hsym, Matrix.mul_assoc]
  have hsupp := pair_supp W c hW ι T fam hdiag hcomm
  have hrow : ∀ i, ∃ j, c' i j ≠ 0 := fun i => by
    by_contra hno
    push Not at hno
    have h := congrFun (congrFun hu i) i
    rw [one_apply_eq, Matrix.mul_apply] at h
    simp [hno] at h
  choose p hp using hrow
  have hpfam : ∀ i, fam (p i) = ι (fam i) := fun i => hsupp i (p i) (hp i)
  have hsupp' : ∀ i j, c' i j ≠ 0 → j = p i := fun i j h => hfam ((hsupp i j h).trans (hpfam i).symm)
  have hinv : Function.Involutive p := fun i => hfam (by rw [hpfam, hpfam, hι])
  obtain ⟨d, hd1, hdalg, hdc⟩ := exists_selfPhase c' hu hsym' p hinv hsupp'
  have hD : diagonal d * (diagonal d)ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [show (fun i => d i * star d i) = fun _ => (1 : ℂ) from funext fun i => hd1 i]
    exact diagonal_one
  have hD' : (diagonal d)ᴴ * diagonal d = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [show (fun i => star d i * d i) = fun _ => (1 : ℂ) from funext fun i => by rw [mul_comm]; exact hd1 i]
    exact diagonal_one
  refine ⟨diagonal d * W, p, ⟨?_, ?_⟩, fun h => ?_, hpfam, ?_, fun hWa hca i j => ?_⟩
  · rw [conjTranspose_mul]
    calc Wᴴ * (diagonal d)ᴴ * (diagonal d * W) = Wᴴ * ((diagonal d)ᴴ * diagonal d) * W := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD', Matrix.mul_one, hW.1]
  · rw [conjTranspose_mul]
    calc diagonal d * W * (Wᴴ * (diagonal d)ᴴ) = diagonal d * (W * Wᴴ) * (diagonal d)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW.2, Matrix.mul_one, hD]
  · rw [conjTranspose_mul]
    calc diagonal d * W * T h * (Wᴴ * (diagonal d)ᴴ) = diagonal d * (W * T h * Wᴴ) * (diagonal d)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hdiag h, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          funext i
          split_ifs
          · rw [mul_one, Pi.star_apply, hd1]
          · rw [mul_zero, zero_mul]
  · rw [transpose_mul, diagonal_transpose, ← hdc]
    simp only [hc'def, Matrix.mul_assoc]
  · rw [diagonal_mul]
    exact mul_mem (hdalg (fun _ _ => by
      simp only [hc'def, Matrix.mul_apply, transpose_apply]
      exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (hWa _ _) (hca _ _)) (hWa _ _)) i)
      (hWa i j)

end Self

section AlgDiag

open SymPlGH.Record.Direct

variable {α : Type} [Fintype α] [DecidableEq α] {G : Type} [Fintype G] [DecidableEq G]

/-- **A complete family of orthogonal projections with algebraic entries is diagonal in an orthonormal basis with
algebraic entries**: algebraic orthonormal coordinates of the ranges (`exists_algebraicHermitianProjectionCoordinates`)
put together. -/
theorem exists_algDiag (T : G → Matrix α α ℂ) (hH : ∀ g, (T g)ᴴ = T g) (hidem : ∀ g, T g * T g = T g)
    (horth : ∀ g h, g ≠ h → T g * T h = 0) (hsum : ∑ g, T g = 1) (halg : ∀ g i j, T g i j ∈ algNum) :
    ∃ (W : Matrix α α ℂ) (fam : α → G), (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      (∀ g, W * T g * Wᴴ = diagonal fun i => if fam i = g then 1 else 0) ∧ ∀ i j, W i j ∈ algNum := by
  classical
  have : IsAlgClosed (algebraicClosure ℚ ℂ) :=
    (inferInstance : IsAlgClosure ℚ (algebraicClosure ℚ ℂ)).isAlgClosed
  let TK : G → Matrix α α (algebraicClosure ℚ ℂ) := fun g i j => ⟨T g i j, halg g i j⟩
  have hmap : ∀ g, (TK g).map algebraicValue = T g := fun g => by ext i j; rfl
  have hinj : Function.Injective (Matrix.map · (algebraicValue : algebraicClosure ℚ ℂ → ℂ) :
      Matrix α α (algebraicClosure ℚ ℂ) → Matrix α α ℂ) :=
    fun A B h => by ext i j; exact congrFun (congrFun h i) j
  have hidemK : ∀ g, TK g * TK g = TK g := fun g => hinj (by
    show (TK g * TK g).map algebraicValue = (TK g).map algebraicValue
    rw [Matrix.map_mul, hmap, hidem])
  have hselfK : ∀ g, ((TK g).map algebraicValue)ᴴ = (TK g).map algebraicValue := fun g => by rw [hmap, hH]
  choose E hE1 hE2 using fun g => SymPlGH.CopyPartition.exists_algebraicHermitianProjectionCoordinates (TK g)
    algebraicValue algebraicConj algebraicConj_read (hidemK g) (hselfK g)
  have hEC2 : ∀ g, (E g).map algebraicValue * ((E g).map algebraicValue)ᴴ = T g := fun g => (hE2 g).trans (hmap g)
  have hkeep : ∀ g, T g * (E g).map algebraicValue = (E g).map algebraicValue := fun g => by
    rw [← hEC2 g, Matrix.mul_assoc, hE1 g, Matrix.mul_one]
  have hcross : ∀ g h, g ≠ h → ((E g).map algebraicValue)ᴴ * (E h).map algebraicValue = 0 := fun g h hgh => by
    calc ((E g).map algebraicValue)ᴴ * (E h).map algebraicValue =
        (T g * (E g).map algebraicValue)ᴴ * (T h * (E h).map algebraicValue) := by rw [hkeep, hkeep]
      _ = ((E g).map algebraicValue)ᴴ * (T g * T h) * (E h).map algebraicValue := by
          rw [conjTranspose_mul, hH g]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [horth g h hgh, Matrix.mul_zero, Matrix.zero_mul]
  have hTE : ∀ g h, T h * (E g).map algebraicValue = if g = h then (E g).map algebraicValue else 0 := fun g h => by
    split_ifs with hgh
    · subst hgh
      exact hkeep g
    · rw [← hkeep g, ← Matrix.mul_assoc, horth h g (Ne.symm hgh), Matrix.zero_mul]
  let M : Matrix α (Σ g, Fin (TK g).rank) ℂ := Matrix.of fun i q => algebraicValue (E q.1 i q.2)
  have hM : ∀ i q, M i q = (E q.1).map algebraicValue i q.2 := fun _ _ => rfl
  have hMTM : ∀ h, Mᴴ * T h * M = diagonal fun q => if q.1 = h then 1 else 0 := by
    intro h
    ext ⟨g, k⟩ ⟨g', k'⟩
    have e1 : (Mᴴ * T h * M) ⟨g, k⟩ ⟨g', k'⟩ =
        (((E g).map algebraicValue)ᴴ * (T h * (E g').map algebraicValue)) k k' := by
      rw [Matrix.mul_assoc]
      rfl
    rw [e1, hTE, diagonal_apply]
    by_cases hg'h : g' = h
    · rw [ite_eq_left hg'h]
      by_cases hgg : g = g'
      · subst hgg
        rw [hE1 g, Matrix.one_apply]
        simp only [hg'h, ↓reduceIte]
        exact if_congr ⟨fun e => by rw [e], fun e => eq_of_heq (Sigma.mk.inj_iff.mp e).2⟩ rfl rfl
      · rw [hcross g g' hgg, Matrix.zero_apply, ite_eq_right fun e => hgg (Sigma.mk.inj_iff.mp e).1]
    · rw [ite_eq_right hg'h, Matrix.mul_zero, Matrix.zero_apply]
      split_ifs with he
      · exact absurd ((Sigma.mk.inj_iff.mp he).1 ▸ ‹g = h›) (by simpa [(Sigma.mk.inj_iff.mp he).1] using hg'h)
      · rfl
      · rfl
  have hMM : Mᴴ * M = 1 := by
    have h1 : Mᴴ * M = ∑ h, Mᴴ * T h * M := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    rw [h1, Finset.sum_congr rfl fun h _ => hMTM h]
    ext q q'
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [diagonal_apply]
    split_ifs with hq
    · rw [Finset.sum_ite_eq Finset.univ q.1]
      simp
    · simp
  have hMM' : M * Mᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sigma, ← hsum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hEC2 g, Matrix.mul_apply]
    rfl
  have hcard := card_eq_of_unitary M hMM hMM'
  let e : α ≃ Σ g, Fin (TK g).rank := Fintype.equivOfCardEq hcard.symm
  refine ⟨(M.submatrix id e)ᴴ, fun i => (e i).1, ⟨?_, ?_⟩, fun h => ?_, fun i j => ?_⟩
  · rw [conjTranspose_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, hMM', submatrix_id_id]
  · rw [conjTranspose_conjTranspose, conjTranspose_submatrix, ← submatrix_mul Mᴴ M e id e Function.bijective_id,
      hMM, submatrix_one_equiv]
  · have h1 : Mᴴ.submatrix e id * T h = (Mᴴ * T h).submatrix e id := by
      rw [submatrix_mul Mᴴ (T h) e id id Function.bijective_id, submatrix_id_id]
    rw [conjTranspose_conjTranspose, conjTranspose_submatrix, h1,
      ← submatrix_mul (Mᴴ * T h) M e id e Function.bijective_id, hMTM, submatrix_diagonal_equiv]
    rfl
  · show star (M j (e i)) ∈ algNum
    exact star_mem_algNum (E (e i).1 j (e i).2).2

end AlgDiag

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
