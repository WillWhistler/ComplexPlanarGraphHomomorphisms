module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

/-!
# The coevaluation cut in the middle by a merged projection is the pinned merge Lemma 15.17, Lemma 15.16, Lemma 13.19

Lemma 15.17 (the pins of the points of positive rank in a word of `V` and `Vᵛ`), Lemma 15.16 (`End(V) = V ⊗ Vᵛ`
as a carrier of the old reference), Lemma 13.19 (opened points: the merges
identify the opened frame unitarily with copies of the regular frame).

Let `c : V ⊗ K → K ⊗ V` be the passage of the reference `K` past a carrier `V` (`Π = cᴴ`), `Π′` the passage of the frame
`K ⊗ P` with an adjoined pair `P` past `V`, and `m : K → K ⊗ P` a merge of the pair with old slots, natural for the
passages, `Π′ (1 ⊗ m) = (m ⊗ 1) Π`. For a projection `E` on the pair whose conjugate by the passage of the pair past `V`
is block diagonal with blocks `Z g`, the position `z = mᴴ (1 ⊗ E) m` cut in the middle of `V Vᵛ`:

* `ltensor_merged_proj`: `Π (1 ⊗ z) Πᴴ = (mᴴ ⊗ 1) (1 ⊗ diag Z) (m ⊗ 1)`;
* `midCut_merge`: **the coevaluation of `V Vᵛ` cut in the middle by `z` is the pinned merge**,
  `ltensor_c (z ⊗ 1) (1 ⊗ coev) = (1 ⊗ pin) m` with `pin g = (Z g ⊗ 1) coev`, when the merge reads its own copy
  (`Σ_{t₁} m̄(t₁, g; t) m(t₁, g; t₀) = m(t, g; t₀)`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {K Y Y' Pr : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Pr] [DecidableEq Pr]

/-- The block diagonal matrix with blocks `Z g` on the pair `g`. -/
def blockDiagPairs (Z : Pr → Matrix Y Y ℂ) : Matrix (Pr × Y) (Pr × Y) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then Z a.1 a.2 b.2 else 0

/-- **The pin of a family of blocks**: the block `Z g` applied to the coevaluation, read as a vector of `V Vᵛ`. -/
def blockPin (Z : Pr → Matrix Y Y ℂ) (cup : Matrix (Y × Y') Unit ℂ) : Matrix (Y × Y') Pr ℂ :=
  Matrix.of fun y g => ∑ y₁, Z g y.1 y₁ * cup (y₁, y.2) ()

variable (c : Matrix (Y × K) (K × Y) ℂ) (Pi' : Matrix ((K × Pr) × Y) (Y × (K × Pr)) ℂ) (m : Matrix (K × Pr) K ℂ)

/-- **A position pulled back along a merge, moved past the carrier**: `Π (1 ⊗ mᴴ (1 ⊗ E) m) Πᴴ` is the
merge-conjugate of the conjugate of `E` by the passage of the frame with the pair. -/
theorem ltensor_merged_proj (hc : cᴴ * c = 1) (hPi' : Pi'ᴴ * Pi' = 1)
    (hmerge : Pi' * ((1 : Matrix Y Y ℂ) ⊗ₖ m) = (m ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ)
    (E : Matrix Pr Pr ℂ) (Z : Pr → Matrix Y Y ℂ)
    (hconj : Pi' * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ E)) * Pi'ᴴ =
      ((1 : Matrix K K ℂ) ⊗ₖ blockDiagPairs Z).submatrix (Equiv.prodAssoc K Pr Y) (Equiv.prodAssoc K Pr Y)) :
    cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (mᴴ * ((1 : Matrix K K ℂ) ⊗ₖ E) * m)) * c =
      (mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ blockDiagPairs Z).submatrix (Equiv.prodAssoc K Pr Y) (Equiv.prodAssoc K Pr Y) *
        (m ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have h1 : ((1 : Matrix Y Y ℂ) ⊗ₖ m) * c = Pi'ᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have e := congrArg (fun M => Pi'ᴴ * M * c) hmerge
    simp only [← Matrix.mul_assoc, hPi', Matrix.one_mul] at e
    rw [e, Matrix.mul_assoc, hc, Matrix.mul_one]
  have h2 : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ) = (mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Pi' := by
    have e := congrArg Matrix.conjTranspose h1
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
    exact e
  have hk : (1 : Matrix Y Y ℂ) ⊗ₖ (mᴴ * ((1 : Matrix K K ℂ) ⊗ₖ E) * m) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ E)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ m) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hk]
  calc cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ E)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ m)) * c
      = (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ mᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ E)) *
          (((1 : Matrix Y Y ℂ) ⊗ₖ m) * c) := by simp only [Matrix.mul_assoc]
    _ = (mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (Pi' * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ E)) * Pi'ᴴ) *
          (m ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [h1, h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hconj]

/-- The left tensor rule of a matrix beside the identity is the conjugate by the passage beside the identity. -/
theorem ltensorMat_kron_one (g : Matrix K K ℂ) :
    ltensorMat c (g ⊗ₖ (1 : Matrix Y' Y' ℂ)) =
      ((cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ g) * c) ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix (Equiv.prodAssoc K Y Y').symm
        (Equiv.prodAssoc K Y Y').symm := by
  ext ⟨t, y, y'⟩ ⟨t₀, y₁, y₁'⟩
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type,
    Matrix.one_apply, star_mul', star_one, star_zero]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero]
  by_cases h : y₁' = y'
  · subst h
    simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  · simp [h, Ne.symm h]

/-- The entries of the merge-conjugate of the block diagonal matrix. -/
theorem merge_blockDiag_apply (Z : Pr → Matrix Y Y ℂ) (t t₀ : K) (y y₁ : Y) :
    ((mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ blockDiagPairs Z).submatrix (Equiv.prodAssoc K Pr Y) (Equiv.prodAssoc K Pr Y) *
        (m ⊗ₖ (1 : Matrix Y Y ℂ))) (t, y) (t₀, y₁) =
      ∑ t₁, ∑ g, star (m (t₁, g) t) * Z g y y₁ * m (t₁, g) t₀ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, blockDiagPairs, Matrix.of_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]

/-- **The coevaluation of `V Vᵛ` cut in the middle by a merged projection is the pinned merge** (Section 15). -/
theorem midCut_merge (hc : cᴴ * c = 1) (hPi' : Pi'ᴴ * Pi' = 1)
    (hmerge : Pi' * ((1 : Matrix Y Y ℂ) ⊗ₖ m) = (m ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ)
    (E : Matrix Pr Pr ℂ) (Z : Pr → Matrix Y Y ℂ)
    (hconj : Pi' * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ E)) * Pi'ᴴ =
      ((1 : Matrix K K ℂ) ⊗ₖ blockDiagPairs Z).submatrix (Equiv.prodAssoc K Pr Y) (Equiv.prodAssoc K Pr Y))
    (hcopy : ∀ g t t₀, ∑ t₁, star (m (t₁, g) t) * m (t₁, g) t₀ = m (t, g) t₀)
    (cup : Matrix (Y × Y') Unit ℂ) :
    ltensorMat c ((mᴴ * ((1 : Matrix K K ℂ) ⊗ₖ E) * m) ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        ((1 : Matrix K K ℂ) ⊗ₖ cup) =
      (((1 : Matrix K K ℂ) ⊗ₖ blockPin Z cup) * m).submatrix id Prod.fst := by
  rw [ltensorMat_kron_one, ltensor_merged_proj c Pi' m hc hPi' hmerge E Z hconj]
  ext ⟨t, y, y'⟩ ⟨t₀, u⟩
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    merge_blockDiag_apply, Matrix.one_apply, id, blockPin, Matrix.of_apply]
  rw [Finset.sum_eq_single t₀ (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, one_mul, mul_one]
  have hu : u = () := rfl
  subst hu
  have e : ∀ y₂ : Y, (∑ t₁, ∑ g, star (m (t₁, g) t) * Z g y y₂ * m (t₁, g) t₀) = ∑ g, Z g y y₂ * m (t, g) t₀ := by
    intro y₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hcopy g t t₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₁ _ => by ring
  simp only [e, Finset.sum_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y₂ _ => by ring

end SymPlGH.Evaluation.Odd.Fine
