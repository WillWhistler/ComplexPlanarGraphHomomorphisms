module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Star.Pi
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImplRule2

/-!
# An automorphism of a sum of matrix blocks permutes the blocks

See Lemmas 17.19 and 17.27.

An algebra automorphism `Φ` of the product of `B × B` matrix algebras over the blocks carries the unit of every block
to the unit of a block (`exists_blockPerm`): the image of a block unit is central and idempotent, hence on every block
zero or one, and the images of the block units are orthogonal and sum to one. So it carries every block to its image
block (`blockAut_single`), and the images of the matrix units of a block, read in the image block, are a unital system
of matrix units (`blockAut_coeffs_mul`, `blockAut_coeffs_sum`), adjoint-closed when `Φ` preserves the adjoint
(`blockAut_coeffs_star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

section BlockAut

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- The product of the `B × B` matrix algebras over the blocks. -/
abbrev BlockAlg (Blk : Type) (B : ℕ) := Blk → Matrix (Fin B) (Fin B) ℂ

/-- The unit of a block. -/
abbrev blockUnit (i : Blk) : BlockAlg Blk B := Pi.single i 1

/-- Block units are central. -/
theorem blockUnit_mul_comm (i : Blk) (x : BlockAlg Blk B) : x * blockUnit i = blockUnit i * x := by
  ext j : 1
  by_cases h : j = i
  · subst h
    simp [blockUnit]
  · simp [blockUnit, Pi.single_apply, h]

/-- Block units are idempotent. -/
theorem blockUnit_mul_self (i : Blk) : blockUnit (B := B) i * blockUnit i = blockUnit i := by
  ext j : 1
  by_cases h : j = i
  · subst h
    simp [blockUnit]
  · simp [blockUnit, Pi.single_apply, h]

/-- Block units of distinct blocks are orthogonal. -/
theorem blockUnit_mul_ne {i i' : Blk} (h : i ≠ i') : blockUnit (B := B) i * blockUnit i' = 0 := by
  ext j : 1
  by_cases h1 : j = i
  · subst h1
    simp [blockUnit, Pi.single_apply, h]
  · simp [blockUnit, Pi.single_apply, h1]

/-- The block units sum to the identity. -/
theorem sum_blockUnit : ∑ i, blockUnit (B := B) (Blk := Blk) i = 1 := by
  ext j : 1
  simp [blockUnit, Pi.single_apply]

/-- A component of a central element is scalar. -/
theorem central_component (z : BlockAlg Blk B) (hz : ∀ x, x * z = z * x) (j : Blk) :
    z j = Matrix.scalar (Fin B) (if h : 0 < B then z j ⟨0, h⟩ ⟨0, h⟩ else 0) := by
  have hs : z j ∈ Set.range (Matrix.scalar (Fin B)) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro p q _
    have := congrFun (hz (Pi.single j (Matrix.single p q 1))) j
    simpa [Commute, SemiconjBy] using this
  obtain ⟨c, hc⟩ := hs
  by_cases h : 0 < B
  · simp only [h, ↓reduceDIte, ← hc]
    simp
  · have : B = 0 := by omega
    subst this
    exact Subsingleton.elim _ _

variable (Φ : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B)

/-- An automorphism sends block units to central elements. -/
theorem blockAut_central (i : Blk) (x : BlockAlg Blk B) : x * Φ (blockUnit i) = Φ (blockUnit i) * x := by
  obtain ⟨y, rfl⟩ := Φ.surjective x
  rw [← map_mul, ← map_mul, blockUnit_mul_comm]

/-- The scalar of the image of a block unit at a block. -/
abbrev blockVal (hB : 0 < B) (i j : Blk) : ℂ := Φ (blockUnit i) j ⟨0, hB⟩ ⟨0, hB⟩

/-- An automorphism sends each block unit to a scalar on each block. -/
theorem blockAut_eq_scalar (hB : 0 < B) (i j : Blk) :
    Φ (blockUnit i) j = Matrix.scalar (Fin B) (blockVal Φ hB i j) := by
  have h := central_component (Φ (blockUnit i)) (blockAut_central Φ i) j
  simp only [hB, ↓reduceDIte] at h
  exact h

/-- Scalar matrices of positive size determine the scalar. -/
theorem scalar_inj (hB : 0 < B) {c c' : ℂ} (h : Matrix.scalar (Fin B) c = Matrix.scalar (Fin B) c') : c = c' := by
  have := congrFun (congrFun h ⟨0, hB⟩) ⟨0, hB⟩
  simpa using this

/-- The block values of an automorphism are `0` or `1`. -/
theorem blockVal_idem (hB : 0 < B) (i j : Blk) : blockVal Φ hB i j = 0 ∨ blockVal Φ hB i j = 1 := by
  have h := congrFun (congrArg Φ (blockUnit_mul_self (B := B) i)) j
  rw [map_mul, Pi.mul_apply, blockAut_eq_scalar Φ hB] at h
  have h2 : blockVal Φ hB i j * blockVal Φ hB i j = blockVal Φ hB i j := by
    apply scalar_inj hB
    rw [← h]
    simp [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
  have : blockVal Φ hB i j * (blockVal Φ hB i j - 1) = 0 := by ring_nf; rw [sq, h2]; ring
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1)

/-- The block values of distinct blocks are orthogonal. -/
theorem blockVal_orth (hB : 0 < B) {i i' : Blk} (h : i ≠ i') (j : Blk) :
    blockVal Φ hB i j * blockVal Φ hB i' j = 0 := by
  have e := congrFun (congrArg Φ (blockUnit_mul_ne (B := B) h)) j
  rw [map_mul, map_zero, Pi.mul_apply, blockAut_eq_scalar Φ hB, blockAut_eq_scalar Φ hB] at e
  have := congrFun (congrFun e ⟨0, hB⟩) ⟨0, hB⟩
  simpa [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal] using this

/-- The block values at each block sum to `1`. -/
theorem blockVal_sum (hB : 0 < B) (j : Blk) : ∑ i, blockVal Φ hB i j = 1 := by
  have e := congrFun (congrArg Φ (sum_blockUnit (B := B) (Blk := Blk))) j
  rw [map_sum, map_one] at e
  have := congrFun (congrFun e ⟨0, hB⟩) ⟨0, hB⟩
  simpa [Finset.sum_apply, Matrix.sum_apply] using this

/-- Each block unit has some nonzero block value. -/
theorem blockVal_ne_zero (hB : 0 < B) (i : Blk) : ∃ j, blockVal Φ hB i j = 1 := by
  by_contra hc
  push Not at hc
  have h0 : Φ (blockUnit i) = 0 := by
    ext j : 1
    rw [blockAut_eq_scalar Φ hB]
    rcases blockVal_idem Φ hB i j with h | h
    · rw [h]
      simp
    · exact absurd h (hc j)
  have h1 : blockUnit (B := B) i = 0 := Φ.injective (h0.trans (map_zero Φ).symm)
  have := congrFun (congrFun (congrFun h1 i) ⟨0, hB⟩) ⟨0, hB⟩
  simp [blockUnit] at this

/-- **An automorphism of a sum of matrix blocks permutes the block units.** -/
theorem exists_blockPerm (hB : 0 < B) : ∃ σ : Blk ≃ Blk, ∀ i, Φ (blockUnit i) = blockUnit (σ i) := by
  have hex : ∀ j, ∃! i, blockVal Φ hB i j = 1 := by
    intro j
    have hs := blockVal_sum Φ hB j
    by_contra hn
    rw [ExistsUnique] at hn
    push Not at hn
    by_cases hall : ∀ i, blockVal Φ hB i j = 0
    · simp [hall] at hs
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hi1 : blockVal Φ hB i j = 1 := (blockVal_idem Φ hB i j).resolve_left hi
      obtain ⟨i', hi', hne⟩ := hn i hi1
      have := blockVal_orth Φ hB (Ne.symm hne) j
      rw [hi1, hi', mul_one] at this
      exact one_ne_zero this
  choose τ hτ hτu using hex
  have hsurj : Function.Surjective τ := fun i => by
    obtain ⟨j, hj⟩ := blockVal_ne_zero Φ hB i
    exact ⟨j, (hτu j i hj).symm⟩
  have hbij : Function.Bijective τ := (Finite.injective_iff_surjective.mpr hsurj) |> fun h => ⟨h, hsurj⟩
  let e := Equiv.ofBijective τ hbij
  refine ⟨e.symm, fun i => ?_⟩
  ext j : 1
  rw [blockAut_eq_scalar Φ hB]
  by_cases hj : j = e.symm i
  · subst hj
    have : blockVal Φ hB i (e.symm i) = 1 := by
      have h := hτ (e.symm i)
      have : τ (e.symm i) = i := e.apply_symm_apply i
      rwa [this] at h
    rw [this]
    simp [blockUnit]
  · have : blockVal Φ hB i j = 0 := by
      rcases blockVal_idem Φ hB i j with h | h
      · exact h
      · exfalso
        apply hj
        have := hτu j i h
        rw [this]
        exact (e.symm_apply_apply j).symm
    rw [this]
    simp [blockUnit, Pi.single_apply, hj]

end BlockAut

section Coeffs

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} (Φ : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B)
  (σ : Blk ≃ Blk) (hσ : ∀ i, Φ (blockUnit i) = blockUnit (σ i))
include hσ

omit hσ in
/-- A single block element is sandwiched between its block unit. -/
theorem single_eq_sandwich (i : Blk) (X : Matrix (Fin B) (Fin B) ℂ) :
    (Pi.single i X : BlockAlg Blk B) = blockUnit i * Pi.single i X * blockUnit i := by
  ext j : 1
  by_cases h : j = i
  · subst h
    simp [blockUnit]
  · simp [blockUnit, Pi.single_apply, h]

/-- **An automorphism carries every block to its image block.** -/
theorem blockAut_single (i : Blk) (X : Matrix (Fin B) (Fin B) ℂ) :
    Φ (Pi.single i X) = Pi.single (σ i) (Φ (Pi.single i X) (σ i)) := by
  rw [single_eq_sandwich i X, map_mul, map_mul, hσ]
  ext j : 1
  by_cases h : j = σ i
  · subst h
    simp [blockUnit]
  · simp [blockUnit, Pi.single_apply, h]

/-- The images of the matrix units of a block, read in the image block. -/
def blockAutCoeffs (i : Blk) (p q : Fin B) : Matrix (Fin B) (Fin B) ℂ :=
  Φ (Pi.single i (Matrix.single p q 1)) (σ i)

omit [Fintype Blk] hσ in
/-- Single block elements multiply within the block. -/
theorem single_mul_single_blk (i : Blk) (X Y : Matrix (Fin B) (Fin B) ℂ) :
    (Pi.single i X : BlockAlg Blk B) * Pi.single i Y = Pi.single i (X * Y) := by
  ext j : 1
  by_cases h : j = i
  · subst h
    simp
  · simp [Pi.single_apply, h]

omit hσ in
/-- The automorphism coefficients multiply as matrix units. -/
theorem blockAutCoeffs_mul (i : Blk) (p q r s : Fin B) :
    blockAutCoeffs Φ σ i p q * blockAutCoeffs Φ σ i r s =
      if q = r then blockAutCoeffs Φ σ i p s else 0 := by
  unfold blockAutCoeffs
  rw [← Pi.mul_apply, ← map_mul, single_mul_single_blk]
  by_cases h : q = r
  · subst h
    rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
  · rw [Matrix.single_mul_single_of_ne (h := h), ite_eq_right h, Pi.single_zero, map_zero, Pi.zero_apply]

omit [Fintype Blk] [DecidableEq Blk] hσ in
/-- The diagonal matrix units sum to the identity. -/
theorem sum_single_diag : ∑ p, Matrix.single p p (1 : ℂ) = (1 : Matrix (Fin B) (Fin B) ℂ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]

/-- The diagonal automorphism coefficients sum to the identity. -/
theorem blockAutCoeffs_sum (i : Blk) : ∑ p, blockAutCoeffs Φ σ i p p = 1 := by
  unfold blockAutCoeffs
  have h1 : ∑ p, (Pi.single i (Matrix.single p p (1 : ℂ)) : BlockAlg Blk B) = blockUnit i := by
    ext j : 1
    rw [Finset.sum_apply]
    by_cases h : j = i
    · subst h
      simp [blockUnit, sum_single_diag]
    · simp [blockUnit, Pi.single_apply, h]
  rw [← Finset.sum_apply, ← map_sum, h1, hσ]
  simp [blockUnit]

/-- The automorphism coefficients respect the star. -/
theorem blockAutCoeffs_star (hstar : ∀ x, Φ (star x) = star (Φ x)) (i : Blk) (p q : Fin B) :
    (blockAutCoeffs Φ σ i p q)ᴴ = blockAutCoeffs Φ σ i q p := by
  unfold blockAutCoeffs
  have h : star (Pi.single i (Matrix.single p q (1 : ℂ)) : BlockAlg Blk B) =
      Pi.single i (Matrix.single q p 1) := by
    ext j : 1
    by_cases hj : j = i
    · subst hj
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
    · simp [Pi.single_apply, hj]
  rw [← h, hstar]
  rfl

/-- **The image of a matrix unit is the system of coefficients in the units of the image block.** -/
theorem blockAut_expand (i : Blk) (p q : Fin B) :
    Φ (Pi.single i (Matrix.single p q 1)) =
      ∑ r, ∑ s, blockAutCoeffs Φ σ i p q r s • (Pi.single (σ i) (Matrix.single r s 1) : BlockAlg Blk B) := by
  rw [blockAut_single Φ σ hσ i]
  ext j a b
  by_cases hj : j = σ i
  · subst hj
    simp [blockAutCoeffs, Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  · simp [Pi.single_apply, hj, Finset.sum_apply, Matrix.sum_apply]

end Coeffs

section Impl

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} (Φ : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B)
  (hB : 0 < B) (hstar : ∀ x, Φ (star x) = star (Φ x))

/-- The block permutation of an automorphism. -/
def blockAutPerm : Blk ≃ Blk := Classical.choose (exists_blockPerm Φ hB)

/-- An automorphism permutes the block units. -/
theorem blockAutPerm_spec (i : Blk) : Φ (blockUnit i) = blockUnit (blockAutPerm Φ hB i) :=
  Classical.choose_spec (exists_blockPerm Φ hB) i

/-- **The implementer of an automorphism of a sum of matrix blocks** (Lemma 17.27): its block permutation and,
at every block, the unitary carrying the standard units to the images of the units. -/
def blockAutImpl : UnitImpl Blk B :=
  UnitImpl.ofCoeffs (blockAutPerm Φ hB) (blockAutCoeffs Φ (blockAutPerm Φ hB))
    (blockAutCoeffs_mul Φ (blockAutPerm Φ hB))
    (blockAutCoeffs_star Φ (blockAutPerm Φ hB) (blockAutPerm_spec Φ hB) hstar)
    (blockAutCoeffs_sum Φ (blockAutPerm Φ hB) (blockAutPerm_spec Φ hB))

/-- **The automorphism on the matrix units is the conjugation by its implementer.** -/
theorem blockAutImpl_spec (i : Blk) (p q : Fin B) :
    Φ (Pi.single i (Matrix.single p q 1)) =
      (blockAutImpl Φ hB hstar).conj (fun j r s => (Pi.single j (Matrix.single r s 1) : BlockAlg Blk B)) i p q := by
  rw [blockAutImpl, UnitImpl.ofCoeffs_conj]
  exact blockAut_expand Φ (blockAutPerm Φ hB) (blockAutPerm_spec Φ hB) i p q

end Impl

end SymPlGH.Evaluation.Ordinary.TypedRecord
