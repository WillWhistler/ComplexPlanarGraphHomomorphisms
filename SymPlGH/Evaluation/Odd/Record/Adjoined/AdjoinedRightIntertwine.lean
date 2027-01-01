module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPassage
public import SymPlGH.Evaluation.Odd.Record.Completion
public import SymPlGH.Evaluation.Odd.Codes.FibrePassage

/-!
# A map of the strands and a map of the cables intertwining two passages (Section 15)

Lemma 15.17 (the right action of K′ through the inverse passage, at the pairs), Lemma 13.19 (the
passage of a strand through a cable, and its naturality).

`PassIntertwine A K S M` says that the passage `A` of a strand `Y` through a cable `U` and the passage `K` of a strand
`Z` through a cable `V` are intertwined by a map `S` of the strands and a map `M` of the cables:
`(1 ⊗ M) A (1 ⊗ S) = (S ⊗ 1) K (M ⊗ 1)`.

* `passIntertwine_iff_strand`: the intertwining in the blocks of the strands;
* `PassIntertwine.natural`: the intertwining composes with a map of the cables natural for the second passage;
* `PassIntertwine.kronecker`: intertwinings of two letters by the same map of the strands give the intertwining of the
  successive passages by the Kronecker product of the maps of the cables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Intertwine

variable {Y Z U V U' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype U'] [DecidableEq U'] [Fintype V'] [DecidableEq V']

/-- **A map of the strands and a map of the cables intertwining two passages**: the passage `A` of the strand `Y`
through the cable `U` and the passage `K` of the strand `Z` through the cable `V`, with `S` from `Z` to `Y` on the
strands and `M` from `U` to `V` on the cables: `(1 ⊗ M) A (1 ⊗ S) = (S ⊗ 1) K (M ⊗ 1)`. -/
def PassIntertwine (A : Matrix (Y × U) (U × Y) ℂ) (K : Matrix (Z × V) (V × Z) ℂ) (S : Matrix Y Z ℂ)
    (M : Matrix V U ℂ) : Prop :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ M) * A * ((1 : Matrix U U ℂ) ⊗ₖ S) = (S ⊗ₖ (1 : Matrix V V ℂ)) * K * (M ⊗ₖ (1 : Matrix Z Z ℂ))

/-- The left side of the intertwining in the blocks of the first passage. -/
theorem passIntertwine_lhs_apply (A : Matrix (Y × U) (U × Y) ℂ) (S : Matrix Y Z ℂ) (M : Matrix V U ℂ)
    (y : Y) (v : V) (u : U) (z' : Z) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ M) * A * ((1 : Matrix U U ℂ) ⊗ₖ S)) (y, v) (u, z') =
      (M * (∑ y', S y' z' • strandBlock A y y')) v u := by
  rw [mul_one_kron_entry, Matrix.mul_apply]
  simp only [one_kron_mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, strandBlock, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun y' _ => ?_)
  ring

/-- The right side of the intertwining in the blocks of the second passage. -/
theorem passIntertwine_rhs_apply (K : Matrix (Z × V) (V × Z) ℂ) (S : Matrix Y Z ℂ) (M : Matrix V U ℂ)
    (y : Y) (v : V) (u : U) (z' : Z) :
    ((S ⊗ₖ (1 : Matrix V V ℂ)) * K * (M ⊗ₖ (1 : Matrix Z Z ℂ))) (y, v) (u, z') =
      ((∑ z, S y z • strandBlock K z z') * M) v u := by
  rw [mul_kron_one_entry, Matrix.mul_apply]
  simp only [kron_one_mul_entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, strandBlock, Finset.sum_mul]

/-- **The intertwining in the blocks of the strands.** -/
theorem passIntertwine_iff_strand (A : Matrix (Y × U) (U × Y) ℂ) (K : Matrix (Z × V) (V × Z) ℂ) (S : Matrix Y Z ℂ)
    (M : Matrix V U ℂ) :
    PassIntertwine A K S M ↔
      ∀ y z', M * (∑ y', S y' z' • strandBlock A y y') = (∑ z, S y z • strandBlock K z z') * M := by
  unfold PassIntertwine
  constructor
  · intro h y z'
    ext v u
    rw [← passIntertwine_lhs_apply, ← passIntertwine_rhs_apply]
    exact congrFun (congrFun h (y, v)) (u, z')
  · intro h
    ext ⟨y, v⟩ ⟨u, z'⟩
    rw [passIntertwine_lhs_apply, passIntertwine_rhs_apply, h]

/-- **The intertwining composes with a map of the cables natural for the second passage.** -/
theorem PassIntertwine.natural {A : Matrix (Y × U) (U × Y) ℂ} {K : Matrix (Z × V) (V × Z) ℂ}
    {K' : Matrix (Z × V') (V' × Z) ℂ} {S : Matrix Y Z ℂ} {M : Matrix V U ℂ} {N : Matrix V' V ℂ}
    (h : PassIntertwine A K S M) (hK : MatrixPassNatural K K' N) : PassIntertwine A K' S (N * M) := by
  unfold PassIntertwine at h ⊢
  unfold MatrixPassNatural at hK
  have e1 : (1 : Matrix Y Y ℂ) ⊗ₖ (N * M) = ((1 : Matrix Y Y ℂ) ⊗ₖ N) * ((1 : Matrix Y Y ℂ) ⊗ₖ M) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : (N * M) ⊗ₖ (1 : Matrix Z Z ℂ) = (N ⊗ₖ (1 : Matrix Z Z ℂ)) * (M ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e3 : ((1 : Matrix Y Y ℂ) ⊗ₖ N) * (S ⊗ₖ (1 : Matrix V V ℂ)) =
      (S ⊗ₖ (1 : Matrix V' V' ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ N) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ (N * M)) * A * ((1 : Matrix U U ℂ) ⊗ₖ S)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ N) * (((1 : Matrix Y Y ℂ) ⊗ₖ M) * A * ((1 : Matrix U U ℂ) ⊗ₖ S)) := by
        rw [e1]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ N) * ((S ⊗ₖ (1 : Matrix V V ℂ)) * K * (M ⊗ₖ (1 : Matrix Z Z ℂ))) := by rw [h]
    _ = (S ⊗ₖ (1 : Matrix V' V' ℂ)) * (((1 : Matrix Z Z ℂ) ⊗ₖ N) * K) * (M ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e3]
        simp only [Matrix.mul_assoc]
    _ = (S ⊗ₖ (1 : Matrix V' V' ℂ)) * (K' * (N ⊗ₖ (1 : Matrix Z Z ℂ))) * (M ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        rw [hK]
    _ = (S ⊗ₖ (1 : Matrix V' V' ℂ)) * K' * ((N * M) ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        rw [e2]
        simp only [Matrix.mul_assoc]

/-- **The intertwining of two passages cables**: intertwinings of two letters by the same map of the strands give the
intertwining of the successive passages by the Kronecker product of the maps of the cables. -/
theorem PassIntertwine.kronecker {A₁ : Matrix (Y × U) (U × Y) ℂ} {K₁ : Matrix (Z × V) (V × Z) ℂ}
    {A₂ : Matrix (Y × U') (U' × Y) ℂ} {K₂ : Matrix (Z × V') (V' × Z) ℂ} {S : Matrix Y Z ℂ} {M₁ : Matrix V U ℂ}
    {M₂ : Matrix V' U' ℂ} (h₁ : PassIntertwine A₁ K₁ S M₁) (h₂ : PassIntertwine A₂ K₂ S M₂) :
    PassIntertwine (successiveCablePassage A₁ A₂) (successiveCablePassage K₁ K₂) S (M₁ ⊗ₖ M₂) := by
  rw [passIntertwine_iff_strand] at h₁ h₂ ⊢
  intro y z'
  have eA : (∑ y', S y' z' • strandBlock (successiveCablePassage A₁ A₂) y y') =
      ∑ i, strandBlock A₁ y i ⊗ₖ ∑ y', S y' z' • strandBlock A₂ i y' := by
    simp only [strandBlock_successiveCablePassage, Finset.smul_sum, Record.kronecker_sum', kronecker_smul]
    exact Finset.sum_comm
  have eK : (∑ z, S y z • strandBlock (successiveCablePassage K₁ K₂) z z') =
      ∑ z, (∑ z'', S y z'' • strandBlock K₁ z'' z) ⊗ₖ strandBlock K₂ z z' := by
    simp only [strandBlock_successiveCablePassage, Finset.smul_sum, Record.sum_kronecker', smul_kronecker]
    exact Finset.sum_comm
  rw [eA, eK, Matrix.mul_sum, Matrix.sum_mul]
  calc ∑ i, (M₁ ⊗ₖ M₂) * (strandBlock A₁ y i ⊗ₖ ∑ y', S y' z' • strandBlock A₂ i y')
      = ∑ i, (M₁ * strandBlock A₁ y i) ⊗ₖ ((∑ z, S i z • strandBlock K₂ z z') * M₂) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_kronecker_mul, h₂ i z']
    _ = ∑ z, (M₁ * ∑ i, S i z • strandBlock A₁ y i) ⊗ₖ (strandBlock K₂ z z' * M₂) := by
        simp only [Matrix.sum_mul, Record.kronecker_sum', Matrix.mul_sum, Record.sum_kronecker', Matrix.smul_mul,
          Matrix.mul_smul, smul_kronecker, kronecker_smul]
        exact Finset.sum_comm
    _ = ∑ z, ((∑ z'', S y z'' • strandBlock K₁ z'' z) ⊗ₖ strandBlock K₂ z z') * (M₁ ⊗ₖ M₂) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h₁ y z, ← mul_kronecker_mul]

end Intertwine

end SymPlGH.Evaluation.Odd.Codes
