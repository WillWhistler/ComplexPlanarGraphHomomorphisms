module

public import SymPlGH.Paper.Section14StepsPermutedTree
/-!
# One restriction for a family whose wires a passed wire permutes (Lemma 14.26(ii)(f))

For a family that passes a wire `Y` with a permutation `π` (`PermPasses`), the passage of its list wire through `Y`
on the lists of `sort` (`permListPass`) lets the factors pass `Y` one after the other, each by its `f_s`, and then
brings the blocks of the wires `L_{π(s)}` into the order of the list wire; it carries the sector of `sort` to itself,
so it is a passage on the lists of `sort`.

* `permListPass_carry`: the projection `p` of the lists onto the numberings is carried unchanged across every wire
  passed with a permutation;
* `perm_restriction`: **Lemma 13.28 for the family passed with permutations**: `p` commutes with the product of the
  list wire on either factor and is carried across every wire passed with a permutation; hence
  `f̂^list (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂^list = f̂^list (1 ⊗ p ⊗ 1)`, and the restriction of `(p ⊗ 1) f̂^list` to
  `N ⊗ N ⊗ Y` is `f̂`, the completion over the algebra of numberings with the passages `P_{NY}` (`permRefPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedTree

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsFamilyTree SymPlGH.Paper.OneRestriction
open SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsPermuted.PermPasses
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} (sort : Fin (n + 2) → σ)
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)
  (eX : ∀ s, F.X s ≃ F.X (π s))

/-- **The passage of the list wire through `Y` on the lists of `sort`.** -/
def permListMat : Matrix (Y × F.Tup sort) (F.Tup sort × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat sort)ᴴ) * K.listCable n (tau sort full eX) *
    (F.sectorMat sort ⊗ₖ (1 : Matrix Y Y ℂ))

theorem permKron_left {A B C : Type} [Fintype B] (M : Matrix A B ℂ)
    (N : Matrix B C ℂ) : ((1 : Matrix Y Y ℂ) ⊗ₖ M) * ((1 : Matrix Y Y ℂ) ⊗ₖ N) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (M * N) : Matrix _ _ ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem permKron_right {A B C : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    (M ⊗ₖ (1 : Matrix Y Y ℂ)) * (N ⊗ₖ (1 : Matrix Y Y ℂ)) = ((M * N) ⊗ₖ (1 : Matrix Y Y ℂ) : Matrix _ _ ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem permListMat_unitary : (permListMat sort full K eX)ᴴ * permListMat sort full K eX = 1 ∧
    permListMat sort full K eX * (permListMat sort full K eX)ᴴ = 1 :=
  compressedPass_unitary _ _ (F.sectorMat_iso sort) (K.listCable_unitary (tau sort full eX))
    (by rw [F.sectorMat_range]; exact K.listCable_sector sort (sort_tau sort full eX))

/-- **The passage of the list wire through a wire passed with a permutation, on the lists of `sort`**, as a reference
passage. -/
def permListPass : RefPassage (F.Tup sort) Y ℂ where
  c := permListMat sort full K eX
  cinv := (permListMat sort full K eX)ᴴ
  c_cinv := (permListMat_unitary sort full K eX).2
  cinv_c := (permListMat_unitary sort full K eX).1

/-- **The projection of the lists onto the numberings is carried unchanged across a wire passed with a
permutation.** -/
theorem permListPass_carry :
    (permListPass sort full K eX).c * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * (permListPass sort full K eX).c := by
  have hJ := F.sectorMat_iso sort
  set S := listCoords sort R * (listCoords sort R)ᴴ with hSdef
  have hSJ : S = F.sectorMat sort * (R.ι * R.ιᴴ) * (F.sectorMat sort)ᴴ := by
    rw [hSdef, listCoords, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hP : S * (F.sectorMat sort * (F.sectorMat sort)ᴴ) = (F.sectorMat sort * (F.sectorMat sort)ᴴ) * S := by
    rw [hSJ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (F.sectorMat sort)ᴴ (F.sectorMat sort), hJ, Matrix.one_mul,
      ← Matrix.mul_assoc (F.sectorMat sort)ᴴ (F.sectorMat sort), hJ, Matrix.one_mul]
  have hJSJ : (F.sectorMat sort)ᴴ * S * F.sectorMat sort = R.ι * R.ιᴴ := by
    rw [hSJ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (F.sectorMat sort)ᴴ (F.sectorMat sort), hJ, Matrix.one_mul, Matrix.mul_one]
  have h := compress_intertwine (K.listCable n (tau sort full eX)) (F.sectorMat sort) S S hJ
    (K.listCable_range sort R full eX) hP hP
  rw [hJSJ] at h
  exact h

/-- **The restriction of the passage on the lists to the numberings is `P_{NY}`.** -/
theorem restrictPassage_permListPass :
    restrictPassage (permListPass sort full K eX) (permListPass_carry sort R full K eX) rfl R.iso =
      permRefPass sort R full K eX := by
  apply refPassage_ext
  change ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * permListMat sort full K eX * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
    K.Pn sort R full eX
  unfold permListMat PermPasses.Pn listCoords
  rw [Matrix.conjTranspose_mul, ← permKron_left, ← permKron_right]
  simp only [Matrix.mul_assoc]

/-- **Lemma 13.28 for a family that passes its wires with permutations** (Lemma 14.26(ii)(f)). With `p = ι ιᴴ` the
projection of the lists onto the numberings: `p` commutes with the product of the list wire on either factor and is
carried unchanged across every wire passed with a permutation; hence, for `f : Y → V` with `Y`, `V` passed with `π`,
`f̂^list (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂^list = f̂^list (1 ⊗ p ⊗ 1)`, and the restriction of `(p ⊗ 1) f̂^list` to
`N ⊗ N ⊗ Y` is `f̂`, the completion over the algebra of numberings with the passages `P_{NY}`, `P_{NV}`. -/
theorem perm_restriction {V : Type} [Fintype V] [DecidableEq V] (KV : PermPasses F π V) (f : Matrix V Y ℂ) :
    let p := R.ι * R.ιᴴ
    let fl := completion (frameRegAlg (F := F) (sort := sort)) (permListPass sort full K eX)
      (permListPass sort full KV eX) f
    F.frameMul sort * (p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) = p * F.frameMul sort ∧
    F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) = p * F.frameMul sort ∧
    (∀ {π' : Equiv.Perm σ} {Z : Type} [Fintype Z] [DecidableEq Z] (KZ : PermPasses F π' Z)
      (eZ : ∀ s, F.X s ≃ F.X (π' s)),
      (permListPass sort full KZ eZ).c * (p ⊗ₖ (1 : Matrix Z Z ℂ)) =
        ((1 : Matrix Z Z ℂ) ⊗ₖ p) * (permListPass sort full KZ eZ).c) ∧
    fl * ((p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (p ⊗ₖ (1 : Matrix V V ℂ)) * fl ∧
    (p ⊗ₖ (1 : Matrix V V ℂ)) * fl =
      fl * (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (R.ιᴴ ⊗ₖ (1 : Matrix V V ℂ)) * ((p ⊗ₖ (1 : Matrix V V ℂ)) * fl) *
        ((R.ι ⊗ₖ R.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      completion (famRegAlg R) (permRefPass sort R full K eX) (permRefPass sort R full KV eX) f := by
  intro p fl
  have mulL := R.frameMul_regular_left
  have mulR := R.frameMul_regular_right
  have proj := completion_projection (frameRegAlg (F := F) (sort := sort)) (permListPass sort full K eX)
    (permListPass sort full KV eX) f mulL mulR (permListPass_carry sort R full K eX)
    (permListPass_carry sort R full KV eX)
  refine ⟨mulL, mulR, fun KZ eZ => permListPass_carry sort R full KZ eZ, proj.1, proj.2, ?_⟩
  rw [restrict_completion (frameRegAlg (F := F) (sort := sort)) (permListPass sort full K eX)
    (permListPass sort full KV eX) f mulL (permListPass_carry sort R full K eX)
    (permListPass_carry sort R full KV eX) rfl R.iso]
  have hA : restrictAlgebra (frameRegAlg (F := F) (sort := sort)) mulL (rfl : R.ι * R.ιᴴ = p) R.iso =
      famRegAlg R := by
    unfold restrictAlgebra famRegAlg
    congr 1
    exact (compMulOf_eq R).symm
  rw [hA, restrictPassage_permListPass, restrictPassage_permListPass]

end SymPlGH.Paper.StepsPermutedTree
