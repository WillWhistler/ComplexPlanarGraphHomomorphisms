module

public import SymPlGH.Paper.Section15StepsBundlesThetaNumberings
public import SymPlGH.Paper.Section15StepsNumberingsSum
public import SymPlGH.Paper.Section15CentreReaderTower
public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize

/-!
# Section 15.11, Lemma 15.67: the parts of a bundle at the places, realized in a larger algebra of numberings

Let `R` be a slot resolution of the lists of the coarse classes (the numberings, Lemma 15.60) and `D` a chain of its
reference into a larger special dagger Frobenius reference (multiplicative, unital, compatible with the point adjoints,
`K^* K` a nonzero multiple of `1`). The realization `D.realizeMat` carries the left-linear maps over the numberings of
the coarse classes to those over the larger algebra.

* `numTheta_leftLin`: the projection `Θ_c` onto the part of a bundle at a place is left-linear;
* `realizeMat_eq_of_wire`: a left-linear map agreeing with the realization along `K ⊗ 1` is the realization;
* `realizedTheta_facts`: the realizations `Θ'_c` are orthogonal projections of left modules, orthogonal for different
  places, with the sum `1`;
* `realizedPart_of_lift`: `(K ⊗ 1) J_c` embeds the restriction of the lift at `c` into `Θ'_c`, isometrically up to the
  factor of the chain, and its image generates `Θ'_c` as a left module.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

section Realized

variable {F : CodeFamily Bool} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)
  {L : Type} [Fintype L] [DecidableEq L] (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)

/-- **`Θ_c` commutes with the left multiplications of the algebra of numberings.** -/
theorem numTheta_leftLin (l r : Fin (n + 2)) : LeftLin (F.compMulOf sort R.ι) (numTheta R B l r) := by
  unfold numTheta
  refine leftLin_sum _ _ fun a _ => leftLin_sum _ _ fun b _ => fun x => ?_
  have hc : ∀ (c : F.Pt) (i : Fin (n + 2)), frobeniusLeftAction (F.compMulOf sort R.ι) x * R.slotRight c i =
      R.slotRight c i * frobeniusLeftAction (F.compMulOf sort R.ι) x := by
    intro c i
    rw [SlotResolution.slotRight, ← frobRight_eq_mul_insertRightUnit]
    exact leftAction_mul_frobRight R.specialDaggerFrobenius x _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
    ← hc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]

variable {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ} (D : RefChain R m' η')

/-- The realization is the induced map of every left-linear map agreeing with it along `K ⊗ 1`. -/
theorem realizeMat_eq_of_wire {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {G' : Matrix (Fin k' × Z) (Fin k' × Y) ℂ} {G : Matrix (Fin k × Z) (Fin k × Y) ℂ}
    (hG' : LeftLin m' G') (hG : LeftLin (F.compMulOf sort R.ι) G)
    (h : G' * (D.K ⊗ₖ (1 : Matrix Y Y ℂ)) = (D.K ⊗ₖ (1 : Matrix Z Z ℂ)) * G) :
    G' = D.realizeMat G :=
  Section15.indMat_eq_of_wire R.specialDaggerFrobenius D.laws D.K D.mul D.unit hG' hG h

/-- **The parts at the places, realized in the larger algebra** (Lemma 15.67): the realizations `Θ'_c` of the
projections `Θ_c` are orthogonal projections of left modules, orthogonal for different places, with the sum `1`, and
`Θ'_c (K ⊗ 1) = (K ⊗ 1) Θ_c`. -/
theorem realizedTheta_facts (hM : MixedLiteral F) (full : Fintype.card F.Pt = n + 2) :
    (∀ l r, D.realizeMat (numTheta R B l r) * D.realizeMat (numTheta R B l r) = D.realizeMat (numTheta R B l r) ∧
      (D.realizeMat (numTheta R B l r))ᴴ = D.realizeMat (numTheta R B l r) ∧ LeftLin m' (D.realizeMat (numTheta R B l r)) ∧
      D.realizeMat (numTheta R B l r) * (D.K ⊗ₖ (1 : Matrix L L ℂ)) = (D.K ⊗ₖ (1 : Matrix L L ℂ)) * numTheta R B l r) ∧
    (∀ l r l' r', (l, r) ≠ (l', r') → D.realizeMat (numTheta R B l r) * D.realizeMat (numTheta R B l' r') = 0) ∧
    ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
      D.realizeMat (numTheta R B l r) = 1 := by
  have hL := numTheta_leftLin R B
  have hz : LeftLin m' (0 : Matrix (Fin k' × L) (Fin k' × L) ℂ) := fun a => by rw [Matrix.zero_mul, Matrix.mul_zero]
  have hz0 : LeftLin (F.compMulOf sort R.ι) (0 : Matrix (Fin k × L) (Fin k × L) ℂ) := fun a => by
    rw [Matrix.zero_mul, Matrix.mul_zero]
  have h0 : (0 : Matrix (Fin k' × L) (Fin k' × L) ℂ) = D.realizeMat 0 :=
    realizeMat_eq_of_wire R D hz hz0 (by rw [Matrix.zero_mul, Matrix.mul_zero])
  refine ⟨fun l r => ⟨?_, ?_, leftLin_indMat D.laws D.K _, D.realizeMat_wire (hL l r)⟩, fun l r l' r' h => ?_, ?_⟩
  · rw [← D.realizeMat_mul (hL l r) (hL l r), numTheta_idem R B hM]
  · rw [← D.realizeMat_conjTranspose (hL l r), numTheta_herm R B hM]
  · rw [← D.realizeMat_mul (hL l' r') (hL l r), numTheta_orth R B hM full l r l' r' h, ← h0]
  · have hs := realizeMat_eq_of_wire R D (G' := ∑ l ∈ Finset.univ.filter (fun l => sort l = false),
        ∑ r ∈ Finset.univ.filter (fun r => sort r = true), D.realizeMat (numTheta R B l r))
      (G := ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
        numTheta R B l r)
      (leftLin_sum _ _ fun l _ => leftLin_sum _ _ fun r _ => leftLin_indMat D.laws D.K _)
      (leftLin_sum _ _ fun l _ => leftLin_sum _ _ fun r _ => hL l r) (by
        rw [Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.sum_mul, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun r _ => D.realizeMat_wire (hL l r))
    rw [hs, numTheta_sum R B full, D.realizeMat_one]

/-- **The part of the bundle at a place, realized in the larger algebra, is generated by the lift there**
(Lemma 15.67): for the identification `J_c` of the restriction of the lift at `c` with `Θ_c (𝒩 ⊗ X̲)`, the map
`E = (K ⊗ 1) J_c` lands in `Θ'_c`, is an isometry up to the nonzero factor of the chain on the restriction of the
lift, and every left-linear map vanishing on it vanishes on `Θ'_c`. -/
theorem realizedPart_of_lift {l r : Fin (n + 2)} {hl : sort l = false} {hr : sort r = true}
    (Wc : NumberedPart B l r hl hr) :
    D.realizeMat (numTheta R B l r) * ((D.K ⊗ₖ (1 : Matrix L L ℂ)) * Wc.J R) = (D.K ⊗ₖ (1 : Matrix L L ℂ)) * Wc.J R ∧
    ((D.K ⊗ₖ (1 : Matrix L L ℂ)) * Wc.J R)ᴴ * ((D.K ⊗ₖ (1 : Matrix L L ℂ)) * Wc.J R) = D.c • Wc.bim.l (numUnit R) ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (H : Matrix (Fin k' × Z) (Fin k' × L) ℂ), LeftLin m' H →
      H * ((D.K ⊗ₖ (1 : Matrix L L ℂ)) * Wc.J R) = 0 → H * D.realizeMat (numTheta R B l r) = 0 := by
  have hL := numTheta_leftLin R B l r
  refine ⟨?_, ?_, fun H hH hE => ?_⟩
  · rw [← Matrix.mul_assoc, D.realizeMat_wire hL, Matrix.mul_assoc, Wc.numTheta_mul_J]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (D.K ⊗ₖ (1 : Matrix L L ℂ)),
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, D.iso, Matrix.mul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Wc.J_gram]
  · refine eq_zero_of_leftLin_wire D.laws D.K D.unit (leftLin_mul (leftLin_indMat D.laws D.K _) hH) ?_
    rw [Matrix.mul_assoc, D.realizeMat_wire hL, ← Wc.J_range, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc H, hE, Matrix.zero_mul]

end Realized

end SymPlGH.Paper.Section15Steps
