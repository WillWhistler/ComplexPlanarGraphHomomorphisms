module

public import SymPlGH.Paper.Section15CentreWireNative

/-!
# The summand columns read the unit of the reference (Lemma 15.17(b), step 15.p.4)

The cup `mNᴴ ηN` of the passed algebra has the counit `ηN` (`CentreTowerData.cup_counit`). Through the embedding `φ`
of the passed algebra into the host, at every stage of the centre tower the summand column of a copy, its host leg
read by `(φ ηN)ᴴ`, is the unit of the stage scaled by the Gram of the embedding (`CentreTowerData.summand_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace CentreTowerData

variable {D : CentreTowerData}

/-- **The counit of the cup**, as matrices: `(1 ⊗ ηNᴴ) mNᴴ ηN = ηN`. -/
theorem cup_counit_mat : (insertRightUnit D.E₀.ηN)ᴴ * D.cup = D.E₀.ηN := by
  have h := congrArg conjTranspose D.E₀.lawsN.rightUnit
  rw [conjTranspose_mul, conjTranspose_one] at h
  unfold cup
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- **The counit of the cup**: `(1 ⊗ ηNᴴ) mNᴴ ηN = ηN`. -/
theorem cup_counit (a : D.N) : ∑ b, star (D.E₀.ηN b ()) * D.cup (a, b) () = D.E₀.ηN a () := by
  have e := congrFun (congrFun (cup_counit_mat (D := D)) a) ()
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e]
  symm
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [insertRightUnit, conjTranspose_apply, kroneckerMap_apply]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [insertRightUnit, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, ha']
  · simp

/-- **The host cup read by `(φ ηN)ᴴ`** is the counit, scaled by the Gram of the embedding. -/
theorem hostCup_counit {s : ℂ} (hs : D.embᴴ * D.emb = s • 1) (a : D.N) :
    ∑ h, star ((D.emb * D.E₀.ηN) h ()) * D.hostCup (a, h) () = s * D.E₀.ηN a () := by
  have hs' : ∀ b b', ∑ h, star (D.emb h b') * D.emb h b = s * (if b' = b then 1 else 0) := by
    intro b b'
    have e := congrFun (congrFun hs b') b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
    simpa only [conjTranspose_apply] using e
  have hc : ∀ h, D.hostCup (a, h) () = ∑ b, D.emb h b * D.cup (a, b) () := by
    intro h
    unfold hostCup
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp [kroneckerMap_apply]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
    · simp
  calc ∑ h, star ((D.emb * D.E₀.ηN) h ()) * D.hostCup (a, h) ()
      = ∑ h, ∑ b', ∑ b, star (D.E₀.ηN b' ()) * D.cup (a, b) () * (star (D.emb h b') * D.emb h b) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hc h, Matrix.mul_apply, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul']
        ring
    _ = ∑ b', ∑ b, star (D.E₀.ηN b' ()) * D.cup (a, b) () * ∑ h, star (D.emb h b') * D.emb h b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ b', star (D.E₀.ηN b' ()) * D.cup (a, b') () * s := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        simp only [hs']
        rw [Finset.sum_eq_single b']
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
    _ = s * D.E₀.ηN a () := by
        rw [← Finset.sum_mul, cup_counit, mul_comm]

/-- **The summand column of a copy, its host leg read by `(φ ηN)ᴴ`, is the unit of the stage** scaled by the Gram
`s` of the embedding. -/
theorem summand_counit {s : ℂ} (hs : D.embᴴ * D.emb = s • 1) : ∀ (n : ℕ) (i : Fin n) (x : (D.stage n).X),
    ∑ h, star ((D.emb * D.E₀.ηN) h ()) * (D.stage n).summand i (x, h) () = s * (D.stage n).η x ()
  | 0, i, _ => i.elim0
  | n + 1, i, x => by
    induction i using Fin.lastCases with
    | last =>
      rw [show (D.stage (n + 1)).summand (Fin.last n) = (D.stage n).mark from (D.stage n).succ_summand_last]
      obtain ⟨x', a⟩ := x
      have hw : ∀ h, (D.stage n).mark ((x', a), h) () = (D.stage n).η x' () * D.hostCup (a, h) () := fun h => rfl
      calc ∑ h, star ((D.emb * D.E₀.ηN) h ()) * (D.stage n).mark ((x', a), h) ()
          = ∑ h, (D.stage n).η x' () * (star ((D.emb * D.E₀.ηN) h ()) * D.hostCup (a, h) ()) :=
            Finset.sum_congr rfl fun h _ => by rw [hw h]; ring
        _ = s * ((D.stage n).η x' () * D.E₀.ηN a ()) := by rw [← Finset.mul_sum, hostCup_counit hs]; ring
        _ = s * columnTensor (D.stage n).η D.E₀.ηN (x', a) () := by rw [columnTensor_apply]
        _ = _ := rfl
    | cast i =>
      rw [show (D.stage (n + 1)).summand i.castSucc =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.stage n).summand i from
        (D.stage n).succ_summand_castSucc i]
      obtain ⟨x', a⟩ := x
      have hw : ∀ h, (((D.stage n).E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.stage n).summand i) ((x', a), h) () =
          D.E₀.ηN a () * (D.stage n).summand i (x', h) () := by
        intro h
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x']
        · rw [Finset.sum_eq_single h]
          · simp [PassedAlgebra.extK, kroneckerMap_apply]
          · intro h' _ hh'
            simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hh']
          · simp
        · intro x'' _ hx''
          refine Finset.sum_eq_zero fun h' _ => ?_
          simp [PassedAlgebra.extK, kroneckerMap_apply, Ne.symm hx'']
        · simp
      calc ∑ h, star ((D.emb * D.E₀.ηN) h ()) *
            (((D.stage n).E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.stage n).summand i) ((x', a), h) ()
          = ∑ h, D.E₀.ηN a () * (star ((D.emb * D.E₀.ηN) h ()) * (D.stage n).summand i (x', h) ()) :=
            Finset.sum_congr rfl fun h _ => by rw [hw h]; ring
        _ = s * ((D.stage n).η x' () * D.E₀.ηN a ()) := by
            rw [← Finset.mul_sum, summand_counit hs n i x']; ring
        _ = s * columnTensor (D.stage n).η D.E₀.ηN (x', a) () := by rw [columnTensor_apply]
        _ = _ := rfl

end CentreTowerData

end SymPlGH.Paper.Section15
