module

public import SymPlGH.Paper.Section15StepsBundlesLongLift
public import SymPlGH.Evaluation.Frames.FrameAppendUnitLeft

/-!
# Section 15.11, group D10: the right action of the further lists, carried by `Γ`

Proof of Lemma 15.56, (i): carried by `Γ`, an element of `ℛ` acts on `𝒩' ⊗ Y` from the right by its product on the
last factor.

* `longYEquiv`, `framePassage_longOut`: the passage of `𝒩'` through a wire, carried back by `Γ`, is the passage of
  `𝒩` beside `ℛ`.
* `longOut_adjRight_tail`: `Γ r(1 ⊗ ρ) = (1 ⊗ R_ρ) Γ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section TailRight

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The coordinates `Y ⊗ 𝒩' = (Y ⊗ 𝒩) ⊗ ℛ`. -/
def longYEquiv (Y : Type) : Y × F.Tup (CodeFamily.appendSort t s) ≃ (Y × F.Tup s) × F.Tup t :=
  (Equiv.prodCongr (Equiv.refl Y) (F.tupJoinEquiv t s).symm).trans (Equiv.prodAssoc _ _ _).symm

/-- **The passage of `𝒩'` through a wire, carried back by `Γ`**, is the passage of `𝒩` beside `ℛ`. -/
theorem framePassage_longOut (Pc : F.Carrier Y) :
    F.framePassage Pc (CodeFamily.appendSort t s) * (longOut F s t Pc)ᴴ =
      (F.framePassage Pc s ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)).submatrix (longYEquiv F s t Y) id := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  ext ⟨y₁, w'⟩ ⟨⟨a, y⟩, r⟩
  rw [← F.tupJoin_tupSplit t s w']
  generalize (F.tupSplit t s w').1 = w
  generalize (F.tupSplit t s w').2 = wt
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [conjTranspose_apply, longOut_apply, submatrix_apply, longYEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply, id]
  have e : ((F.tupJoinEquiv t s).symm (F.tupJoin t s w wt)) = (w, wt) := F.tupSplit_tupJoin t s w wt
  rw [e]
  simp only [star_mul', apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul]
  have hL : ∀ (x₁ : F.Tup t) (x₂ : Y),
      F.framePassage Pc (CodeFamily.appendSort t s) (y₁, F.tupJoin t s w wt) (F.tupJoin t s a x₁, x₂) =
        ∑ m, cableBlocks (fun i => Pc.pass (s i)) w a y₁ m * cableBlocks (fun i => Pc.pass (t i)) wt x₁ m x₂ := by
    intro x₁ x₂
    change cableBlocks (fun i => Pc.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s w wt)
      (F.tupJoin t s a x₁) y₁ x₂ = _
    rw [F.cableBlocks_appendSort (fun r => Pc.pass r) t s, Matrix.mul_apply]
  simp only [hL, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  have hu' : ∀ m, ∑ x, ∑ x₁, cableBlocks (fun i => Pc.pass (s i)) w a y₁ m *
      (cableBlocks (fun i => Pc.pass (t i)) wt x₁ m x * star (cableBlocks (fun i => Pc.pass (t i)) r x₁ y x)) =
      cableBlocks (fun i => Pc.pass (s i)) w a y₁ m * (if m = y ∧ wt = r then 1 else 0) := by
    intro m
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [long_cable_unitary F t Pc wt r m y]
  rw [Finset.sum_congr rfl fun m _ => hu' m]
  by_cases hw : wt = r
  · simp only [hw, and_true, if_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rfl
  · simp [hw]

/-- **An element of `ℛ` acts from the right by its product** on `𝒩' ⊗ Y` carried by `Γ` (proof of Lemma 15.56, (i)). -/
theorem longOut_adjRight_tail (Pc : F.Carrier Y) (ρ : F.Tup t → ℂ) :
    longOut F s t Pc * adjRight F (CodeFamily.appendSort t s) Pc (tailVec F s t ρ) =
      ((1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) ⊗ₖ listRight F t ρ) * longOut F s t Pc := by
  have hA := longOut_unitary F s t Pc
  have hs := CodeFamily.cablePass_unitary (fun i => Pc.pass (s i)) (fun i => Pc.magic (s i))
  have hfp := framePassage_longOut F s t Pc
  have hR : ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F (CodeFamily.appendSort t s) (tailVec F s t ρ)).submatrix
      (longYEquiv F s t Y).symm (longYEquiv F s t Y).symm =
      (1 : Matrix (Y × F.Tup s) (Y × F.Tup s) ℂ) ⊗ₖ listRight F t ρ := by
    ext ⟨⟨y, a⟩, r⟩ ⟨⟨y', a'⟩, r'⟩
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, longYEquiv, Equiv.symm_trans_apply,
      Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, listRight, CodeFamily.tupJoinEquiv_apply]
    have e : rightMulM (F.frameMul (CodeFamily.appendSort t s)) (tailVec F s t ρ) (F.tupJoin t s a r)
        (F.tupJoin t s a' r') = (if a = a' then 1 else 0) * rightMulM (F.frameMul t) ρ r r' :=
      F.rightMulM_tailVec t s ρ a a' r r'
    rw [e]
    by_cases hy : y = y' <;> by_cases ha : a = a' <;> simp [hy, ha, Prod.ext_iff]
  have hconj : longOut F s t Pc * adjRight F (CodeFamily.appendSort t s) Pc (tailVec F s t ρ) *
      (longOut F s t Pc)ᴴ = (1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) ⊗ₖ listRight F t ρ := by
    rw [adjRight_eq_conj]
    calc longOut F s t Pc * ((F.framePassage Pc (CodeFamily.appendSort t s))ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F (CodeFamily.appendSort t s) (tailVec F s t ρ)) *
          F.framePassage Pc (CodeFamily.appendSort t s)) * (longOut F s t Pc)ᴴ
        = (F.framePassage Pc (CodeFamily.appendSort t s) * (longOut F s t Pc)ᴴ)ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F (CodeFamily.appendSort t s) (tailVec F s t ρ)) *
          (F.framePassage Pc (CodeFamily.appendSort t s) * (longOut F s t Pc)ᴴ) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by
          rw [hfp, conj_sub_equiv, hR, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hs.2, Matrix.mul_one]
  calc longOut F s t Pc * adjRight F (CodeFamily.appendSort t s) Pc (tailVec F s t ρ)
      = longOut F s t Pc * adjRight F (CodeFamily.appendSort t s) Pc (tailVec F s t ρ) *
          ((longOut F s t Pc)ᴴ * longOut F s t Pc) := by rw [hA.2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hconj]

end TailRight

end SymPlGH.Paper.Section15Steps
