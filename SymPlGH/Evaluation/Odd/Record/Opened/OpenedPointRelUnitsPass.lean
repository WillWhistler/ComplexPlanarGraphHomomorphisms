module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Codes.PassedRelUnits
public import SymPlGH.Evaluation.Odd.Codes.MiddleRelUnitOff
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# The passed slices at the relative units are the heads, from the unit law of the first-letter passage
(Lemma 15.17)

See Lemma 15.17.

The passage of a code through the first letter carries its unit literally (`MatrixPassNatural unitCarrierPassage S η`:
`Σ_x η_x S_(k x) = η_k`), so the unit law of the passed partition, `ρ(η) = 1`, is the unit law `Q(η) = 1` of the
reference action. With the relative units summing to `η` and vanishing for `Q` off the copied pin, `Q(e_o) = 1`, and the
passed partition at the relative unit `e_t` is the head `B_(o t) ⊗ 1` (`refPassedPartition_relUnit_of_passUnit`). No
condition on the rows of the old blocks `B` is used. At the action of the points of a comparison code:
`openedPointAction_relUnit_of_passUnit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y₁ Y₂ H Λ T : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H]
  [DecidableEq H] [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

private theorem sum_kron_one'' {ι m n p : Type} [Fintype ι] [DecidableEq p] (A : ι → Matrix m n ℂ) :
    (∑ i, A i) ⊗ₖ (1 : Matrix p p ℂ) = ∑ i, A i ⊗ₖ (1 : Matrix p p ℂ) := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- **The unit law of the passed partition is the unit law of the reference action** when the passage carries the
unit literally: `ρ(η) = Q(η)`. -/
theorem refPassedPartition_unit (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H)
    (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (η : H → ℂ)
    (hSη : MatrixPassNatural unitCarrierPassage S (Matrix.of fun h (_ : Unit) => η h)) :
    ∑ x, η x • refPassedPartition S ι Q x = ∑ l, η (ι l) • Q l := by
  have hb := (matrixPassNatural_iff_block _ _ _).mp hSη
  have hk : ∀ k, ∑ x, η x • passageBlock S k x = η k • (1 : Matrix Y₁ Y₁ ℂ) := by
    intro k
    have e := hb k ()
    simp only [Matrix.of_apply, Fintype.univ_unit, Finset.sum_singleton] at e
    rw [e]
    congr 1
  unfold refPassedPartition
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ∑ x, η x • (Q l * (passageBlock S (ι l) x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      Q l * ((∑ x, η x • passageBlock S (ι l) x) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    rw [sum_kron_one'', Matrix.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Matrix.smul_kronecker, Matrix.mul_smul]
  rw [e, hk, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.mul_one]

/-- **The passed partition at the relative units is the head, from the unit law of the first-letter passage**: `ρ(e_t) = B_(o t) ⊗ 1`. -/
theorem refPassedPartition_relUnit_of_passUnit (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H)
    (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (a : H → T → ℂ) (B : T → T → Matrix Y₁ Y₁ ℂ) (o : T) (η : H → ℂ)
    (hnat : ∀ l t, ∑ x, a x t • passageBlock S (ι l) x = ∑ u, a (ι l) u • B u t)
    (hoff : ∀ u, u ≠ o → ∑ l, a (ι l) u • Q l = 0) (hsum : ∀ x, ∑ t, a x t = η x)
    (hunit : ∑ x, η x • refPassedPartition S ι Q x = 1)
    (hSη : MatrixPassNatural unitCarrierPassage S (Matrix.of fun h (_ : Unit) => η h)) (t : T) :
    ∑ x, a x t • refPassedPartition S ι Q x = B o t ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  have hQ : ∑ u, ∑ l, a (ι l) u • Q l = 1 := by
    rw [← hunit, refPassedPartition_unit S ι Q η hSη, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, hsum]
  exact refPassedPartition_relUnit S ι Q a B o hnat (refAction_relUnit ι Q a o hoff hQ) t

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

/-- **The action of the points of a comparison code at its relative units is the head**, from the pin support of
the coordinates, the relative left action and the unit law of the first-letter passage. -/
theorem openedPointAction_relUnit_of_passUnit
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2) (B : Matrix (Fin q × (S.outer.X false × S.outer.X true)) ((S.outer.X false × S.outer.X true) × Fin q) ℂ)
    (a : Matrix ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H (S.outer.X false × S.outer.X true) ℂ)
    (o : S.outer.X false × S.outer.X true)
    (hpass : MatrixPassNatural B
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j)))
      a)
    (hAct : ∀ t v, t ≠ o → Act j (t, v) = 0)
    (hrel : ∀ p, (openedCodeOpening Dt L (RNatSort.comp j)).emb *
        frobeniusLeftAction ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).m
          (Matrix.of fun h (_ : Unit) => a h p) =
      diagonal (fun x : openedIdx S (Dt (RNatSort.comp j)).word => if x.1 = p then (1 : ℂ) else 0) *
        (openedCodeOpening Dt L (RNatSort.comp j)).emb)
    (hP : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).P = 1)
    (hsum : ∀ x, ∑ t, a x t = ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η x ())
    (hunit : ∑ x, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η x () •
      placeSlice (openedPointAction Dt L Act j) x = 1)
    (hpassU : MatrixPassNatural unitCarrierPassage
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j)))
      ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η) (t : S.outer.X false × S.outer.X true) :
    ∑ x, a x t • placeSlice (openedPointAction Dt L Act j) x =
      passageBlock B o t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hnat := (matrixPassNatural_iff_block B _ a).mp hpass
  have hoff := middleAction_relUnit_off ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j)))
    (openedCodeOpening Dt L (RNatSort.comp j)).emb (Act j) o hAct (fun x u => a x u) hrel
    (fun p => by rw [hP, Matrix.one_mul])
  exact refPassedPartition_relUnit_of_passUnit _ id _ (fun x u => a x u) (fun u t => passageBlock B u t) o
    (fun x => ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η x ())
    (fun l t => hnat l t) hoff hsum hunit hpassU t

end SymPlGH.Evaluation.Odd.Record
