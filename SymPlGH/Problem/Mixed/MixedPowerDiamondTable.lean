module

public import SymPlGH.Problem.Mixed.MixedPowerDiamondChordRead

/-!
# Contract the original marked chord between the four arms

Only the two internal chord colours are summed outside the old
coefficient. Each of those colours receives its two independently
powered arms. All original marks are read in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin 2 → Bool} (G : ResidueBoundaryGadget R word)
  (right : ∀ i, word i = true) (copies : Fin 4 → ℕ)

local notation "oldColour" => Fin l ⊕ Fin r
local notation "colour" => Fin r ⊕ Fin l
local notation "A" => Matrix.of (fun j : Fin r => fun a : Fin l => P.block a j)
local notation "cut" => G.stripGraph

/-- The arm value of the power diamond. -/
def mixedPowerDiamondArmValue (x z : Fin l) (y t : Fin r) : P.field.K :=
  P.block x y ^ copies 0 * P.block x t ^ copies 1 *
    P.block z y ^ copies 2 * P.block z t ^ copies 3

include right in
private theorem strip_right_end (b : Bool) : G.stripSide (.inl b) = true := by
  obtain ⟨i,rfl⟩ := finTwoEquiv.surjective b
  exact (G.stripSide_port i).trans (right i)

private theorem arm_product (x z : Fin l) (y t : Fin r) (η : G.StripPrivate → colour) :
    let a := extend (Sum.inr x) (Sum.inr z) (Sum.elim (fun b => cond b (Sum.inl t) (Sum.inl y)) η)
    (∏ e : Σ i : Fin 4, Fin (copies i), symmetricShoreTable A
      (a ((mixedPowerDiamond copies cut).src (.inl e))) (a ((mixedPowerDiamond copies cut).dst (.inl e)))) =
      mixedPowerDiamondArmValue copies x z y t := by
  intro a
  rw [Fintype.prod_sigma]
  simp only [mixedPowerDiamond,a,extend,Sum.elim_inr,Sum.elim_inl]
  simp [Fin.prod_univ_succ,symmetricShoreTable,forwardShoreTable,mixedPowerDiamondArmValue,mul_assoc]

private theorem chord_kernel (a b : colour) :
    symmetricShoreTable A a b = symmetricShoreTable P.block a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [symmetricShoreTable,forwardShoreTable]

/-- The powered arms multiply the exact old chord at its original
two internal pins, with their original field labels. -/
theorem mixedPowerRightChord_table
    (outside : ∀ b : Bool, R.leftOrder ∣ if b then copies 2 + copies 3 else copies 0 + copies 1)
    (balance : ∀ b : Bool, ((G.stripRightRows (.inl b)).map R.right_grade).sum % R.rightOrder =
      ((if b then copies 1 + copies 3 else copies 0 + copies 2) + (cut).degree (.inl b)) % R.rightOrder)
    (x z : Fin l) :
    (G.mixedPowerRightChord right copies outside balance).table x z =
      ∑ y : Fin r, ∑ t : Fin r, G.tensor ![Sum.inr y,Sum.inr t] * mixedPowerDiamondArmValue copies x z y t := by
  classical
  let D := G.mixedPowerRightChord right copies outside balance
  let leftRows : Bool ⊕ G.StripPrivate → List (Fin P.leftFields.length) :=
    Sum.elim (fun b => G.stripLeftRows (.inl b)) fun i => G.stripLeftRows (.inr i)
  let rightRows : Bool ⊕ G.StripPrivate → List (Fin P.rightFields.length) :=
    Sum.elim (fun b => G.stripRightRows (.inl b)) fun i => G.stripRightRows (.inr i)
  have sideAt (i : Bool ⊕ G.StripPrivate) :
      D.typed.side (.inr i) = Sum.elim (fun _ : Bool => false) (fun v => !(G.stripSide (.inr v))) i := by
    cases i <;> rfl
  have pinWeight (b : Bool) (y : Fin r) :
      G.stripMarkedWeight (.inl b) (.inr y) = gradedProductTable P.rightFields (G.stripRightRows (.inl b)) y := by
    rw [stripMarkedWeight,G.strip_right_end right b]
    rfl
  have privateWeight (i : G.StripPrivate) (a : colour) :
      (if sumColourShore a = !(G.stripSide (.inr i)) then ShoreTyped.privateMarkWeight P leftRows rightRows (.inr i)
          a else 0) =
        G.stripMarkedWeight (.inr i) a.swap := by
    rcases a with a | a <;> cases s : G.stripSide (.inr i) <;>
      simp [ShoreTyped.privateMarkWeight,leftRows,rightRows,gradedProductTable_apply,
        stripMarkedWeight,s,shoreSide,sumColourShore]
  have attachment (y t : Fin r) (η : G.StripPrivate → colour) (v : Bool ⊕ G.StripPrivate) :
      (extend (.inr x) (.inr z) (Sum.elim (fun b => cond b (.inl t) (.inl y)) η)
        (oppositeDiamondChordVertex v)).swap =
      extend (.inr y) (.inr t) (fun j => (η j).swap) v := by
    rcases v with b | i
    · cases b <;> rfl
    · rfl
  change D.table x z = _
  unfold NativeNeutralReturn.table ShoreTyped.privateMarkedPhysicalSum
  let _ : DecidableEq (Bool ⊕ G.StripPrivate) := Classical.decEq _
  change (∑ η : (Bool ⊕ G.StripPrivate) → colour,
    (∏ i, if sumColourShore (η i) = D.typed.side (.inr i) then ShoreTyped.privateMarkWeight P leftRows rightRows i
        (η i) else 0) *
      ∏ e : MixedPowerDiamondEdges copies (Fin G.input.graph.val.edges.length),
        symmetricShoreTable A (extend (.inr x) (.inr z) η ((mixedPowerDiamond copies cut).src e))
          (extend (.inr x) (.inr z) η ((mixedPowerDiamond copies cut).dst e))) = _
  simp only [sideAt]
  rw [sum_colorings_sum,sum_colorings_bool]
  simp only [Fintype.prod_sum_type,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr,Bool.cond_false,Bool.cond_true]
  simp [Fintype.sum_sum_type,sumColourShore]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro t _
  rw [← G.stripMarkedCoefficient_eq_tensor,stripMarkedCoefficient,Finset.sum_mul]
  refine Finset.sum_equiv ((Equiv.refl G.StripPrivate).arrowCongr (Equiv.sumComm (Fin r) (Fin l)))
    (fun _ => by simp) ?_
  intro η _
  have arms := arm_product G copies x z y t η
  simp only [Bool.cond_eq_ite] at arms attachment
  simp only [arms]
  have numbered : ((Equiv.refl G.StripPrivate).arrowCongr (Equiv.sumComm (Fin r) (Fin l))) η =
      fun j => (η j).swap := rfl
  simp only [numbered]
  change (ShoreTyped.privateMarkWeight P leftRows rightRows (.inl true) (.inl t) *
      ShoreTyped.privateMarkWeight P leftRows rightRows (.inl false) (.inl y) *
      ∏ i : G.StripPrivate, if sumColourShore (η i) = !(G.stripSide (.inr i)) then
        ShoreTyped.privateMarkWeight P leftRows rightRows (.inr i) (η i) else 0) * _ = _
  simp only [privateWeight]
  rw [Fintype.prod_sum_type,Fintype.prod_bool]
  have inside (b : Bool) (j : Fin r) :
      ShoreTyped.privateMarkWeight P leftRows rightRows (.inl b) (.inl j) =
        gradedProductTable P.rightFields (G.stripRightRows (.inl b)) j := by
    simp [ShoreTyped.privateMarkWeight,rightRows,gradedProductTable_apply]
  simp only [inside,mixedPowerDiamond,chord_kernel,attachment]
  simp only [extend,Sum.elim_inl,Sum.elim_inr,Bool.cond_false,Bool.cond_true,pinWeight]
  ac_rfl

end SymPlGH.TwoSorted.ResidueBoundaryGadget
