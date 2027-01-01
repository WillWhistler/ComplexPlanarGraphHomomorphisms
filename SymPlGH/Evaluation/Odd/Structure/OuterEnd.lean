module

public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Evaluation.Frames.CarrierRightUnit
public import SymPlGH.Evaluation.Odd.Structure.OuterNeutral
public import SymPlGH.Evaluation.Odd.Structure.MatrixLetter

/-!
# The letter `End(V)` is natural for the outer codes (Lemma 15.16)

Lemma 15.16 (`E_s = F(End(V_s))`, composed by the opened cap; the special host product is the opened
composition divided by `q^(1/2)`; `End V`), Theorem 15.11.

In the coordinates `|i⟩⟨j| ↔ e_i ⊗ e_j` of `End V = V ⊗ Vᵛ` (the left carriers at grades `1` and
`N − 1`), composition is `1 ⊗ cap ⊗ 1` with the cap `Vᵛ ⊗ V → A_L → ℂ`: the pointwise product of the
charge objects at grades `N − 1` and `1` (grade `N ≡ 0`) followed by the counit of `A_L` (the carrier
row sums). Both are natural for the outer codes, so the special product `matrixLetterMul` of `End V`
(`composition / q^(1/2)`) and its unit `q^(1/2) I` (the coproduct of the unit of `A_L`) are natural
(`OddSupportPair.endLetter_of_cyclic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker Classical

section Entries

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cap `Vᵛ ⊗ V → ℂ`: the pointwise product followed by the counit. -/
theorem onesRow_mul_copyAdj (j k : V) :
    (Carrier.onesRow V * (coordinateCopy (C := V))ᴴ) () (j, k) = if j = k then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Carrier.onesRow, of_apply, one_mul, conjTranspose_apply, coordinateCopy]
  by_cases e : j = k
  · subst e
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero fun b _ => by
      by_cases h : (j, k) = (b, b)
      · exact absurd (((Prod.mk.injEq _ _ _ _).mp h).1.trans ((Prod.mk.injEq _ _ _ _).mp h).2.symm) e
      · simp [h]

/-- **Composition in `End V` as a composite of the cap, the associators and the unitor.** -/
theorem matrixLetterMul_eq :
    matrixLetterMul V = matrixLetterScale V •
      (((1 : Matrix V V ℂ) ⊗ₖ Carrier.leftUnitorMat V) *
        (((1 : Matrix V V ℂ) ⊗ₖ ((Carrier.onesRow V * (coordinateCopy (C := V))ᴴ) ⊗ₖ
          (1 : Matrix V V ℂ))) *
          (((1 : Matrix V V ℂ) ⊗ₖ Carrier.assocMat V V V) * (Carrier.assocMat V V (V × V))ᴴ))) := by
  ext ⟨i, l⟩ ⟨⟨i', j⟩, ⟨k, l'⟩⟩
  rw [Matrix.smul_apply, Carrier.one_kron_mul_apply', Fintype.sum_prod_type]
  simp only [Carrier.leftUnitorMat, of_apply, Fintype.univ_punit, Finset.sum_singleton]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, one_mul]
  rw [Carrier.one_kron_kron_one_mul_apply, Fintype.sum_prod_type]
  simp only [Carrier.one_kron_assoc_mul_apply, Carrier.assocMat_adj_apply, onesRow_mul_copyAdj]
  simp only [matrixLetterMul, of_apply, Prod.mk.injEq]
  by_cases h : i = i' ∧ j = k ∧ l' = l
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [ite_eq_right h]
    have hz : ∀ x x₁ : V, (if x = x₁ then (1 : ℂ) else 0) *
        (if (i' = i ∧ j = x) ∧ k = x₁ ∧ l' = l then 1 else 0) = 0 := by
      intro x x₁
      by_cases e : x = x₁
      · subst e
        rw [ite_eq_left rfl, one_mul]
        exact ite_eq_right fun hh => h ⟨hh.1.1.symm, hh.1.2.trans hh.2.1.symm, hh.2.2⟩
      · rw [ite_eq_right e, zero_mul]
    simp only [hz, Finset.sum_const_zero, smul_zero]

/-- **The unit of `End V`** is `q^(1/2)` times the coproduct of the unit. -/
theorem matrixLetterUnit_eq :
    matrixLetterUnit V = ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) •
      (coordinateCopy (C := V) * (Carrier.onesRow V)ᴴ) := by
  ext ⟨i, j⟩ u
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [matrixLetterUnit, of_apply, coordinateCopy, Carrier.onesRow, conjTranspose_apply,
    star_one, mul_one]
  by_cases e : i = j
  · subst e
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · rw [ite_eq_right e]
    rw [Finset.sum_eq_zero fun b _ => by
      by_cases h : (i, j) = (b, b)
      · exact absurd (((Prod.mk.injEq _ _ _ _).mp h).1.trans ((Prod.mk.injEq _ _ _ _).mp h).2.symm) e
      · simp [h], smul_zero]

/-- The cup `ℂ → V ⊗ Vᵛ`: the unit of `A_L` followed by the coproduct. -/
theorem copy_mul_onesRowAdj (i j : V) :
    (coordinateCopy (C := V) * (Carrier.onesRow V)ᴴ) (i, j) () = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [coordinateCopy, Carrier.onesRow, conjTranspose_apply, of_apply, star_one, mul_one]
  by_cases e : i = j
  · subst e
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero fun b _ => by
      by_cases h : (i, j) = (b, b)
      · exact absurd (((Prod.mk.injEq _ _ _ _).mp h).1.trans ((Prod.mk.injEq _ _ _ _).mp h).2.symm) e
      · simp [h]

/-- **The snake of the cup and cap on `V`**: `(1 ⊗ cap)(cup ⊗ 1) = 1`. -/
theorem copy_snake_left :
    Carrier.rightUnitorMat V * ((1 : Matrix V V ℂ) ⊗ₖ (Carrier.onesRow V * (coordinateCopy (C := V))ᴴ)) *
        (Carrier.assocMat V V V)ᴴ *
        ((coordinateCopy (C := V) * (Carrier.onesRow V)ᴴ) ⊗ₖ (1 : Matrix V V ℂ)) *
        (Carrier.leftUnitorMat V)ᴴ = 1 := by
  have ec : Carrier.onesRow V * (coordinateCopy (C := V))ᴴ =
      Matrix.of fun _ (p : V × V) => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext u ⟨j, k⟩; exact onesRow_mul_copyAdj j k
  have eu : coordinateCopy (C := V) * (Carrier.onesRow V)ᴴ =
      Matrix.of fun (p : V × V) _ => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext ⟨i, j⟩ u; exact copy_mul_onesRowAdj i j
  rw [ec, eu]
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Carrier.assocMat, of_apply,
    Fintype.univ_punit, Finset.sum_singleton]
  simp [ite_and, apply_ite (starRingEnd ℂ)]
  by_cases h : a = b <;> simp [h, Ne.symm]

/-- **The snake of the cup and cap on `Vᵛ`**: `(cap ⊗ 1)(1 ⊗ cup) = 1`. -/
theorem copy_snake_right :
    Carrier.leftUnitorMat V * ((Carrier.onesRow V * (coordinateCopy (C := V))ᴴ) ⊗ₖ (1 : Matrix V V ℂ)) *
        Carrier.assocMat V V V *
        ((1 : Matrix V V ℂ) ⊗ₖ (coordinateCopy (C := V) * (Carrier.onesRow V)ᴴ)) *
        (Carrier.rightUnitorMat V)ᴴ = 1 := by
  have ec : Carrier.onesRow V * (coordinateCopy (C := V))ᴴ =
      Matrix.of fun _ (p : V × V) => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext u ⟨j, k⟩; exact onesRow_mul_copyAdj j k
  have eu : coordinateCopy (C := V) * (Carrier.onesRow V)ᴴ =
      Matrix.of fun (p : V × V) _ => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext ⟨i, j⟩ u; exact copy_mul_onesRowAdj i j
  rw [ec, eu]
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Carrier.assocMat, of_apply,
    Fintype.univ_punit, Finset.sum_singleton]
  simp [ite_and, apply_ite (starRingEnd ℂ)]
  by_cases h : a = b <;> simp [h, Ne.symm]

end Entries

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The special product and the unit of `End V` are natural for the
outer codes** (Lemmas 15.16 and 13.19), on the tensor of the left carriers at grades `1` and `N − 1`, and so are the
cap
`Vᵛ ⊗ V → ℂ` and the cup `ℂ → V ⊗ Vᵛ` (the carrier at grade `N − 1` is the dual of the carrier at
grade `1`). -/
theorem OddSupportPair.endLetterDual_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (hadamard : (core D.presentation).IsHadamard) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
      charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (L1 Lv : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      L1.pass true = carrierPowerPassage P_L 1 ∧
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) ∧
      Lv.pass true = carrierPowerPassage P_L (period - 1) ∧
      Lv.pass false = carrierPowerPassage Q_L ((period - 1) * (period - 1)) ∧
      Carrier.Hom ((L1.tensor Lv).tensor (L1.tensor Lv)) (L1.tensor Lv) (matrixLetterMul (Fin q)) ∧
      Carrier.Hom (Carrier.unitC _) (L1.tensor Lv) (matrixLetterUnit (Fin q)) ∧
      Carrier.Hom (Lv.tensor L1) (Carrier.unitC _)
        (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ∧
      Carrier.Hom (Carrier.unitC _) (L1.tensor Lv)
        (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) := by
  intro VR VL P_L Q_L
  have pos := C.entryPositive
  obtain ⟨hL, hR, AL, l0t, l0f, -, hU0, -, -⟩ :=
    pair.neutralCarrier_of_cyclic C finite charts conj keep roots hadamard
  obtain ⟨hL1, hR1, -, ⟨L1, l1t, l1f⟩⟩ :=
    pair.outerCarriers_of_cyclic C finite charts conj keep roots 1
  obtain ⟨hLv, hRv, -, ⟨Lv, lvt, lvf⟩⟩ :=
    pair.outerCarriers_of_cyclic C finite charts conj keep roots (period - 1)
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨-, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support hadamard
  have modR : (period - 1 + 1) % period = 0 % period := by
    rw [Nat.sub_add_cancel pos, Nat.mod_self, Nat.zero_mod]
  have modR' : (1 + (period - 1)) % period = 0 % period := by
    rw [Nat.add_sub_cancel' pos, Nat.mod_self, Nat.zero_mod]
  have modL : ((period - 1) * (period - 1) + (period - 1) * 1) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.sub_add_cancel pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  have modL' : ((period - 1) * 1 + (period - 1) * (period - 1)) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  -- the product `Vᵛ ⊗ V → A_L` and the coproduct `A_L → V ⊗ Vᵛ`
  have hcopy : Carrier.Hom (Lv.tensor L1) AL (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, lvf, l1f, l0f]
      have e := carrierPowerPassage_copyProduct Q_L entL.normal entL.magic
        ((period - 1) * (period - 1)) ((period - 1) * 1)
      dsimp only at e
      rw [lawsQL.power_mod modL] at e
      exact e
    · rw [Carrier.tensor_pass, lvt, l1t, l0t]
      have e := carrierPowerPassage_copyProduct P_L normalPL gramPL (period - 1) 1
      dsimp only at e
      rw [lawsPL.power_mod modR] at e
      exact e
  have hΔ : Carrier.Hom AL (L1.tensor Lv) (coordinateCopy (C := Fin q)) := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, lvf, l1f, l0f]
      have e := carrierPowerPassage_copyCoproduct Q_L entL.normal entL.magic ((period - 1) * 1)
        ((period - 1) * (period - 1))
      dsimp only at e
      rw [lawsQL.power_mod modL'] at e
      exact e
    · rw [Carrier.tensor_pass, lvt, l1t, l0t]
      have e := carrierPowerPassage_copyCoproduct P_L normalPL gramPL 1 (period - 1)
      dsimp only at e
      rw [lawsPL.power_mod modR'] at e
      exact e
  have hcap := hcopy.comp (Carrier.hom_counit AL hU0)
  refine ⟨hL, hR, L1, Lv, l1t, l1f, lvt, lvf, ?_, ?_, hcap,
    (Carrier.hom_counit AL hU0).adjoint.comp hΔ⟩
  · rw [matrixLetterMul_eq]
    exact Carrier.Hom.smul _ ((((Carrier.Hom.assoc L1 Lv (L1.tensor Lv)).adjoint.comp
      (Carrier.Hom.kron (Carrier.Hom.id L1) (Carrier.Hom.assoc Lv L1 Lv))).comp
      (Carrier.Hom.kron (Carrier.Hom.id L1) (Carrier.Hom.kron hcap (Carrier.Hom.id Lv)))).comp
      (Carrier.Hom.kron (Carrier.Hom.id L1) (Carrier.hom_unitor Lv)))
  · rw [matrixLetterUnit_eq]
    exact Carrier.Hom.smul _ ((Carrier.hom_counit AL hU0).adjoint.comp hΔ)

end SymPlGH.Evaluation.Odd
