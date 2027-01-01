module

public import SymPlGH.Evaluation.Odd.Structure.OuterHostDual
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# The right carriers of the mirror shore at a support pair (Lemma 15.16)

Lemma 15.16 (the same steps on the other shore, with `l` in place of `p`, `N'` in place of `N` and the source
identification of `W` with `F(V_(R,-1))`), Theorem 15.11.

`OddSupportPair.mirrorCarriers_of_cyclic`: at a support pair of a cyclic datum, for given carriers `A_R`,
`V = V_(L,1)` and `Vᵛ = V_(L,-1)` of the outer code family, the right carriers `V_(R,-1)` (grade `1` for `O_R`) and
`V_(R,1)` (grade `N − 1` for `O_R`) with, all natural for both outer codes:
* the sources `H : V_(R,-1) → V` and `conj H : V_(R,1) → Vᵛ`;
* the coproducts `A_R → V_(R,-1) ⊗ V_(R,1)` and `A_R → V_(R,1) ⊗ V_(R,-1)`;
* the pointwise products `V_(R,-1) ⊗ A_R → V_(R,-1)` and `A_R ⊗ V_(R,-1) → V_(R,-1)`, the two actions of
  `N' = F(A_R)`;
* the cap `V_(R,1) ⊗ V_(R,-1) → ℂ` and the cup `ℂ → V_(R,-1) ⊗ V_(R,1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The right carriers of the mirror shore** (Lemma 15.16), with the sources, the coproducts of `A_R`, the
pointwise products of `V_(R,-1)` with `A_R`, and the cap and the cup of `V_(R,-1)`, natural for both outer codes. -/
theorem OddSupportPair.mirrorCarriers_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) (AR L1 Lv : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      AR.pass true = carrierPowerPassage P_R 0 →
      AR.pass false = carrierPowerPassage Q_R ((period - 1) * 0) →
      L1.pass true = carrierPowerPassage P_L 1 →
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) →
      Lv.pass true = carrierPowerPassage P_L (period - 1) →
      Lv.pass false = carrierPowerPassage Q_L ((period - 1) * (period - 1)) →
      ∃ R1 Rv : (outerCodeFamily VL VR hL hR).Carrier (Fin q),
        R1.pass true = carrierPowerPassage P_R 1 ∧
        R1.pass false = carrierPowerPassage Q_R ((period - 1) * 1) ∧
        Rv.pass true = carrierPowerPassage P_R (period - 1) ∧
        Rv.pass false = carrierPowerPassage Q_R ((period - 1) * (period - 1)) ∧
        Carrier.Hom R1 L1 (core D.presentation) ∧ Carrier.Hom Rv Lv ((core D.presentation).map star) ∧
        Carrier.Hom AR (R1.tensor Rv) (coordinateCopy (C := Fin q)) ∧
        Carrier.Hom AR (Rv.tensor R1) (coordinateCopy (C := Fin q)) ∧
        Carrier.Hom (R1.tensor AR) R1 (coordinateCopy (C := Fin q))ᴴ ∧
        Carrier.Hom (AR.tensor R1) R1 (coordinateCopy (C := Fin q))ᴴ ∧
        Carrier.Hom (Rv.tensor R1) (Carrier.unitC _)
          (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ∧
        Carrier.Hom (Carrier.unitC _) (R1.tensor Rv)
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) := by
  intro VR VL P_R P_L Q_L Q_R hL hR AR L1 Lv art arf l1t l1f lvt lvf
  have pos := C.entryPositive
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨hL', hR', -, AR', L1', Lv', R1, Rv, -, -, -, -, r0t, r0f, l1t', l1f', lvt', lvf', -, -, -, -, -, -,
    r1t, r1f, rvt, rvf, hW1, hWv, hΔ, hΔc, -⟩ := pair.outerConjCharts_of_cyclic C finite charts conj keep roots
  have eA : AR' = AR := Carrier.ext_pass (funext fun s => by
    cases s
    · exact r0f.trans arf.symm
    · exact r0t.trans art.symm)
  have e1 : L1' = L1 := Carrier.ext_pass (funext fun s => by
    cases s
    · exact l1f'.trans l1f.symm
    · exact l1t'.trans l1t.symm)
  have ev : Lv' = Lv := Carrier.ext_pass (funext fun s => by
    cases s
    · exact lvf'.trans lvf.symm
    · exact lvt'.trans lvt.symm)
  subst AR L1 Lv
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨lawsPR, -, -, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalQR, gramQR⟩ := charts.leftForm.chargedSourceTransport_support hadamard.transpose
  have hUA : ∀ t, CarrierRowUnit (AR'.pass t) := by
    intro t
    cases t
    · rw [r0f, mul_zero]; exact carrierRowUnit_powerZero _ gramQR
    · rw [r0t]; exact carrierRowUnit_powerZero _ entR.magic
  have modR : (period - 1 + 1) % period = 0 % period := by
    rw [Nat.sub_add_cancel pos, Nat.mod_self, Nat.zero_mod]
  have modL : ((period - 1) * (period - 1) + (period - 1) * 1) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.sub_add_cancel pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  -- the pointwise products `V_(R,-1) ⊗ A_R → V_(R,-1)` and `A_R ⊗ V_(R,-1) → V_(R,-1)`
  have hρ : Carrier.Hom (R1.tensor AR') R1 (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, r0f, r1f]
      have e := carrierPowerPassage_copyProduct Q_R normalQR gramQR ((period - 1) * 1) ((period - 1) * 0)
      dsimp only at e
      rw [show (period - 1) * 1 + (period - 1) * 0 = (period - 1) * 1 by ring] at e
      exact e
    · rw [Carrier.tensor_pass, r0t, r1t]
      have e := carrierPowerPassage_copyProduct P_R entR.normal entR.magic 1 0
      dsimp only at e
      rw [add_zero] at e
      exact e
  have hlam : Carrier.Hom (AR'.tensor R1) R1 (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, r0f, r1f]
      have e := carrierPowerPassage_copyProduct Q_R normalQR gramQR ((period - 1) * 0) ((period - 1) * 1)
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * 1 = (period - 1) * 1 by ring] at e
      exact e
    · rw [Carrier.tensor_pass, r0t, r1t]
      have e := carrierPowerPassage_copyProduct P_R entR.normal entR.magic 0 1
      dsimp only at e
      rw [zero_add] at e
      exact e
  -- the product `V_(R,1) ⊗ V_(R,-1) → A_R`, the cap and the cup
  have hcopy : Carrier.Hom (Rv.tensor R1) AR' (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, rvf, r1f, r0f]
      have e := carrierPowerPassage_copyProduct Q_R normalQR gramQR
        ((period - 1) * (period - 1)) ((period - 1) * 1)
      dsimp only at e
      rw [lawsQR.power_mod modL] at e
      exact e
    · rw [Carrier.tensor_pass, rvt, r1t, r0t]
      have e := carrierPowerPassage_copyProduct P_R entR.normal entR.magic (period - 1) 1
      dsimp only at e
      rw [lawsPR.power_mod modR] at e
      exact e
  exact ⟨R1, Rv, r1t, r1f, rvt, rvf, hW1, hWv, hΔ, hΔc, hρ, hlam, hcopy.comp (Carrier.hom_counit AR' hUA),
    (Carrier.hom_counit AR' hUA).adjoint.comp hΔ⟩

end SymPlGH.Evaluation.Odd
