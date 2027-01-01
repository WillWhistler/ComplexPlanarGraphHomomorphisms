module

public import SymPlGH.Evaluation.Odd.Structure.OuterFine
public import SymPlGH.Evaluation.Odd.Structure.OuterFineLetter
public import SymPlGH.Evaluation.Odd.Structure.OuterChartNatural
public import SymPlGH.Evaluation.Odd.Structure.OuterTransit

/-!
# The right fine carrier `D_R` as a carrier of the outer code family (Theorem 15.11, Lemma 15.16)

See Section 44.

The neutral algebra `A_R` is the right carrier at grade zero; `D_R` is its subspace spanned by the uniform vectors
of the fine classes of the left chart (`fineIncidence charts.left`). The neutral passage of `O_L` compresses to the
literal exchange (`restrictPass_neutral_fine` of the left form, read with the transposed core), and the neutral
passage of `O_R` compresses to the passage `U` of Lemma 15.16 for `X = D_R`, a coisometry because
the cable of the two is
unitary (`SupportFinePalette.jointFinePassage`); so both keep the range of the incidence and `D_R` is the
restriction (`OddSupportPair.mirrorFineCarrier_of_cyclic`), with its COPY laws and the fine incidence
`J_R : D_R → A_R`.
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

/-- **Theorem 15.11 and Lemma 15.16 for `X = D_R`**: the right fine carrier `D_R`, the restriction of the right
carrier `A_R` at
grade zero along the class incidence of the left chart, passed by `O_L` by the literal exchange, with its COPY laws
and the fine incidence `J_R : D_R → A_R`. -/
theorem OddSupportPair.mirrorFineCarrier_of_cyclic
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
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)
      charts.left.chargedPassage
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) (AR : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      AR.pass true = carrierPowerPassage P_R 0 →
      AR.pass false = carrierPowerPassage Q_R ((period - 1) * 0) →
      ∃ DR : (outerCodeFamily VL VR hL hR).Carrier pair.leftSupport,
        DR.pass true = Carrier.restrictPass (carrierPowerPassage P_R 0) (fineIncidence charts.left) ∧
        DR.pass false = coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
          (X := pair.leftSupport) ∧
        (∀ t, CarrierMagic (DR.pass t)) ∧ (∀ t, CarrierRowUnit (DR.pass t)) ∧
        Carrier.Hom DR AR (fineIncidence charts.left) := by
  intro VR VL P_R Q_R hL hR AR art arf
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨X, -⟩ := pair.exists_supportFinePalette_of_cyclic C finite conj keep roots
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨b₀, hb₀⟩ := pair.left.swapShores.rightSupport_nonempty
  have : Nonempty pair.leftSupport := ⟨⟨b₀, hb₀⟩⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  set fine := fineIncidence charts.left with hfine
  have iso : fineᴴ * fine = 1 := fineIncidence_isometry charts.left
  have litL : Carrier.restrictPass (AR.pass false) fine =
      coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
        (X := pair.leftSupport) := by
    rw [arf, mul_zero, carrierPowerPassage_zero_eq_neutral]
    exact charts.leftForm.restrictPass_neutral_fine hadamard.transpose
  have coisoL : Carrier.restrictPass (AR.pass false) fine *
      (Carrier.restrictPass (AR.pass false) fine)ᴴ = 1 := by
    rw [litL]; exact literal_unitary.2
  have coisoR : Carrier.restrictPass (AR.pass true) fine *
      (Carrier.restrictPass (AR.pass true) fine)ᴴ = 1 := by
    obtain ⟨-, hV, -, -⟩ := X.jointFinePassage charts.right charts.rightForm charts.left charts.leftForm
    have e : Carrier.restrictPass (AR.pass true) fine = restrictProbePassage fine charts.right.neutralPassage := by
      rw [art]
      exact congrArg (fun M => restrictProbePassage fine M) (charts.right.carrierPowerPassage_zero_eq_neutral')
    rw [e]
    exact coisometry_of_successive_literal _ hV
  have inv : ∀ s a b, passageBlock (AR.pass s) a b * fine =
      fine * (fineᴴ * passageBlock (AR.pass s) a b * fine) := by
    intro s a b
    cases s
    · exact Carrier.keeps_of_compress_unitary (AR.magic false) fine iso coisoL a b
    · exact Carrier.keeps_of_compress_unitary (AR.magic true) fine iso coisoR a b
  have hf : fine = classIndicator (fun x => (charts.left.row x).2)
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card))) :=
    fine_eq_classIndicator _
  have hM : ∀ t, CarrierMagic ((AR.restrict fine iso inv).pass t) := by
    intro t
    cases t
    · rw [Carrier.restrict_pass, litL]; exact carrierMagic_literal
    · change CarrierMagic (Carrier.restrictPass (AR.pass true) fine)
      have iso' : fineᴴ * fine = 1 := iso
      have inv' : ∀ a b, passageBlock (carrierPowerPassage P_R 0) a b * fine =
          fine * (fineᴴ * passageBlock (carrierPowerPassage P_R 0) a b * fine) := by
        intro a b
        have e := inv true a b
        rw [art] at e
        exact e
      rw [art]
      rw [hf] at iso' inv' ⊢
      exact carrierMagic_restrictPass (carrierMagic_powerZero _ entR.magic) iso' inv'
  have hU : ∀ t, CarrierRowUnit ((AR.restrict fine iso inv).pass t) := by
    intro t
    cases t
    · rw [Carrier.restrict_pass, litL]; exact carrierRowUnit_literal
    · change CarrierRowUnit (Carrier.restrictPass (AR.pass true) fine)
      have iso' : fineᴴ * fine = 1 := iso
      rw [art]
      rw [hf] at iso' ⊢
      exact carrierRowUnit_restrictPass (carrierRowUnit_powerZero _ entR.magic) iso'
  refine ⟨AR.restrict fine iso inv, ?_, ?_, hM, hU, Carrier.Hom.restrict AR fine iso inv⟩
  · rw [Carrier.restrict_pass, art]
    rfl
  · rw [Carrier.restrict_pass]; exact litL

end SymPlGH.Evaluation.Odd
