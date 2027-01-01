module

public import SymPlGH.Paper.Section13ConjugationEveryField
public import SymPlGH.Even.Direct.ClassVariants
public import SymPlGH.Even.Direct.CarryVariantTransport
public import SymPlGH.Even.Direct.KeyVariantReads
public import SymPlGH.Even.Direct.Even.EvenTableVariants
public import SymPlGH.Paper.Section14StepsLabelsPassColour

/-!
# Lemmas 14.24 and 14.41 as printed, with no condition on the field

The statements of these lemmas are proved over a field that contains the balanced copy scales
`√n`, `n ≤ q`. Every cyclic datum is presented, with the same weighted matrix, over such a field
(`conjugation_of_entries`, the replica of degree one), with finite raw type when the datum has it;
the statements hold at that presentation.

* `lemma_14_24_printed`: Lemma 14.24 (the label wires: the passages of the square classes).
* `lemma_14_41_printed`: Lemma 14.41 (the passages of the family through the colour wires).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition

/-- **Lemma 14.24 (label wires and their passages)**, as printed, with no condition on the field: every cyclic
datum is presented with the same weighted matrix over a field containing the balanced copy scales,
with finite raw type when the datum has it, and there, at finite type: the class variants
(the realisable passages of the wire of the square classes through the colour wire of the left
side) are finitely many; (a) every copy passes every letter of the table by a realisable passage,
the same for all copies at the shared letters; (b) the passage carried through a right carry is a
passage of the class variants and the transport is injective; (c) so every carry permutes the
variants, sending the variant of its first source (`c_a`) to that of its last (`c_{a-2}`), and
every letter whose key is not shared (a displacement wire) fixes each of them. -/
theorem lemma_14_24_printed_core {q : ℕ} [Nonempty (Fin (q ^ 1))] {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {period' : ℕ} (Cp : FramedCyclicPresentation D period') :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period'),
      SymPlGH.Paper.Section15.RootsPresentationOf D Cp D' C' ∧ (Cp.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∃ fixed : (∀ n ≤ q ^ 1, ∃ root : D'.presentation.field.K,
          D'.presentation.field.complexEmbedding root = balancedCopyScale n),
        ∀ {period phasePeriod : ℕ}
          {L : NativeUniformCodeModel (P := D'.presentation) D'.residuePalette false
            (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin (q ^ 1) ↪ Fin (q ^ 1) ⊕ Fin (q ^ 1))
            D'.presentation.field.complexEmbedding}
          {T : NativeUniformCodeModel (P := D'.presentation) D'.residuePalette true
            (FieldReaderCycle.rightCarryColour (q ^ 1) (q ^ 1)) D'.presentation.field.complexEmbedding}
          (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
          (C : D'.RightEntranceCarriers DR.control period phasePeriod)
          (finite : ∀ (m : ℕ) (word : Fin m → Bool),
            (ResidueBoundaryGadget.rays D'.residuePalette word).Finite),
          type_of% (classVariants_finite D' DL DR C finite) ∧
          type_of% (exists_keyVariantReads D' DL DR C fixed finite) ∧
          type_of% (carryVariantMap_slide_mem D' DL DR C fixed finite) ∧
          (∀ tag, type_of% (carryVariant_injective D' DL DR C fixed finite tag)) ∧
          (∀ tag, type_of% (carryVariantPerm_sourceVariant D' DL DR C fixed finite tag)) ∧
          type_of% (tablePerm_of_not_shared D' DL DR C fixed finite) := by
  obtain ⟨P', R', D', C', rep, roots, -, -, finite'⟩ := conjugation_of_entries Cp
  exact ⟨P', R', D', C', rep, finite', roots.lower.2, fun DL DR C finite =>
    ⟨classVariants_finite D' DL DR C finite, exists_keyVariantReads D' DL DR C roots.lower.2 finite,
      carryVariantMap_slide_mem D' DL DR C roots.lower.2 finite,
      fun tag => carryVariant_injective D' DL DR C roots.lower.2 finite tag,
      fun tag => carryVariantPerm_sourceVariant D' DL DR C roots.lower.2 finite tag,
      tablePerm_of_not_shared D' DL DR C roots.lower.2 finite⟩⟩

/-- **Lemma 14.41 (Step 3: the passages)**, as printed, with no condition on the field: every
cyclic datum is presented with the same weighted matrix over a field containing the balanced copy
scales, with finite raw type when the datum has it, and there each wire of the family passes the
colour wire of each side by a realisable passage between label wires, and these passages satisfy
the Yang–Baxter relation with the passages among the wires of the family. -/
theorem lemma_14_41_printed {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {period' : ℕ} (Cp : FramedCyclicPresentation D period') :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period'),
      SymPlGH.Paper.Section15.RootsPresentationOf D Cp D' C' ∧ (Cp.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∃ fixed : (∀ n ≤ q ^ 1, ∃ root : D'.presentation.field.K,
          D'.presentation.field.complexEmbedding root = balancedCopyScale n),
        ∀ (positive : 0 < q ^ 1) {period phasePeriod : ℕ}
          {QL : NativeUniformCodeModel (P := D'.presentation) D'.residuePalette false
            (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin (q ^ 1) ↪ Fin (q ^ 1) ⊕ Fin (q ^ 1))
            D'.presentation.field.complexEmbedding}
          {QR : NativeUniformCodeModel (P := D'.presentation) D'.residuePalette true
            (FieldReaderCycle.rightCarryColour (q ^ 1) (q ^ 1)) D'.presentation.field.complexEmbedding}
          (BL : NativeBankShoreData QL) (BR : NativeBankShoreData QR)
          (C : D'.RightEntranceCarriers BR.control period phasePeriod)
          [Fintype (SymPlGH.Envelope.FieldReaderClass
            (FieldReaderCycle.rightPowerConjugateRows (P := D'.presentation) BR.control.conjugate 2))],
          type_of% (SymPlGH.Paper.StepsLabelsPass.labels_pass_colours D' positive BL BR C fixed) := by
  obtain ⟨P', R', D', C', rep, roots, -, -, finite'⟩ := conjugation_of_entries Cp
  exact ⟨P', R', D', C', rep, finite', roots.lower.2, fun positive {_ _ _ _} BL BR C _ =>
    SymPlGH.Paper.StepsLabelsPass.labels_pass_colours D' positive BL BR C roots.lower.2⟩

end SymPlGH.Paper.PrintedFirstB
