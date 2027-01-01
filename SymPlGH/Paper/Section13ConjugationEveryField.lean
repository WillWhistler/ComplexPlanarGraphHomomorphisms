module

public import SymPlGH.Paper.Section13LabelsPassPrinted
public import SymPlGH.Paper.Section13LabelsEntriesPrinted
public import SymPlGH.Paper.Section14BothLegsPrinted
public import SymPlGH.Paper.Section14SidePrinted
public import SymPlGH.Paper.Section15RootsPresentation

/-!
# Corollary 13.8, Lemma 13.13 and Lemmas 14.27, 14.30, 14.31 with no condition on the field

These statements are proved over a field closed under complex conjugation (a conjugation of the field compatible with
the complex embedding): the scalars of realisable maps are written in the field, and the adjoint of a realisable map
is realisable with the conjugate scalar. The print fixes a number field that contains the entries, and its
computation moves to a field closed under conjugation. Every cyclic datum is presented, with the same weighted matrix
(the same entries, normalized source, fields of the two sides with their grades, tag period and framed orders), over a
field with a conjugation and the square roots (`conjugation_of_entries`, the replica of degree one), and with finite
raw type when the datum has it. The statements hold at that presentation.

* `conjugation_of_entries`: the presentation of the same weighted matrix with a conjugation;
* `corollary_13_8_everyField`, `labelWire_labelsEntries_everyField`, `lemma_14_27_everyField`,
  `lemma_14_30_everyField`, `lemma_14_31_everyField`: the statements at that presentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Paper.Section15

/-- **Every cyclic datum has a presentation of the same weighted matrix over a field closed under conjugation**: the
replica of degree one, over a field with a conjugation compatible with the complex embedding and the square roots of
the copy scales; its entries are roots of unity of the entry period, and it has finite raw type when the datum has
it. -/
theorem conjugation_of_entries {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period),
      RootsPresentationOf D C D' C' ∧ D'.ConjugationRoots ∧
      (∃ conj : P'.field.K →+* P'.field.K,
        ∀ z, P'.field.complexEmbedding (conj z) = star (P'.field.complexEmbedding z)) ∧
      (∀ x y, D'.presentation.block x y ^ period = 1) ∧
      (C.HasFiniteRawType → C'.HasFiniteRawType) := by
  obtain ⟨P', R', D', C', roots, block, source, left₁, left₂, right₁, right₂, tag, lo, ro, -, finite, -, -⟩ :=
    C.exists_replica 1 one_pos
  exact ⟨P', R', D', C', ⟨block, source, left₁, left₂, right₁, right₂, tag, lo, ro⟩, roots, roots.1,
    C'.entryPeriodic, finite⟩

/-- **Corollary 13.8(a)** with no condition on the field: every cyclic datum is presented, with the same weighted
matrix, over a field closed under conjugation (`conjugation_of_entries`), and there, for every label wire `V` (chart
`J`) closed under conjugation with finitely many lines at four legs that passes a packet `X` by a realisable passage,
the conclusions of `corollary_13_8_printed` hold. -/
theorem corollary_13_8_everyField_core {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period)
      (conjugation : ∃ conj : P'.field.K →+* P'.field.K,
        ∀ z, P'.field.complexEmbedding (conj z) = star (P'.field.complexEmbedding z)),
      RootsPresentationOf D C D' C' ∧ (C.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] {side : Bool} (J : Matrix (Fin 1 → Fin (q ^ 1) ⊕ Fin (q ^ 1)) I ℂ)
        {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
        {p' : Fin b' → D'.residuePalette.PortCurrent}
        (A₀ : NativePacketCut D'.residuePalette P'.field.complexEmbedding u' p' X),
        type_of% (corollary_13_8_printed (side := side) (A₀ := A₀) J D' period C'.entryPositive C'.entryPeriodic
          conjugation) := by
  obtain ⟨P', R', D', C', rep, -, conjugation, -, finite⟩ := conjugation_of_entries C
  refine ⟨P', R', D', C', conjugation, rep, finite, ?_⟩
  intro I _ _ side J X _ _ _ b' u' p' A₀
  exact corollary_13_8_printed (side := side) (A₀ := A₀) J D' period C'.entryPositive C'.entryPeriodic conjugation

/-- **Lemma 13.13 (the passage of the labels by its entries on the other wire)** with no condition on the field: every
cyclic datum is presented, with the same weighted matrix, over a field closed under conjugation
(`conjugation_of_entries`), and there the conclusions of `FramedProductData.labelWire_labelsEntries` hold for every
label wire and every realisable passage between label wires. -/
theorem labelWire_labelsEntries_everyField_core {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation D period) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period)
      (conjugation : ∃ conj : P'.field.K →+* P'.field.K,
        ∀ z, P'.field.complexEmbedding (conj z) = star (P'.field.complexEmbedding z)),
      RootsPresentationOf D C D' C' ∧ (C.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] {side : Bool} (J : Matrix (Fin 1 → Fin (q ^ 1) ⊕ Fin (q ^ 1)) I ℂ)
        {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
        {p' : Fin b' → D'.residuePalette.PortCurrent}
        (A₀ : NativePacketCut D'.residuePalette P'.field.complexEmbedding u' p' X),
        type_of% (D'.labelWire_labelsEntries (side := side) (A₀ := A₀) J period C'.entryPositive C'.entryPeriodic
          conjugation) := by
  obtain ⟨P', R', D', C', rep, -, conjugation, -, finite⟩ := conjugation_of_entries C
  refine ⟨P', R', D', C', conjugation, rep, finite, ?_⟩
  intro I _ _ side J X _ _ _ b' u' p' A₀
  exact D'.labelWire_labelsEntries (side := side) (A₀ := A₀) J period C'.entryPositive C'.entryPeriodic conjugation

end SymPlGH.TwoSorted

namespace SymPlGH.Paper.StepsBothLegsPrinted

open SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.Section15

/-- **Lemma 14.27 (both legs)** with no condition on the field: every cyclic datum is presented, with the same
weighted matrix, over a field closed under conjugation (`conjugation_of_entries`), and there, for every encoder control
of a side with finite type at the two neutral terminals, the conclusions of `lemma_14_27_printed` hold. -/
theorem lemma_14_27_everyField {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period)
      (conjugation : ∃ conj : P'.field.K →+* P'.field.K,
        ∀ z, P'.field.complexEmbedding (conj z) = star (P'.field.complexEmbedding z)),
      RootsPresentationOf D C D' C' ∧ (C.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∀ {side : Bool} {colour : Fin (q ^ 1) ↪ Fin (q ^ 1) ⊕ Fin (q ^ 1)}
        (c : CheckerboardEncoderControl D'.residuePalette side colour D'.presentation.field.complexEmbedding)
        [Nonempty (Fin (q ^ 1))],
        type_of% (lemma_14_27_printed D' c period C'.entryPositive C'.entryPeriodic conjugation) := by
  obtain ⟨P', R', D', C', rep, -, conjugation, -, finite⟩ := conjugation_of_entries C
  refine ⟨P', R', D', C', conjugation, rep, finite, ?_⟩
  intro side colour c _
  exact lemma_14_27_printed D' c period C'.entryPositive C'.entryPeriodic conjugation

end SymPlGH.Paper.StepsBothLegsPrinted

namespace SymPlGH.Paper.StepsSidePrinted

open SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.Section15 SymPlGH.Paper.StepsDisplacement

/-- **Lemma 14.30 (numbers)** with no condition on the field: every cyclic datum is presented, with the same weighted
matrix, over a field closed under conjugation (`conjugation_of_entries`), and there, at the algebra `𝒜` of every side
with finite type at the two neutral terminals, the conclusions of `lemma_14_30_printed` hold. -/
theorem lemma_14_30_everyField {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period)
      (conjugation : ∃ conj : P'.field.K →+* P'.field.K,
        ∀ z, P'.field.complexEmbedding (conj z) = star (P'.field.complexEmbedding z)),
      RootsPresentationOf D C D' C' ∧ (C.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∀ {side : Bool} {colour : Fin (q ^ 1) ↪ Fin (q ^ 1) ⊕ Fin (q ^ 1)}
        (c : CheckerboardEncoderControl D'.residuePalette side colour D'.presentation.field.complexEmbedding)
        {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin (q ^ 1)) r d},
        type_of% (lemma_14_30_printed D' c (A := A) period C'.entryPositive C'.entryPeriodic conjugation) := by
  obtain ⟨P', R', D', C', rep, -, conjugation, -, finite⟩ := conjugation_of_entries C
  refine ⟨P', R', D', C', conjugation, rep, finite, ?_⟩
  intro side colour c r d _ A
  exact lemma_14_30_printed D' c (A := A) period C'.entryPositive C'.entryPeriodic conjugation

/-- **Lemma 14.31 (seen from the right)** with no condition on the field: every cyclic datum is presented, with the
same weighted matrix, over a field closed under conjugation (`conjugation_of_entries`), and there, at the algebra `𝒜`
of every side with finite type at the two neutral terminals, the conclusions of `lemma_14_31_printed` hold. -/
theorem lemma_14_31_everyField {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period)
      (conjugation : ∃ conj : P'.field.K →+* P'.field.K,
        ∀ z, P'.field.complexEmbedding (conj z) = star (P'.field.complexEmbedding z)),
      RootsPresentationOf D C D' C' ∧ (C.HasFiniteRawType → C'.HasFiniteRawType) ∧
      ∀ {side : Bool} {colour : Fin (q ^ 1) ↪ Fin (q ^ 1) ⊕ Fin (q ^ 1)}
        (c : CheckerboardEncoderControl D'.residuePalette side colour D'.presentation.field.complexEmbedding)
        {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin (q ^ 1)) r d},
        type_of% (lemma_14_31_printed D' c (A := A) period C'.entryPositive C'.entryPeriodic conjugation) := by
  obtain ⟨P', R', D', C', rep, -, conjugation, -, finite⟩ := conjugation_of_entries C
  refine ⟨P', R', D', C', conjugation, rep, finite, ?_⟩
  intro side colour c r d _ A
  exact lemma_14_31_printed D' c (A := A) period C'.entryPositive C'.entryPeriodic conjugation

end SymPlGH.Paper.StepsSidePrinted
