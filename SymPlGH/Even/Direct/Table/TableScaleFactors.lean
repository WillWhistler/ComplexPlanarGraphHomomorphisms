module

public import SymPlGH.Even.Direct.FuseScale
public import SymPlGH.Even.Direct.Table.TableScaleField
public import SymPlGH.Even.Direct.Table.TableFoldedExtraction

/-!
# The scale factors of the folded extraction of the replay table of even inputs

Lemma 14.37 (the group `S_D ⊂ 𝔽^×`), Lemma 14.13,
Lemma 14.13. The scale factors of the folded extraction of the replay table of even inputs, its
transport scales and its adjoint product scales (`FoldedExtraction.scaleFactors`), are finitely many
(`EvenTableInputs.tableScaleFactors_finite`), and each of them is the image of a nonzero element of the datum field
(`EvenTableInputs.tableScaleFactors_field`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)
  {fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
    balancedCopyScale n}
  {finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite}
  (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- **The scale factors of the folded extraction of the table are finitely many** (Section 14). -/
theorem tableScaleFactors_finite (hI : I.transportEntry = E.tableTransport) :
    (I.tableFoldedExtraction fixed finite FD typing hI).scaleFactors.Finite :=
  E.transportScaleOf_finite.union I.foldProductAdjointScale_finite

/-- **Every scale factor of the folded extraction of the table is a value of the datum field** (Lemma 14.37): the
image of a nonzero element of the field of the datum. -/
theorem tableScaleFactors_field (hI : I.transportEntry = E.tableTransport) :
    ∀ φ ∈ (I.tableFoldedExtraction fixed finite FD typing hI).scaleFactors,
      ∃ z : D.presentation.field.K, z ≠ 0 ∧ E.ι z = φ := by
  rintro _ (⟨⟨X, M⟩, rfl⟩ | ⟨⟨M₁, M₂⟩, rfl⟩)
  · obtain ⟨z, hz, e⟩ := E.transportScaleOf_field X M
    exact ⟨z, hz, e.symm⟩
  · obtain ⟨z, hz, e⟩ := I.foldProductAdjointScale_field M₁ M₂
    exact ⟨z, hz, e.symm⟩

end EvenTableInputs

end SymPlGH.Record.Direct
