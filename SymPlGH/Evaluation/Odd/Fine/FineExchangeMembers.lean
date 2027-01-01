module

public import SymPlGH.Evaluation.Odd.Fine.FineStrandMembers
public import SymPlGH.Evaluation.Odd.Fine.FineExchange
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened exchange of two fine strands in the point class of the opened bank (Lemma 15.16)

Lemma 15.16 (the passages of a strand through a strand), Lemma 15.16
(the passages `τ`, `R_0` and the self-passages of the fine family are actual).

The exchange of two fine strands is a member of the palette at the strand charts (`exch_actual`), so at their word
charts (`exch_word_mem`). On words in the strands the transporting unitaries are identities, so the exchange is a
member of the opened bank of the fine strands (`exchMat_mem`), and its opening `openedExch` is in the point class
of the opened bank (`exch_act`), for every two strands, equal or not.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Even.Record
open scoped Kronecker
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The exchange of two strands at their word charts.** -/
theorem exch_word_mem (p' p : Bool) :
    d.exch p' p ∈ X.palette.ScaledMem
      (Fin.append (shores (d.strandPl p').word) (shores (d.strandPl p).word))
      (Fin.append (shores (d.strandPl p).word) (shores (d.strandPl p').word))
      (Fin.append (currents (d.strandPl p').word) (currents (d.strandPl p).word))
      (Fin.append (currents (d.strandPl p).word) (currents (d.strandPl p').word))
      (orderedProductChart (d.strandPl p').wordChart (d.strandPl p).wordChart)
      (orderedProductChart (d.strandPl p).wordChart (d.strandPl p').wordChart) := by
  set L' := d.strandPl p'
  set L := d.strandPl p
  have cap : d.exch p' p ∈ X.palette.currentCodeMapBank (Fin.append L'.shore L.shore) (Fin.append L.shore L'.shore)
      (Fin.append L'.current L.current) (Fin.append L.current L'.current)
      (orderedProductChart L'.chart L.chart) (orderedProductChart L.chart L'.chart) := by
    have h := d.exch_actual p' p
    rw [← zeroAppend_currents 1 1] at h
    exact h
  have hLL : len L'.word + len L.word = L'.n + L.n := by rw [L'.len_word, L.len_word]
  have hLL' : len L.word + len L'.word = L.n + L'.n := by rw [L.len_word, L'.len_word]
  have k := X.palette.currentCodeMapBank_recastCuts (u' := Fin.append (shores L'.word) (shores L.word))
    (v' := Fin.append (shores L.word) (shores L'.word)) (p' := Fin.append (currents L'.word) (currents L.word))
    (q' := Fin.append (currents L.word) (currents L'.word))
    cap hLL hLL'
    (by rw [L'.shores_word, L.shores_word, PortPlacement.append_comp_cast₂ L'.len_word L.len_word _ _ hLL])
    (by rw [L.shores_word, L'.shores_word, PortPlacement.append_comp_cast₂ L.len_word L'.len_word _ _ hLL'])
    (by rw [L'.currents_word, L.currents_word, PortPlacement.append_comp_cast₂ L'.len_word L.len_word _ _ hLL])
    (by rw [L.currents_word, L'.currents_word, PortPlacement.append_comp_cast₂ L.len_word L'.len_word _ _ hLL'])
    (Equiv.refl _) (Equiv.refl _)
    (A' := orderedProductChart L'.wordChart L.wordChart) (B' := orderedProductChart L.wordChart L'.wordChart)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len L'.word) (len L.word)).surjective z
      change orderedProductChart L'.chart L.chart (Fin.append u v ∘ Fin.cast hLL.symm) (x, y) =
        orderedProductChart L'.wordChart L.wordChart (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ L'.len_word.symm L.len_word.symm u v hLL.symm,
        PortPlacement.orderedProductChart_apply_append, PortPlacement.orderedProductChart_apply_append]
      rfl)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len L'.word)).surjective z
      change orderedProductChart L.chart L'.chart (Fin.append u v ∘ Fin.cast hLL'.symm) (x, y) =
        orderedProductChart L.wordChart L'.wordChart (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ L.len_word.symm L'.len_word.symm u v hLL'.symm,
        PortPlacement.orderedProductChart_apply_append, PortPlacement.orderedProductChart_apply_append]
      rfl)
  exact ResiduePalette.scaledMem_of_mem (by simpa using k)

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The exchange of two strands is a member of the opened bank of the fine strands.** -/
theorem exchMat_mem (p' p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.exch p' p :
      Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inl p'))))
        (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p')) (.letter (.inl p)))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inl p')) (.letter (.inl p)))
        (.tensor (.letter (.inl p)) (.letter (.inl p'))) := by
  have hb : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.tensor (.letter (.inl p')) (.letter (.inl p))))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.tensor (.letter (.inl p)) (.letter (.inl p'))))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.exch p' p) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp (d.exch_hom p' p) _ _)
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.exch_word_mem p' p)
  have key : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.exch p' p) =
      (rtensorMat (1 : Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ) (FineProbeLabel S T p') *
          ltensorMat (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)
            (1 : Matrix (Fin k × FineProbeLabel S T p') (Fin k × FineProbeLabel S T p') ℂ))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.exch p' p) *
          (rtensorMat (1 : Matrix (Fin k × FineProbeLabel S T p') (Fin k × FineProbeLabel S T p') ℂ)
              (FineProbeLabel S T p) *
            ltensorMat (d.codeFamily.compPass (d.strandCarrier p') sort R.ι)
              (1 : Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ)) := by
    rw [rtensorMat_one, rtensorMat_one, ltensorMat_one _ (R.compPass_unitary' (d.strandCarrier p)).1,
      ltensorMat_one _ (R.compPass_unitary' (d.strandCarrier p')).1]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]
  exact ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.exch p' p,
    ⟨hb, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ d.exch p' p, hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, key⟩

/-- **The opened exchange of two fine strands is in the point class of the opened bank of the fine strands.** -/
theorem exch_act (c p' p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) c).mem (d.openedExch R hV hp pass p' p) := by
  refine mem_bankPointClass_of_cmp _ c _ (d.exchMat_mem R hV hp pass full p' p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inl p')) (.letter (.inl p)) : Word (Bool ⊕ Bool)) =
      MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.tensor (.letter (.inl p)) (.letter (.inl p')) : Word (Bool ⊕ Bool)) =
      MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inl p')) (.letter (.inl p)) : Word (Bool ⊕ Bool))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p'))
        (.letter (.inl p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inl p)) (.letter (.inl p')) : Word (Bool ⊕ Bool))).hom =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
        (.letter (.inl p'))).hom := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv,
    MonoidalCategory.tensorIso_hom]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  change (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p'))
      (.letter (.inl p))).inv ≫ d.openedExch R hV hp pass p' p ≫
    (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
      (.letter (.inl p'))).hom = _
  unfold openedExch
  change (carrierTensorIso R (d.strandCarrier p') (d.strandCarrier p) hV hp (pass p') (pass p)
      (d.pass_strands R hV hp pass p' p)).inv ≫
    ((carrierTensorIso R (d.strandCarrier p') (d.strandCarrier p) hV hp (pass p') (pass p)
      (d.pass_strands R hV hp pass p' p)).hom ≫
    carrierHom R hV hp (d.exch_hom p' p) (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p p') ≫
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p') hV hp (pass p) (pass p')
      (d.pass_strands R hV hp pass p p')).inv) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p') hV hp (pass p) (pass p')
      (d.pass_strands R hV hp pass p p')).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
