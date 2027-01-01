module

public import SymPlGH.Evaluation.Odd.Fine.FineReaderMember

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole reader of the opened fine strand in the point class of the opened bank (Lemma 15.16)

See Section 15.

The opened readers at the slots of the code, stacked over the copies, are a member of the opened bank of
the fine strand (`readerStackMat_mem`): read through the merges they are the opening of the reader of the
atoms on the strand (`merge_reader_eq`), a palette member (`readerMat_port_mem`).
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

/-- The reader of the atoms on the strand at the word charts. -/
theorem readerMat_word_mem (b : Bool) :
    codeReaderMat (d.strandReader b) ∈ X.palette.ScaledMem
      (Fin.append (shores (d.codePl b).word) (shores (d.strandPl b).word)) (shores (d.strandPl b).word)
      (Fin.append (currents (d.codePl b).word) (currents (d.strandPl b).word)) (currents (d.strandPl b).word)
      (orderedProductChart (d.codePl b).wordChart (d.strandPl b).wordChart) (d.strandPl b).wordChart := by
  set L := d.codePl b
  set M := d.strandPl b
  have h1 : codeReaderMat (d.strandReader b) ∈ X.palette.ScaledMem (Fin.append L.shore M.shore) M.shore
      (Fin.append L.current M.current) M.current (orderedProductChart L.chart M.chart) M.chart :=
    d.readerMat_port_mem b
  have hLM : len L.word + len M.word = L.n + M.n := by rw [L.len_word, M.len_word]
  have k := ResiduePalette.scaledMem_recastCuts (u' := Fin.append (shores L.word) (shores M.word))
    (v' := shores M.word) (p' := Fin.append (currents L.word) (currents M.word)) (q' := currents M.word)
    h1 hLM M.len_word
    (by rw [L.shores_word, M.shores_word, PortPlacement.append_comp_cast₂ L.len_word M.len_word _ _ hLM])
    M.shores_word.symm
    (by rw [L.currents_word, M.currents_word, PortPlacement.append_comp_cast₂ L.len_word M.len_word _ _ hLM])
    M.currents_word.symm (Equiv.refl _) (Equiv.refl _)
    (A' := orderedProductChart L.wordChart M.wordChart) (B' := M.wordChart)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len M.word)).surjective z
      change orderedProductChart L.chart M.chart (Fin.append u v ∘ Fin.cast hLM.symm) (x, y) =
        orderedProductChart L.wordChart M.wordChart (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ L.len_word.symm M.len_word.symm u v hLM.symm,
        PortPlacement.orderedProductChart_apply_append, PortPlacement.orderedProductChart_apply_append]
      rfl)
    rfl
  rwa [Equiv.coe_refl, Equiv.coe_refl, Matrix.submatrix_id_id] at k

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The opened readers at the slots, stacked over the copies, are a member of the opened bank of the fine
strand** (Lemma 15.16). -/
theorem readerStackMat_mem (p : Bool) :
    (stackedReader R (d.strandReader p) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.letter (.inl p) : Word (Bool ⊕ Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool)) (.letter (.inl p) : Word (Bool ⊕ Bool)) := by
  obtain ⟨u₁, u₂⟩ := codeMergeMat_unitary R full p
  have key := merge_reader_eq R full (d.strandReader p)
  have k2 : stackedReader R (d.strandReader p) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat (d.strandReader p)) * rtensorMat (codeMergeMat R p)ᴴ (FineProbeLabel S T p) := by
    rw [← key, Matrix.mul_assoc, ← rtensorMat_mul, u₂, rtensorMat_one, Matrix.mul_one]
  have k3 : stackedReader R (d.strandReader p) =
      (1 : Matrix (Fin k × (FineProbeLabel S T p)) (Fin k × (FineProbeLabel S T p)) ℂ)ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat (d.strandReader p)) *
        (rtensorMat (codeMergeMat R p)ᴴ (FineProbeLabel S T p) *
          ltensorMat (d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι)
            (1 : Matrix (Fin k × (FineProbeLabel S T p)) (Fin k × (FineProbeLabel S T p)) ℂ)) := by
    rw [ltensorMat_one _ (R.compPass_unitary' _).1, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mul]
    exact k2
  have key' : (stackedReader R (d.strandReader p) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.letter (.inl p) : Word (Bool ⊕ Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) =
      (wordU R (d.codeCar sort) (d.letterU R) (.letter (.inl p) : Word (Bool ⊕ Bool)))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat (d.strandReader p) :
          Matrix (Fin k × wordTy d.lineTy (.letter (.inl p) : Word (Bool ⊕ Bool))) (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) *
        wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool)) := k3
  have hb : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inl p) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat (d.strandReader p)) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp (hom_codeReaderMat (d.strandReader p)) _ _)
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.readerMat_word_mem p)
  exact ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ codeReaderMat (d.strandReader p),
    ⟨hb, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ codeReaderMat (d.strandReader p), hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, key'⟩

include full in
/-- The bimodule property of the stacked readers, from the bank. -/
theorem readerStack_bim (p : Bool) : OpenedCarrierData.IsBimMat
    (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))).tensor (d.strandCarrier p)) hV hp (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)))
    (carrierData R (d.strandCarrier p) hV hp (pass p)) (stackedReader R (d.strandReader p)) :=
  (d.fineOpenedBank R hV hp pass full).bim (d.readerStackMat_mem R hV hp pass full p)

include full in
/-- The opened whole reader: the tensor comparison followed by the compression of the stacked readers. -/
def codeReaderArrow (p : Bool) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⊗ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter ⟶
      (carrierData R (d.strandCarrier p) hV hp (pass p)).letter :=
  (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) (d.strandCarrier p) hV hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))).hom ≫
    OpenedCarrierData.cmpHom _ (d.readerStack_bim R hV hp pass full p)

/-- The stacked reader at a position vector. -/
theorem stackedReader_posVec (p : Bool) (a : (Fin (d.codeFamily.slotCount sort p))) :
    stackedReader R (d.strandReader p) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      ((posVec (Fin (d.codeFamily.slotCount sort p)) a ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T p))ᴴ)) =
      d.openedReader R p a := by
  ext ⟨k', y'⟩ ⟨k₀, y⟩
  simp only [stackedReader, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, posVec, CodeFamily.Carrier.leftUnitorMat, Matrix.conjTranspose_apply, Fintype.univ_punit,
    Finset.sum_singleton, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem bQ_letter_conj {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {F' : RefFrobenius K'} {L' : Type}
    {A : L' → BimCat F'} (a : L') (M : Matrix (A a).bim.ι (A a).bim.ι ℂ) :
    (BalObj.bQ (⟨.letter a⟩ : BalObj A))ᴴ * M * BalObj.bQ (⟨.letter a⟩ : BalObj A) = M := by
  show (1 : Matrix (A a).bim.ι (A a).bim.ι ℂ)ᴴ * M * 1 = M
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

set_option maxHeartbeats 1000000 in
/-- **The opened whole reader at a position is the opened reader at that slot.** -/
theorem codeReaderArrow_point (p : Bool) (a : (Fin (d.codeFamily.slotCount sort p))) :
    (λ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed (copies_passesLiterally R hV hp _ (posVec _ a)) ▷
          (carrierData R (d.strandCarrier p) hV hp (pass p)).letter) ≫
        d.codeReaderArrow R hV hp pass full p =
      (show _ ⟶ _ from d.codeProj R hV hp pass p a) := by
  have pU := d.passes_unitC R hV
  have hL := seed_whiskerRight_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)
    (passesCarrier_tensor R hV hp _ _ pU (pass p)) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)) (copies_passesLiterally R hV hp _ (posVec _ a))
  unfold codeReaderArrow
  simp only [← Category.assoc]
  rw [Category.assoc (λ_ _).inv, hL]
  apply BimCat.mat_injective
  rw [BimCat.mat_comp]
  show (V ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ))ᴴ * stackedReader R (d.strandReader p) *
      (V ⊗ₖ (1 : Matrix ((Fin (d.codeFamily.slotCount sort p)) × (FineProbeLabel S T p)) ((Fin (d.codeFamily.slotCount sort p)) × (FineProbeLabel S T p)) ℂ)) *
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ((posVec (Fin (d.codeFamily.slotCount sort p)) a ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T p))ᴴ)) = _
  have hW : (V ⊗ₖ (1 : Matrix ((Fin (d.codeFamily.slotCount sort p)) × (FineProbeLabel S T p)) ((Fin (d.codeFamily.slotCount sort p)) × (FineProbeLabel S T p)) ℂ)) *
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ((posVec (Fin (d.codeFamily.slotCount sort p)) a ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T p))ᴴ)) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((posVec (Fin (d.codeFamily.slotCount sort p)) a ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T p))ᴴ)) * (V ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc _ (V ⊗ₖ _), hW, ← Matrix.mul_assoc, Matrix.mul_assoc _ (stackedReader _ _),
    d.stackedReader_posVec R p a]
  change _ = BimCat.mat (BalObj.hom (d.codeProj R hV hp pass p a))
  rw [BalObj.mat_eq_bflat]
  unfold codeProj
  erw [OpenedLetterData.bflat_compressEnd]
  refine Eq.trans ?_ (bQ_letter_conj (A := openedLetters (d.codeLetters R hV hp pass)) (Sum.inl p) _).symm
  rfl

set_option maxHeartbeats 1000000 in
/-- **The whole reader of the opened code is the opened whole reader.** -/
theorem copiesReader_eq (p : Bool) :
    copiesReader (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj
        (d.codeProj R hV hp pass p) =
      (show d.codeLine R hV hp pass p ⊗ d.strandLine R hV hp pass p ⟶ d.strandLine R hV hp pass p from
        d.codeReaderArrow R hV hp pass full p) :=
  (eq_copiesReader (d.codePos_complete R hV hp pass p) _ fun a => d.codeReaderArrow_point R hV hp pass full p a).symm

/-- **The whole reader of the opened code is in the point class of the opened bank of the fine strand.** -/
theorem reader_act (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (copiesReader (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj
        (d.codeProj R hV hp pass p)) := by
  rw [d.copiesReader_eq R hV hp pass full p]
  refine mem_bankPointClass_of_cmp _ p _ (d.readerStackMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.letter (.inl p) : Word (Bool ⊕ Bool)) = Iso.refl _ := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
        (.letter (.inl p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p) : Word (Bool ⊕ Bool))).hom = 𝟙 _ := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  unfold codeReaderArrow
  erw [Category.comp_id]
  change (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) (d.strandCarrier p) hV hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))).inv ≫
    ((carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) (d.strandCarrier p) hV hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))).hom ≫
      OpenedCarrierData.cmpHom _ (d.readerStack_bim R hV hp pass full p)) = _
  rw [Iso.inv_hom_id_assoc]
  rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
