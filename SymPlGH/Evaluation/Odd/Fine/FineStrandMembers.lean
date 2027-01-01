module

public import SymPlGH.Evaluation.Odd.Fine.FineBankMembers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit and product of the opened fine strand in the point class of the opened bank (Section 15)

Lemma 15.17 (the opened strand is a special Frobenius algebra), Lemma 15.16.

The unit and the product of the opened fine strand are the openings of the column of ones and of the COPY
adjoint of the strand, after the unit and tensor comparisons (`codeUnit_eq`, `codeMul_eq`). Both are
members of the palette at the strand charts: the uniform state of the pair after the COPY adjoint
(`onesCol_port_mem`), and the COPY adjoint itself (`copyAdj_word_mem`). On words in the strands the
transporting unitaries are identities. So the unit and the product are in the point class of the opened
bank of the fine strand (`FineCodeData.unit_act`, `FineCodeData.mul_act`).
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

variable {d : FineCodeData X CR CL} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} {R : d.codeFamily.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ)}

variable (d) in
/-- **The column of ones of a strand is a member**: the uniform state of the pair after the COPY
adjoint. -/
theorem onesCol_port_mem (b : Bool) :
    onesCol (FineProbeLabel S T b) ∈ X.palette.currentCodeMapBank Fin.elim0 (fun _ : Fin 1 => d.F.shore b)
      0 0 emptyPacketChart (d.F.chart b) := by
  have cap := X.adjoint_closed (d.F.copy b)
  rw [zeroAppend_currents 1 1] at cap
  have h := X.palette.currentCodeMapBank_series (by convert d.pairChart_iso b) (d.uniformState b) cap
  have e : (coordinateCopy (C := FineProbeLabel S T b))ᴴ *
      (Matrix.of fun _ _ => (1 : ℂ) : Matrix (FineProbeLabel S T b × FineProbeLabel S T b) Unit ℂ) =
      onesCol (FineProbeLabel S T b) := by
    ext i ⟨⟩
    simp [coordinateCopy, Matrix.mul_apply, Fintype.sum_prod_type, onesCol, Matrix.conjTranspose_apply]
  rw [e] at h
  exact h

variable (d) in
/-- The column of ones of a strand at its word chart. -/
theorem onesCol_word_mem (b : Bool) :
    onesCol (FineProbeLabel S T b) ∈ X.palette.ScaledMem (shores (.empty : Word (Letter X.palette)))
      (shores (d.strandPl b).word) (currents (.empty : Word (Letter X.palette))) (currents (d.strandPl b).word)
      (emptyChart q) (d.strandPl b).wordChart := by
  have h := ResiduePalette.scaledMem_recastCuts (ResiduePalette.scaledMem_of_mem (d.onesCol_port_mem b)) rfl
    (d.strandPl b).len_word
    (u' := shores (.empty : Word (Letter X.palette))) (v' := shores (d.strandPl b).word)
    (p' := currents (.empty : Word (Letter X.palette))) (q' := currents (d.strandPl b).word)
    (A' := emptyChart q) (B' := (d.strandPl b).wordChart)
    (funext fun i => i.elim0) (d.strandPl b).shores_word.symm (funext fun i => i.elim0)
    (d.strandPl b).currents_word.symm (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact h

variable (d R hV hp pass) in
/-- **The unit of a strand opened is a member of the opened bank of the fine strand.** -/
theorem unitMat_mem (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ onesCol (FineProbeLabel S T p) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.letter (.inl p))) (Fin k × wordTy (d.codeTy sort) .empty) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem .empty (.letter (.inl p)) := by
  have hb : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) .empty)
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inl p)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ onesCol (FineProbeLabel S T p)) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp (d.strand_hom_unit p) _ _)
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.onesCol_word_mem p)
  have key : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ onesCol (FineProbeLabel S T p)) =
      (1 : Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ)ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ onesCol (FineProbeLabel S T p)) *
          (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ) := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ onesCol (FineProbeLabel S T p),
    ⟨hb, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ onesCol (FineProbeLabel S T p), hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, key⟩

variable (d R hV hp pass) in
/-- **The unit of the opened fine strand is in the point class of the opened bank of the fine strand.** -/
theorem unit_act (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (d.codeAlgebra R hV hp pass p).unit := by
  refine mem_bankPointClass_of_cmp _ p _ (d.unitMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.letter (.inl p)) = Iso.refl _ := rfl
  have i2 : d.codeWordIso R hV hp pass .empty = Iso.refl _ := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))).hom = 𝟙 _ := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv]
  erw [i3, Category.id_comp, Category.comp_id, Category.comp_id]
  change (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) .empty).inv ≫
    (d.codeAlgebra R hV hp pass p).unit = _
  rw [codeUnit_eq]
  erw [Iso.inv_hom_id_assoc]
  exact (OpenedCarrierData.cmpHom_opening _).symm

variable (d) in
/-- The COPY adjoint of a strand at its word chart. -/
theorem copyAdj_word_mem (b : Bool) :
    (coordinateCopy (C := FineProbeLabel S T b))ᴴ ∈ X.palette.ScaledMem
      (Fin.append (shores (d.strandPl b).word) (shores (d.strandPl b).word)) (shores (d.strandPl b).word)
      (Fin.append (currents (d.strandPl b).word) (currents (d.strandPl b).word)) (currents (d.strandPl b).word)
      (orderedProductChart (d.strandPl b).wordChart (d.strandPl b).wordChart) (d.strandPl b).wordChart := by
  set L := d.strandPl b
  have cap : (coordinateCopy (C := FineProbeLabel S T b))ᴴ ∈ X.palette.currentCodeMapBank
      (Fin.append L.shore L.shore) L.shore (Fin.append L.current L.current) L.current
      (orderedProductChart L.chart L.chart) L.chart := X.adjoint_closed (d.F.copy b)
  have hLL : len L.word + len L.word = L.n + L.n := by rw [L.len_word]
  have k := X.palette.currentCodeMapBank_recastCuts (u' := Fin.append (shores L.word) (shores L.word))
    (v' := shores L.word) (p' := Fin.append (currents L.word) (currents L.word)) (q' := currents L.word)
    cap hLL L.len_word
    (by rw [L.shores_word, PortPlacement.append_comp_cast₂ L.len_word L.len_word _ _ hLL])
    L.shores_word.symm
    (by rw [L.currents_word, PortPlacement.append_comp_cast₂ L.len_word L.len_word _ _ hLL])
    L.currents_word.symm (Equiv.refl _) (Equiv.refl _)
    (A' := orderedProductChart L.wordChart L.wordChart) (B' := L.wordChart)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len L.word)).surjective z
      change orderedProductChart L.chart L.chart (Fin.append u v ∘ Fin.cast hLL.symm) (x, y) =
        orderedProductChart L.wordChart L.wordChart (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ L.len_word.symm L.len_word.symm u v hLL.symm,
        PortPlacement.orderedProductChart_apply_append, PortPlacement.orderedProductChart_apply_append]
      rfl)
    rfl
  exact ResiduePalette.scaledMem_of_mem (by simpa using k)

variable (d R hV hp pass) in
/-- **The product of a strand opened is a member of the opened bank of the fine strand.** -/
theorem mulMat_mem (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (coordinateCopy (C := FineProbeLabel S T p))ᴴ :
      Matrix (Fin k × wordTy (d.codeTy sort) (.letter (.inl p)))
        (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inl p)))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inl p)) (.letter (.inl p))) (.letter (.inl p)) := by
  have hb : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.tensor (.letter (.inl p)) (.letter (.inl p))))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inl p)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (coordinateCopy (C := FineProbeLabel S T p))ᴴ) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp (d.strand_hom_copy p) _ _)
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.copyAdj_word_mem p)
  have key : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (coordinateCopy (C := FineProbeLabel S T p))ᴴ) =
      (1 : Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ)ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (coordinateCopy (C := FineProbeLabel S T p))ᴴ) *
          (rtensorMat (1 : Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ)
              (FineProbeLabel S T p) *
            ltensorMat (d.codeFamily.compPass (d.strandCarrier p) sort R.ι)
              (1 : Matrix (Fin k × FineProbeLabel S T p) (Fin k × FineProbeLabel S T p) ℂ)) := by
    rw [rtensorMat_one, ltensorMat_one _ (R.compPass_unitary' _).1, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  exact ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (coordinateCopy (C := FineProbeLabel S T p))ᴴ,
    ⟨hb, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ
      (coordinateCopy (C := FineProbeLabel S T p))ᴴ, hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, key⟩

variable (d R hV hp pass) in
/-- **The product of the opened fine strand is in the point class of the opened bank of the fine
strand.** -/
theorem mul_act (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (d.codeAlgebra R hV hp pass p).mul := by
  refine mem_bankPointClass_of_cmp _ p _ (d.mulMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inl p)) (.letter (.inl p))) =
      MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.letter (.inl p)) = Iso.refl _ := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))).hom = 𝟙 _ := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inl p)) (.letter (.inl p)))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p)) (.letter (.inl p))).inv ≫
        (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv,
    MonoidalCategory.tensorIso_hom]
  erw [i3, i4, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp, Category.comp_id, Category.comp_id]
  change (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
    (.letter (.inl p))).inv ≫ (d.codeAlgebra R hV hp pass p).mul = _
  rw [codeMul_eq]
  erw [Iso.inv_hom_id_assoc]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
