module

public import SymPlGH.Even.Direct.KeyCodeReads
public import SymPlGH.Even.Direct.VariantCarriers

/-!
# The passages of the copies of the class code through the letters of the table

Lemma 14.24 (the passages of a code, `c_(v,A) = v` and `c_(v,B) = g⁻¹`; the matrix `τ^(a)` on the underlying carrier;
the code cable of a current is unmixed, `h_P^M = Cab(c_(P,S), c_(P,S))|_(PM)`); a bank is read by
`CodeLetterRead.ofRestricted` with one specified probe on the current shore, `g⁻¹` on the right and the actual variant
`v` on the left.

The copy `D_v` of the class code passes every letter of the table by an actual passage on the chart of its packet
(`KeyVariantRestricted`): a carrier by the class passage, the same for every copy; a current, a pad or a field
current of `Bank_L` by the restriction to its carried atom chart of the unmixed cable of `v`; one of `Bank_R` by the
restriction of the unmixed cable of `g⁻¹`, the passage of the class code through `A_R` at the source one. The keys
whose passage is the same for every copy are the carriers and the letters of `Bank_R` (`KeyVariantShared`).
`exists_keyVariantReads`: passages of every copy through every letter, with their restriction identities, equal for
all copies at the shared keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **The keys passed alike by every copy of the class code** (for Lemma 14.24): the carriers (the class passage)
and the letters of `Bank_R` (the unmixed cable of `g⁻¹`). -/
def KeyVariantShared : EntranceTableKey D period phasePeriod DL DR → Prop
  | .inl (.inl _) => True
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr _)) => True
  | .inr (.inl (false, _, _)) => False
  | .inr (.inl (true, _, _)) => True
  | .inr (.inr (.inl _)) => False
  | .inr (.inr (.inr _)) => True

/-- **The restriction identity of the passage of a copy of the class code** (Lemma 14.24): through a carrier
the class passage; through a current, a pad or a field current of `Bank_L` the restriction to its carried atom chart
of the unmixed cable of the variant; through one of `Bank_R` the restriction of the unmixed cable of `g⁻¹`. -/
def KeyVariantRestricted : (k : EntranceTableKey D period phasePeriod DL DR) → ClassVariant D DL DR C →
    KeyCodeRead D DL DR C k .classCode → Prop
  | .inl (.inl tag), _, Rd =>
    Rd.operator = rightCarryClassPassage (DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart)
      (C.packetAt DL.control tag).val.right.operator
  | .inl (.inr (.inl x)), v, Rd =>
    Rd.operator = restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
      (mixedProbePassage v.val v.val)
  | .inl (.inr (.inr y)), _, Rd =>
    Rd.operator = restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
      (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
        (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))
  | .inr (.inl (false, _, _)), v, Rd =>
    Rd.operator = restrictProbePassage (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root)
      (mixedProbePassage v.val v.val)
  | .inr (.inl (true, _, _)), _, Rd =>
    Rd.operator = restrictProbePassage (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
      (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
        (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))
  | .inr (.inr (.inl (x, _))), v, Rd =>
    Rd.operator = restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
      (mixedProbePassage v.val v.val)
  | .inr (.inr (.inr (y, _))), _, Rd =>
    Rd.operator = restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
      (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
        (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))

include fixed finite in
/-- **The passage of a copy through a key, for one copy** (Lemma 14.24): an actual passage with its
restriction identity. -/
theorem exists_keyVariantRead (k : EntranceTableKey D period phasePeriod DL DR) (v : ClassVariant D DL DR C) :
    ∃ Rd : KeyCodeRead D DL DR C k .classCode, KeyVariantRestricted D DL DR C k v Rd := by
  have : Finite (ClassVariant D DL DR C) := (classVariants_finite D DL DR C finite).to_subtype
  let : Fintype (ClassVariant D DL DR C) := Fintype.ofFinite _
  let : DecidableEq (ClassVariant D DL DR C) := Classical.decEq _
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :=
    ⟨fieldReaderClass _ ⟨0, C.positive⟩⟩
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := by
    unfold EntranceCodeType
    infer_instance
  have probeL : (variantProbe D DL DR C fixed v).passage = v.val := variantProbe_passage D DL DR C fixed v
  have probeR := tableProbeR_passage D DL DR C fixed (nativeSourceOne C.large) .classCode
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · obtain ⟨-, blocks, -, paid, -⟩ := C.exists_originalRightNeutralCarryPassage DL.control tag
    have code : (C.originalNeutralCarryReader DL.control tag).chart = D.classCodeChart DR C :=
      D.originalNeutralCarryReader_chart_classCode DR C DL.control tag
    exact ⟨(CodeLetterRead.ofPaid _ _ paid blocks).castCodeChart code, CodeLetterRead.castCodeChart_operator _ code⟩
  · have chart : (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root := DL.labelPacketCut_chart x
    refine ⟨(CodeLetterRead.ofRestricted (DL.exists_restrictedMixedCodeProbe x
      (variantProbe D DL DR C fixed v) (variantProbe D DL DR C fixed v)).choose_spec).castChart chart.symm, ?_⟩
    change _ = _
    exact (CodeLetterRead.castChart_operator _ _).trans (congrArg (fun p => restrictProbePassage
      (L.carriedAtomProbeChart x.selected.representative DL.root) (mixedProbePassage p p)) probeL)
  · have chart : (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root := DR.labelPacketCut_chart y
    refine ⟨(CodeLetterRead.ofRestricted (DR.exists_restrictedMixedCodeProbe y
      (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)
      (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)).choose_spec).castChart chart.symm, ?_⟩
    change _ = _
    exact (CodeLetterRead.castChart_operator _ _).trans (congrArg (fun p => restrictProbePassage
      (T.carriedAtomProbeChart y.selected.representative DR.root) (mixedProbePassage p p)) probeR)
  · cases side
    · have chart : (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet.cut.chart =
          L.physicalCarriedAtomChart DL.identityBankLabel.selected.representative DL.root :=
        DL.labelPacketCut_chart DL.identityBankLabel
      refine ⟨(CodeLetterRead.ofRestricted (DL.exists_restrictedMixedCodeProbe DL.identityBankLabel
        (variantProbe D DL DR C fixed v) (variantProbe D DL DR C fixed v)).choose_spec).castChart chart.symm, ?_⟩
      change _ = _
      exact (CodeLetterRead.castChart_operator _ _).trans (congrArg (fun p => restrictProbePassage
        (L.carriedAtomProbeChart DL.identityBankLabel.selected.representative DL.root) (mixedProbePassage p p)) probeL)
    · have chart : (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet.cut.chart =
          T.physicalCarriedAtomChart DR.identityBankLabel.selected.representative DR.root := by
        change (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.chart = _
        rw [DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a b, ← DR.labelPacketCut_identity]
        exact DR.labelPacketCut_chart DR.identityBankLabel
      refine ⟨(CodeLetterRead.ofRestricted (DR.exists_restrictedMixedCodeProbe DR.identityBankLabel
        (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)
        (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)).choose_spec).castChart chart.symm, ?_⟩
      change _ = _
      exact (CodeLetterRead.castChart_operator _ _).trans (congrArg (fun p => restrictProbePassage
        (T.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root) (mixedProbePassage p p)) probeR)
  · have chart : (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root := DL.labelPacketCut_chart x
    refine ⟨(CodeLetterRead.ofRestricted (DL.exists_restrictedMixedCodeProbe x
      (variantProbe D DL DR C fixed v) (variantProbe D DL DR C fixed v)).choose_spec).castChart chart.symm, ?_⟩
    change _ = _
    exact (CodeLetterRead.castChart_operator _ _).trans (congrArg (fun p => restrictProbePassage
      (L.carriedAtomProbeChart x.selected.representative DL.root) (mixedProbePassage p p)) probeL)
  · have chart : (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root := DR.labelPacketCut_chart y
    refine ⟨(CodeLetterRead.ofRestricted (DR.exists_restrictedMixedCodeProbe y
      (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)
      (tableProbeR D DL DR C fixed (nativeSourceOne C.large) .classCode)).choose_spec).castChart chart.symm, ?_⟩
    change _ = _
    exact (CodeLetterRead.castChart_operator _ _).trans (congrArg (fun p => restrictProbePassage
      (T.carriedAtomProbeChart y.selected.representative DR.root) (mixedProbePassage p p)) probeR)

/-- At a shared key the restriction identity does not depend on the copy. -/
theorem keyVariantRestricted_shared {k : EntranceTableKey D period phasePeriod DL DR} (hk : KeyVariantShared D DL DR k)
    (v w : ClassVariant D DL DR C) (Rd : KeyCodeRead D DL DR C k .classCode) :
    KeyVariantRestricted D DL DR C k v Rd ↔ KeyVariantRestricted D DL DR C k w Rd := by
  rcases k with (tag | x | y) | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact Iff.rfl
  · exact hk.elim
  · exact Iff.rfl
  · cases side
    · exact hk.elim
    · exact Iff.rfl
  · exact hk.elim
  · exact Iff.rfl

include fixed finite in
/-- **The passages of the copies through the letters** (Lemma 14.24): every copy passes every letter
by an actual passage with its restriction identity, one passage for all copies at the shared keys. -/
theorem exists_keyVariantReads :
    ∃ reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode,
      (∀ k v, KeyVariantRestricted D DL DR C k v (reads k v)) ∧
      ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w := by
  classical
  by_cases hne : Nonempty (ClassVariant D DL DR C)
  · obtain ⟨v₀⟩ := hne
    choose rd hrd using exists_keyVariantRead D DL DR C fixed finite
    refine ⟨fun k v => if KeyVariantShared D DL DR k then rd k v₀ else rd k v, fun k v => ?_,
      fun k hk v w => by simp only [hk, ↓reduceIte]⟩
    by_cases hk : KeyVariantShared D DL DR k
    · simp only [hk, ↓reduceIte]
      exact (keyVariantRestricted_shared D DL DR C hk v₀ v _).mp (hrd k v₀)
    · simp only [hk, ↓reduceIte]
      exact hrd k v
  · exact ⟨fun _ v => (hne ⟨v⟩).elim, fun _ v => (hne ⟨v⟩).elim, fun _ _ v => (hne ⟨v⟩).elim⟩

end SymPlGH.Record.Direct
