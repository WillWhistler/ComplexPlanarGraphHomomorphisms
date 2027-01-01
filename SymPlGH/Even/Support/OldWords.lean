module

public import SymPlGH.Even.Support.BankDual
public import SymPlGH.Even.Direct.CarryMateDual

@[expose] public section

attribute [local simp] Function.swap

/-!
# Finite support of the old words

See Theorem 42.2 and Lemma 14.20, applied on the constituent slots of each whole letter and also on duals:
first all left currents are put at the front in order, then all right currents immediately behind them, so that
`w⪯B_L B_R B_1=:B`; this proves finite support.

Every oriented old letter of the table of an even datum is dominated by one generator (`letterObj_dominated`): a
letter is another chart of the cut of the packet of its key; the pads and the field currents are currents of the
banks on their source paths, with the cut of their label; the genuine dual of a carry is the carry of the mate
label (`RightEntranceCarriers.mateDual`), the genuine dual of a current is dominated by the current of the inverse
label (`labelDual_dominated`). Hence every word of old letters is dominated by a word of generators,
and by the domination of the words
of generators (`exists_genDomination`) every word of old letters is dominated by one finite family
(`exists_oldWordDomination`), of total dimension at most `nameBound q period nL nR` (Section 42,
`exists_oldWordDomination_dims`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

/-- The mate of the mate of a carry label is the label. -/
theorem carryLabel_mate_mate {period phasePeriod : ℕ} (t : RightCarryLabel period phasePeriod) :
    t.mate.mate = t := by
  have pos : 0 < period := Nat.zero_lt_of_lt t.power.isLt
  have k := t.power.isLt
  apply Subtype.ext
  refine Prod.ext (Fin.ext ?_) rfl
  change (period - (period - t.power.val) % period) % period = t.power.val
  rcases Nat.eq_zero_or_pos t.power.val with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt pos h), Nat.sub_sub_self k.le, Nat.mod_eq_of_lt k]

section Words

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **Domination letter by letter**: if every letter is dominated by the image of a map of letters, every word is
dominated by its image. -/
theorem wordObj_dominated_map {α γ : Type} {M : α → NativeObject R} {N : γ → NativeObject R} (f : α → γ)
    (h : ∀ x, Dominated (M x) (fun _ : Unit => N (f x))) :
    ∀ V : List α, Dominated (wordObj M V) (fun _ : Unit => wordObj N (V.map f))
  | [] => Dominated.single () rfl
  | x :: V => ((h x).tensor (wordObj_dominated_map f h V)).reindex (fun _ => ()) (fun _ => rfl)

end Words

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The packet of a key is a generator** (Section 14): a carry or a bank current itself, a pad the
identity current of its bank, a field current its current of the bank. -/
theorem segment_dominated (k : EntranceTableKey D period phasePeriod DL DR) :
    ∃ g : EntranceLetterKey D period phasePeriod DL DR,
      Dominated (ofCut (entranceTableSegment D DL DR C k).packet.cut) (fun _ : Unit => genObj C g) := by
  rcases k with g | ⟨⟨s, a, b⟩ | ⟨⟨x, u⟩ | ⟨y, u⟩⟩⟩
  · exact ⟨g, Dominated.single () rfl⟩
  · cases s
    · exact ⟨Sum.inr (Sum.inl DL.identityBankLabel), Dominated.single () rfl⟩
    · refine ⟨Sum.inr (Sum.inr DR.identityBankLabel), Dominated.single () ?_⟩
      change ofCut (DR.labelPacketCut DR.identityBankLabel) =
        ofCut (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut
      rw [DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a b, DR.labelPacketCut_identity]
  · exact ⟨Sum.inr (Sum.inl x), Dominated.single () rfl⟩
  · exact ⟨Sum.inr (Sum.inr y), Dominated.single () rfl⟩

/-- **The genuine dual of the packet of a key is dominated by a generator** (Section 14): the carry of
the mate label for a carry, the current of the inverse label for a current. -/
theorem segmentDual_dominated (k : EntranceTableKey D period phasePeriod DL DR) :
    ∃ g : EntranceLetterKey D period phasePeriod DL DR,
      Dominated (ofCut (entranceTableSegment D DL DR C k).packet.cut.dual) (fun _ : Unit => genObj C g) := by
  rcases k with ⟨t | x | y⟩ | ⟨⟨s, a, b⟩ | ⟨⟨x, u⟩ | ⟨y, u⟩⟩⟩
  · have h := mem_hom_of_paidMap (C.mateDual DL.control t.mate)
    rw [carryLabel_mate_mate] at h
    have hi : (1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
        (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) ℂ)ᴴ * 1 = 1 := by
      simp
    exact ⟨Sum.inl t.mate, Dominated.of_isometry () _ h hi⟩
  · obtain ⟨x', h⟩ := labelDual_dominated D DL x
    exact ⟨Sum.inr (Sum.inl x'), h⟩
  · obtain ⟨y', h⟩ := labelDual_dominated D DR y
    exact ⟨Sum.inr (Sum.inr y'), h⟩
  · cases s
    · obtain ⟨x', h⟩ := labelDual_dominated D DL DL.identityBankLabel
      exact ⟨Sum.inr (Sum.inl x'), h⟩
    · obtain ⟨y', h⟩ := labelDual_dominated D DR DR.identityBankLabel
      refine ⟨Sum.inr (Sum.inr y'), ?_⟩
      change Dominated (ofCut (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.dual) _
      rw [DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a b, ← DR.labelPacketCut_identity]
      exact h
  · obtain ⟨x', h⟩ := labelDual_dominated D DL x
    exact ⟨Sum.inr (Sum.inl x'), h⟩
  · obtain ⟨y', h⟩ := labelDual_dominated D DR y
    exact ⟨Sum.inr (Sum.inr y'), h⟩

variable {C} (E : EvenTableLetters D DL DR C)

/-- **Every oriented old letter is dominated by a generator** (Theorem 42.2). -/
theorem letterObj_dominated (x : Letter) :
    ∃ g : EntranceLetterKey D period phasePeriod DL DR, Dominated (OldTable.letterObj E x) (fun _ : Unit => genObj C g) := by
  obtain ⟨n, o⟩ := x
  cases o
  · obtain ⟨g, hg⟩ := segment_dominated C (E.keyOf n)
    refine ⟨g, ?_⟩
    rw [OldTable.letterObj_false]
    exact (rechart_dominated _ _ _ _).trans fun _ => hg
  · obtain ⟨g, hg⟩ := segmentDual_dominated C (E.keyOf n)
    refine ⟨g, ?_⟩
    rw [OldTable.letterObj_true]
    exact (rechart_dominated _ _ _ _).trans fun _ => hg

variable {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}

variable (DL') in
include DL' in
/-- **Finite support of the old words with dimensions** (Theorem 42.2: every old word `w` satisfies `w ⪯ B`;
Section 42, `dim B ≤ B_*`): one finite family of total dimension at most `nameBound q period nL nR` dominates the word
of every list of oriented old letters of the table of an even datum, `nL`, `nR` the currents of the two banks. -/
theorem exists_oldWordDomination_dims (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
    (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (dRoot' : D.presentation.field.K)
    (dRead' : D.transpose.presentation.field.complexEmbedding dRoot' = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite)
    (rootL : D.presentation.field.K) (rootReadL : D.presentation.field.complexEmbedding rootL = L.codeAtomLength DL.root)
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root) :
    ∃ (β : Type) (_ : Fintype β) (F : β → NativeObject D.residuePalette),
      ∑ b, Fintype.card (F b).X ≤ Decision.Even.Bound.nameBound q period (Nat.card DL.Label) (Nat.card DR.Label) ∧
      ∀ V : Word, Dominated (wordObj (OldTable.letterObj E) V) F := by
  obtain ⟨β, fin, F, hdim, hF⟩ := exists_genDomination_dims DL C DL' C' divides twoPower name dRoot dRead finite
    dRoot' dRead' finite' rootL rootReadL rootR rootReadR
  choose gen hgen using letterObj_dominated E
  exact ⟨β, fin, F, hdim, fun V => (wordObj_dominated_map gen hgen V).trans fun _ => hF _⟩

variable (DL') in
include DL' in
/-- **Finite support of the old words** (Theorem 42.2: every old word `w` satisfies `w ⪯ B`): one finite family
dominates the word of every list of oriented old letters of the table of an even datum. -/
theorem exists_oldWordDomination (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
    (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (dRoot' : D.presentation.field.K)
    (dRead' : D.transpose.presentation.field.complexEmbedding dRoot' = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite)
    (rootL : D.presentation.field.K) (rootReadL : D.presentation.field.complexEmbedding rootL = L.codeAtomLength DL.root)
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root) :
    ∃ (β : Type) (_ : Finite β) (F : β → NativeObject D.residuePalette),
      ∀ V : Word, Dominated (wordObj (OldTable.letterObj E) V) F :=
  let ⟨β, _, F, _, h⟩ := exists_oldWordDomination_dims E DL' C' divides twoPower name dRoot dRead finite dRoot'
    dRead' finite' rootL rootReadL rootR rootReadR
  ⟨β, inferInstance, F, h⟩

end SymPlGH.Even.Support
