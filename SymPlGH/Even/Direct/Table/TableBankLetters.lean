module

public import SymPlGH.Even.Direct.Table.TableStrandLawsClosed

/-!
# The bank letters of the replay table of even inputs

See Section 14. The bank letters are the letters of the currents of the
two banks (`EvenTableLetters.bankLetterList`). The letter transports keep each bank (the strand laws of the letter
transports, `EvenTableLetters.strandLaws_closed`), so the bank letters are closed under the letter transports through
every letter (`EvenTableLetters.letterTr_mem_bankLetterList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The bank letters** of both shores: the letters of the currents of the two banks. -/
def bankLetterList : List ℕ :=
  [false, true].flatMap fun s => (Finset.univ : Finset (TableBank DL DR s)).toList.map (E.bankN s)

/-- A letter is a bank letter exactly when it is the bank letter of some member. -/
theorem mem_bankLetterList {M : ℕ} : M ∈ E.bankLetterList ↔ ∃ s, ∃ A : TableBank DL DR s, E.bankN s A = M := by
  constructor
  · intro h
    simp only [bankLetterList, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at h
    obtain ⟨s, -, A, hA⟩ := h
    exact ⟨s, A, hA⟩
  · rintro ⟨s, A, rfl⟩
    simp only [bankLetterList, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨s, by cases s <;> simp, A, rfl⟩

/-- **The bank letters are closed under the letter transports** (for Lemma 14.13): the transport of the current of a
bank through a letter is a current of the same bank. -/
theorem letterTr_mem_bankLetterList (y : Letter) {M : ℕ} (hM : M ∈ E.bankLetterList) :
    E.letterTr y M ∈ E.bankLetterList := by
  obtain ⟨s, A, rfl⟩ := E.mem_bankLetterList.mp hM
  obtain ⟨-, -, -, closed⟩ := E.strandLaws_closed
  obtain ⟨B, hB⟩ := closed s y _ ⟨A, rfl⟩
  exact E.mem_bankLetterList.mpr ⟨s, B, hB⟩

end EvenTableLetters

end SymPlGH.Record.Direct
