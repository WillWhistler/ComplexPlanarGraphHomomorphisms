module

public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordKitRoute

/-!
# The spelled strings of the program are not empty (proof of Lemma 14.23, Section 14.10)

When every listed letter is spelled by a nonempty word of the datum (`PlusCatalogue.LettersSpelled`), a program whose
strings are nonempty words of listed letters has nonempty spelled strings (`Record.flatWord_pos`). At the matrix of
the datum the listed letters are the listed wire types with nonempty strings (`plusCatalogue_lettersSpelled`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **Every listed letter is spelled by a nonempty word of the datum**, read forwards or as its dual. -/
def PlusCatalogue.LettersSpelled {P : PlusData} (Cat : PlusCatalogue P) (letters : List ℕ) : Prop :=
  ∀ c ∈ letters, ∀ o : Bool, Cat.wl (c, o) ≠ []

/-- **The spelled strings of a program are not empty**, for nonempty strings of listed letters, every listed letter
being spelled by a nonempty word. -/
theorem Record.flatWord_pos {P : PlusData} {Cat : PlusCatalogue P} {letters : List ℕ} {ws : WordProgram}
    (hS : Cat.LettersSpelled letters) (hon : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p))
    (hne : ∀ p < ws.length, ws.word p ≠ []) :
    ∀ q < ws.length, 0 < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by
  intro q hq
  rw [Cat.word_flatAddr ws q hq, List.length_pos_iff]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne q hq)
  intro h
  rw [List.flatMap_eq_nil_iff] at h
  exact hS a.1 (hon q hq a ha) a.2 (h a ha)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
  [DecidableEq (ClassVariant D DL DR C)]

/-- **The listed letters of the kit are spelled by nonempty words** at the matrix of the datum. -/
theorem plusCatalogue_lettersSpelled :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).LettersSpelled
      (routeBlocks X).letters := by
  intro c hc o h
  have hw := ((routeBlocks X).mem_letters.1 hc).2
  rw [plusCatalogue_wl_eq] at h
  unfold flatLetter at h
  split_ifs at h
  · simp [WordNode.dualWord] at h; exact hw h
  · exact hw h

end Route

end SymPlGH.Paper.Section14Record
