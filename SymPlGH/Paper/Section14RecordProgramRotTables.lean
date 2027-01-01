module

public import SymPlGH.Paper.Section14RecordProgramFormsRoute
public import SymPlGH.Paper.Section14RecordKitRotation
public import SymPlGH.Even.Direct.Table.TableBankLetters
public import SymPlGH.Paper.Section14RecordKitFinite
public import SymPlGH.Paper.Section14RecordKitPlane

/-!
# The transports of the route as finite tables (proof of Lemma 14.23)

The current transported across a word of table letters moves only the bank currents, and keeps them among the bank
currents (`trW_of_not_mem`, `trW_mem`). So the transport across a word is determined by its table on the numbers
below a fixed bound `d` above all bank letters (`wordTransTable`, `trW_eq_table`), and the table of a juxtaposition of
words is the composite of the tables (`wordTransTable_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

theorem routeExtraction_transported : (routeExtraction X).transported = trW (routeLetters X).letterTr := rfl

/-- **A current that is no bank current is fixed by every letter transport.** -/
theorem letterTr_fix (y : Letter) {M : ℕ} (h : M ∉ (routeLetters X).bankLetterList) :
    (routeLetters X).letterTr y M = M := by
  refine (routeLetters X).letterTr_of_not_mem y M (fun hL => h ?_) (fun hR => h ?_)
  · obtain ⟨A, hA⟩ := hL; exact (routeLetters X).mem_bankLetterList.2 ⟨false, A, hA⟩
  · obtain ⟨A, hA⟩ := hR; exact (routeLetters X).mem_bankLetterList.2 ⟨true, A, hA⟩

theorem trW_fix : ∀ (W : Word) {M : ℕ}, M ∉ (routeLetters X).bankLetterList → trW (routeLetters X).letterTr W M = M
  | [], _, _ => rfl
  | y :: W, M, h => by rw [trW, trW_fix W h, letterTr_fix X y h]

theorem trW_mem : ∀ (W : Word) {M : ℕ}, M ∈ (routeLetters X).bankLetterList →
    trW (routeLetters X).letterTr W M ∈ (routeLetters X).bankLetterList
  | [], _, h => h
  | y :: W, M, h => by rw [trW]; exact (routeLetters X).letterTr_mem_bankLetterList y (trW_mem W h)

/-- **The bound of the tables**: above every bank letter. -/
def transBound : ℕ := (routeLetters X).bankLetterList.foldr max 0 + 1

theorem lt_transBound {M : ℕ} (h : M ∈ (routeLetters X).bankLetterList) : M < transBound X := by
  have : ∀ l : List ℕ, ∀ m ∈ l, m ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact le_max_left _ _
        · exact (ih m hm).trans (le_max_right _ _)
  have := this _ M h
  unfold transBound; omega

theorem trW_lt (W : Word) {M : ℕ} (hM : M < transBound X) : trW (routeLetters X).letterTr W M < transBound X := by
  by_cases h : M ∈ (routeLetters X).bankLetterList
  · exact lt_transBound X (trW_mem X W h)
  · rw [trW_fix X W h]; exact hM

/-- **The table of the transport across a word of table letters.** -/
def wordTransTable (W : Word) : List ℕ := (List.range (transBound X)).map (trW (routeLetters X).letterTr W)

theorem length_wordTransTable (W : Word) : (wordTransTable X W).length = transBound X := by simp [wordTransTable]

theorem wordTransTable_getD (W : Word) {M : ℕ} (hM : M < transBound X) :
    (wordTransTable X W).getD M M = trW (routeLetters X).letterTr W M := by
  rw [List.getD_eq_getElem?_getD, wordTransTable, List.getElem?_map, List.getElem?_range hM]; rfl

/-- **The transport across a word is read off its table.** -/
theorem trW_eq_table (W : Word) (M : ℕ) :
    trW (routeLetters X).letterTr W M = if M < transBound X then (wordTransTable X W).getD M M else M := by
  split_ifs with h
  · exact (wordTransTable_getD X W h).symm
  · refine trW_fix X W fun hm => h (lt_transBound X hm)

theorem wordTransTable_lt (W : Word) : ∀ m ∈ wordTransTable X W, m < transBound X := by
  intro m hm
  simp only [wordTransTable, List.mem_map, List.mem_range] at hm
  obtain ⟨M, hM, rfl⟩ := hm
  exact trW_lt X W hM

/-- **The table of a juxtaposition of words is the composite of their tables.** -/
theorem wordTransTable_append (W₁ W₂ : Word) :
    wordTransTable X (W₁ ++ W₂) = (wordTransTable X W₂).map fun m => (wordTransTable X W₁).getD m m := by
  simp only [wordTransTable, List.map_map]
  refine List.map_congr_left fun M hM => ?_
  rw [List.mem_range] at hM
  simp only [Function.comp_apply, trW_append]
  have := wordTransTable_getD X W₁ (trW_lt X W₂ hM)
  simp only [wordTransTable] at this
  exact this.symm

/-- The table of a whole letter. -/
def letterTable (a : Letter) : List ℕ := wordTransTable X (wholeWord (routeBlocks X).wl a)

/-- The identity table. -/
def idTransTable : List ℕ := wordTransTable X []

/-- **The table of the transport across the spelled string of a word.** -/
def wordTable (Q : Word) : List ℕ := wordTransTable X (expandW (routeBlocks X).wl Q)

theorem wordTable_snoc (Q : Word) (a : Letter) :
    wordTable X (Q ++ [a]) = (letterTable X a).map fun m => (wordTable X Q).getD m m := by
  rw [wordTable, expandW_append, wordTransTable_append]
  simp [expandW, letterTable, wordTable]

theorem letterTable_of_ge (a : Letter) (h : (routeBlocks X).nb ≤ a.1) : letterTable X a = idTransTable X := by
  rcases a with ⟨c, o⟩
  simp only [letterTable, idTransTable, wholeWord, routeWl_eq_nil X h]
  cases o <;> simp [WordNode.dualWord]

end Route

end SymPlGH.Paper.Section14RecordKit
