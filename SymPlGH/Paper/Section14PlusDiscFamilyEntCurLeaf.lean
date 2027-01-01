module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks

/-! # Typed leaves on a current and its dual -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {α : Type} {R : α → Fin RT.letters → Prop} {o M : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐪" b:arg => (Cat.leafAddr ws (M,b), false)
local notation "𝐚" b:arg => P.X.letterOf (M,b)

variable (h : EntBankLaws Cat T) (hM : Cat.bank M)

private theorem entCurrent_port (h : EntBankLaws Cat T) (hM : Cat.bank M) (b : Bool) :
    portWordAt 𝐖 (𝐪 b) = [(M,b)] := by
  have hm : (M,b) ∈ Cat.letters := by
    cases b
    · exact h.bank _ hM
    · exact Cat.letters_dual _ (h.bank _ hM)
  simp [portWordAt, Cat.word_leafAddr ws _ hm]

private theorem entCurrent_sigma (h : EntBankLaws Cat T) (hM : Cat.bank M) (b : Bool) :
    T.σ (𝐚 b) = 1 := by
  cases b
  · exact h.sigma _ hM
  · exact h.sigma_neg hM

private theorem entCurrent_dual (M : ℕ) :
    WordNode.dualWord [(M,false)] = [(M,true)] := rfl

include h hM

theorem entOut_curId (b : Bool) : 𝐨 (.identity (𝐪 b)) = 1 := by
  simp [outPC, outLettersC, entCurrent_port h hM, entCurrent_sigma h hM]

theorem entOut_curCup : 𝐨 (.cup (𝐪 false)) = 1 := by
  simp [outPC, outLettersC, entCurrent_port h hM, entCurrent_dual, entCurrent_sigma h hM]

variable (hd : ∀ y a, R y a → R y (RT.dual a)) {y : α} (hy : R y (T.lo l (𝐚 false)))
include hd hy

theorem entMarks_curId (b : Bool) :
    𝐦 (fun _ => y) (.identity (𝐪 b)) o l := by
  rintro x a ⟨e, he, j, hj⟩
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  have ha : a ∈ T.word [𝐚 b] l := by
    rcases hj with ⟨-,hj⟩ | ⟨-,hj⟩ <;>
      simpa [inPC, outPC, inLettersC, outLettersC, entCurrent_port h hM, permLift,
        entCurrent_sigma h hM] using List.mem_of_getElem? hj
  simp only [LiftedLetters.word, List.mem_singleton] at ha
  subst a
  cases b
  · exact hy
  · rw [h.lo_neg hM]
    exact hd _ _ hy

theorem entMarks_curCup :
    𝐦 (fun _ => y) (.cup (𝐪 false)) o l := by
  rintro x a ⟨e, he, j, hj⟩
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  rcases hj with ⟨hx,-⟩ | ⟨-,hj⟩
  · simp [runSrc] at hx
  have ha := List.mem_of_getElem? hj
  simp [outPC, outLettersC, entCurrent_port h hM, entCurrent_dual, permLift,
    LiftedLetters.word, entCurrent_sigma h hM, h.lo_neg hM] at ha
  rcases ha with rfl|rfl
  · exact hy
  · exact hd _ _ hy

theorem entMarks_curCap :
    𝐦 (fun _ => y) (.cap (𝐪 false)) o l := by
  rintro x a ⟨e, he, j, hj⟩
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  rcases hj with ⟨-,hj⟩ | ⟨hx,-⟩
  · have ha := List.mem_of_getElem? hj
    simp [inPC, inLettersC, entCurrent_port h hM, entCurrent_dual, permLift,
      LiftedLetters.word, entCurrent_sigma h hM, h.lo_neg hM] at ha
    rcases ha with rfl|rfl
    · exact hd _ _ hy
    · exact hy
  · simp [runTgt] at hx


end SymPlGH.Paper.Section14Record
