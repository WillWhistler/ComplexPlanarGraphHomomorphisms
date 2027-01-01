module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCurLeaf
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPlain
public import SymPlGH.Paper.Section14PlusDiscFamilyEntId

/-! # The source identities of the two sides of a rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {α : Type} {R : α → Fin RT.letters → Prop} {o : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐦" => EntMarks Cat ws T R

theorem entMarks_empty {img : ℕ × ℕ → α} : 𝐦 img (Cat.idPorts ws []) o l := by
  intro x a h
  obtain ⟨j, -, ha⟩ := idPorts_entry Cat ws h
  have hj := (List.getElem?_eq_some_iff.mp ha).1
  simp [LiftedLetters.length_word, PlusCatalogue.pws] at hj

variable (Cat ws T) in
theorem entOut_empty : 𝐨 (Cat.idPorts ws []) = 1 :=
  (ins_id_empty Cat ws T).2

theorem entOut_cupPorts (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (D : List (ℕ × Bool)) : 𝐨 (Cat.cupPorts ws D) = 1 :=
  (ins_cupPorts_plain Cat ws T hσ D).2.1

/-- Each present side contributes one dual current at its own leaf. -/
theorem entMarks_src (h : EntBankLaws Cat T) (hd : ∀ y a, R y a → R y (RT.dual a))
    {sR sL : Option (ℕ × ℕ)} {sIR sIL : ℕ → α}
    (hr : ∀ N M, sR = some (N,M) → Cat.bank N ∧ R (sIR 0) (T.lo l (P.X.letterOf (N,false))))
    (hl : ∀ N M, sL = some (N,M) → Cat.bank N ∧ R (sIL 0) (T.lo l (P.X.letterOf (N,false)))) :
    𝐦 (fun x => (srcWO sIR sR ++ srcWO sIL sL).getD (x.1 - o) (sIR 0)) (sidesSrcE Cat ws sR sL) o l := by
  rcases sR with _ | ⟨N, M⟩ <;> rcases sL with _ | ⟨N', M'⟩
  · exact entMarks_empty
  · obtain ⟨hn, hy⟩ := hl _ _ rfl
    refine (entMarks_curId h hn hd hy true).congr ?_
    intro x hx hx'
    simp only [leafCount] at hx'
    rw [show x.1 - o = 0 by omega]
    rfl
  · obtain ⟨hn, hy⟩ := hr _ _ rfl
    refine (entMarks_curId h hn hd hy true).congr ?_
    intro x hx hx'
    simp only [leafCount] at hx'
    rw [show x.1 - o = 0 by omega]
    rfl
  · obtain ⟨hn, hy⟩ := hr _ _ rfl
    obtain ⟨hn', hy'⟩ := hl _ _ rfl
    simp only [sidesSrcE, srcPortsO, List.cons_append, List.nil_append, PlusCatalogue.idPorts]
    apply EntMarks.tensor
    · rw [entOut_curId h hn' true, permLift, inv_one, one_mul]
      refine (entMarks_curId h hn hd hy true).congr ?_
      intro x hx hx'
      simp only [leafCount] at hx'
      rw [show x.1 - o = 0 by omega]
      rfl
    · refine (entMarks_curId h hn' hd hy' true).congr ?_
      intro x hx hx'
      simp only [leafCount] at hx hx'
      rw [show x.1 - o = 1 by omega]
      rfl


end SymPlGH.Paper.Section14Record
