module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords

/-! # Reading an identity leaf at the target of its identity tree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐈" => Cat.idPorts ws
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐋" => outLettersC P.X 𝐖
local notation "𝐄" => LeafEntry T (inPC T P.X 𝐖) 𝐎 P.X 𝐖

private def EntryAtTgt (T : LiftedLetters RT P.R.letters H) (c : CExpr P.R.signature) : Prop :=
  ∀ (l : H) (o : ℕ) (x : ℕ × ℕ) (a : Fin RT.letters), 𝐄 l c o x a →
    ∃ j : ℕ, ((runTgt 𝐖 c o)[j]?).map Prod.fst = some x ∧
      (T.word (𝐋 c) (permLift (𝐎 c) l))[j]? = some a

private theorem entryAtTgt_identity (p : ℕ × Bool) : EntryAtTgt Cat ws T (.identity p) := by
  rintro l o x a ⟨e, he, j, hj⟩
  simp only [leafInfo, List.mem_singleton] at he
  subst e
  exact ⟨j, hj.elim (fun h => h) (fun h => h)⟩

private theorem entryAtTgt_tensor {f g : CExpr P.R.signature}
    (hf : EntryAtTgt Cat ws T f) (hg : EntryAtTgt Cat ws T g) :
    EntryAtTgt Cat ws T (.tensor f g) := by
  rintro l o x a ⟨e, he, k, hk⟩
  rw [leafInfo, List.mem_append] at he
  have hrl := length_runTgt_outL (X := P.X) (ws := 𝐖) f o
  simp only [runTgt, outPC, outLettersC, wordPerm_append, T.word_append]
  rcases he with he | he
  · obtain ⟨j, hx, ha⟩ := hf _ _ x a ⟨e, he, k, hk⟩
    have hj := (List.getElem?_eq_some_iff.mp ha).1
    rw [LiftedLetters.length_word] at hj
    refine ⟨j, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)]
      exact hx
    · rw [List.getElem?_append_left (by rw [LiftedLetters.length_word]; exact hj)]
      simpa only [outPC, permLift, mul_inv_rev, mul_assoc] using ha
  · obtain ⟨j, hx, ha⟩ := hg _ _ x a ⟨e, he, k, hk⟩
    refine ⟨(𝐋 f).length + j, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hrl, Nat.add_sub_cancel_left]
      exact hx
    · rw [List.getElem?_append_right (by rw [LiftedLetters.length_word]; omega),
        LiftedLetters.length_word, Nat.add_sub_cancel_left]
      simpa only [outPC, permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using ha

private theorem entryAtTgt_ids : ∀ ps : List (ℕ × Bool), EntryAtTgt Cat ws T (𝐈 ps)
  | [] => entryAtTgt_identity Cat ws _
  | [p] => entryAtTgt_identity Cat ws p
  | p :: q :: qs => entryAtTgt_tensor Cat ws (entryAtTgt_identity Cat ws p) (entryAtTgt_ids (q :: qs))

/-- Every typed letter of an identity leaf is read at the target of the whole identity. -/
theorem idPorts_entry {ps : List (ℕ × Bool)} {l : H} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : 𝐄 l (𝐈 ps) o x a) :
    ∃ j : ℕ, ((runTgt 𝐖 (𝐈 ps) o)[j]?).map Prod.fst = some x ∧
      (T.word ((Cat.pws ws ps).map P.X.letterOf)
        (leftLift T.σ ((Cat.pws ws ps).map P.X.letterOf) l))[j]? = some a := by
  obtain ⟨j, hx, ha⟩ := entryAtTgt_ids Cat ws ps l o x a h
  rw [outPC, (rot_idPorts_letters Cat ws ps).2, permLift_wordPerm] at ha
  exact ⟨j, hx, ha⟩


end SymPlGH.Paper.Section14Record
