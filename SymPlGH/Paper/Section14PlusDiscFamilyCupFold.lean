module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupPrefix
public import SymPlGH.Paper.Section14PlusDiscFamilyCupSize
public import SymPlGH.Paper.Section14PlusDiscFamilyCupTickCode
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! One tick per input token. The fixed tables and inserted string are
held in the state, so the list driving the fold is the original token list. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

abbrev CupFixed := WordProgram × List ℕ × List SItem
abbrev cupFixedB : BitEncoding CupFixed := prodBitEncoding programBits (prodBitEncoding LNB swBits)

abbrev cupFoldState (P : PlusData) := CupFixed × CupScan P
abbrev cupStateB (P : PlusData) : BitEncoding (cupFoldState P) := prodBitEncoding cupFixedB (cupScanB P)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (X : List SItem)

def cupFixed : CupFixed := (Cat.plusProgram ws, wordLens (Cat.plusProgram ws), X)

/-- Ignore the value of the clock token and inspect the first unread token instead. -/
def cupFoldTickP : Program (cupFoldState P × DTok P) (cupFoldState P)
    (prodBitEncoding (cupStateB P) (dtokBits P)) (cupStateB P) :=
  let s := projectFirst (cupStateB P) (dtokBits P)
  let a := (projectFirst cupFixedB (cupScanB P)).comp s
  let b := (projectSecond programBits (prodBitEncoding LNB swBits)).comp a
  let W := (projectFirst programBits _).comp a
  let lens := (projectFirst LNB swBits).comp b
  let word := (projectSecond LNB swBits).comp b
  let cursor := (projectSecond cupFixedB (cupScanB P)).comp s
  a.fanout (cupTickP W lens word cursor)

theorem cupFoldTickP_run (s : CupScan P) (t : DTok P) :
    cupFoldTickP.run ((cupFixed Cat ws X, s), t) = (cupFixed Cat ws X, cupTick Cat ws X s) := by
  rw [cupFoldTickP, Program.fanout_run, cupTickP_run Cat ws _ _ _ _ _ rfl rfl]
  rfl

def cupFoldP : Program (cupFoldState P × List (DTok P)) (cupFoldState P)
    (prodBitEncoding (cupStateB P) (dtoksBits P)) (cupStateB P) :=
  boundedFold (cupStateB P) (dtokBits P) cupFoldTickP (([], [], []), [], [], 0) 1000000001 4

private theorem cup_fold_iterate (ts : List (DTok P)) (s : CupScan P) :
    ts.foldl (fun y t => cupFoldTickP.run (y, t)) (cupFixed Cat ws X, s) =
      (cupFixed Cat ws X, (cupTick Cat ws X)^[ts.length] s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, cupFoldTickP_run, ih, List.length_cons, Function.iterate_succ_apply]

variable (d : SDisc P) (n : ℕ)
  (hscan : (cupTick Cat ws X)^[(Disc.stoks Cat ws d).length] ([], Disc.stoks Cat ws d, n) =
    (Disc.stoks Cat ws (sInsertCup Cat ws d n X), [], 0))
include hscan

private theorem cup_state_bound (k : ℕ) (hk : k ≤ (Disc.stoks Cat ws d).length) :
    (cupStateB P).size (cupFixed Cat ws X, (cupTick Cat ws X)^[k] ([], Disc.stoks Cat ws d, n)) ≤
      1000000001 * ((prodBitEncoding (cupStateB P) (dtoksBits P)).size
        ((cupFixed Cat ws X, [], Disc.stoks Cat ws d, n), Disc.stoks Cat ws d) + 1)^4 := by
  let B := (prodBitEncoding (cupStateB P) (dtoksBits P)).size
    ((cupFixed Cat ws X, [], Disc.stoks Cat ws d, n), Disc.stoks Cat ws d)
  have ha : 2 ≤ B ∧ 2 * cupFixedB.size (cupFixed Cat ws X) + 1 ≤ B ∧
      (cupScanB P).size ([], Disc.stoks Cat ws d, n) ≤ B ∧ (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B := by
    simp only [B, cupStateB, prodBitEncoding_size]
    omega
  obtain ⟨hb, hfixed, hi, ht⟩ := ha
  have hc : programBits.size (Cat.plusProgram ws) ≤ B ∧
      LNB.size (wordLens (Cat.plusProgram ws)) ≤ B ∧ swBits.size X ≤ B := by
    simp only [cupFixed, cupFixedB, prodBitEncoding_size] at hfixed
    omega
  obtain ⟨hw, hl, hx⟩ := hc
  have hm := sInsertCup_size Cat ws d n X B hw hl ht hx
  have hf := (length_le_listBitEncodingSize (dtokBits P) _).trans ht
  have hs := cupTick_prefix Cat ws X ([], Disc.stoks Cat ws d, n) k _ hk B hb hl hi
    (by rw [hscan]; exact hm) hf
  have hpow := Nat.le_self_pow (n := 4) (by decide) (B + 1)
  change _ ≤ 1000000001 * (B + 1)^4
  rw [cupStateB, prodBitEncoding_size]
  dsimp only
  omega

/-- A correct scan is reproduced by the bounded fold on the input tokens. -/
theorem cupFoldP_run :
    cupFoldP.run ((cupFixed Cat ws X, [], Disc.stoks Cat ws d, n), Disc.stoks Cat ws d) =
      (cupFixed Cat ws X, Disc.stoks Cat ws (sInsertCup Cat ws d n X), [], 0) := by
  rw [cupFoldP, boundedFold_run]
  · rw [cup_fold_iterate, hscan]
  intro l r he
  unfold stateAfter
  rw [cup_fold_iterate]
  exact cup_state_bound Cat ws X d n hscan l.length (by rw [he, List.length_append]; omega)


end SymPlGH.Paper.Section14Record
