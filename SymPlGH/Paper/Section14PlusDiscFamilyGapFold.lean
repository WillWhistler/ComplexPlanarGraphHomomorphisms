module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupPrefix
public import SymPlGH.Paper.Section14PlusDiscFamilyCupSize
public import SymPlGH.Paper.Section14PlusDiscFamilyScanRun
public import SymPlGH.Paper.Section14PlusDiscFamilyGapTest
public import SymPlGH.Paper.Section14PlusDiscFamilyGapTickCode
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! Bounded insertion scan testing placeability. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

abbrev GapFixed := WordProgram × List ℕ
abbrev gapFixedB : BitEncoding GapFixed := prodBitEncoding programBits LNB

abbrev GapState (P : PlusData) := GapFixed × GapScan P
abbrev gapStateB (P : PlusData) : BitEncoding (GapState P) := prodBitEncoding gapFixedB (gapScanB P)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

def gapFixed : GapFixed := (Cat.plusProgram ws, wordLens (Cat.plusProgram ws))

def gapStart (ts : List (DTok P)) (n : ℕ) : GapScan P := (([], ts, n), true)

variable (d : SDisc P) (n : ℕ)

/-- A single Boolean augments the scan, preserving the quartic bound. -/
private theorem gap_state_bound (k : ℕ) (hk : k ≤ (Disc.stoks Cat ws d).length) :
    (gapStateB P).size (gapFixed Cat ws, (gapTick Cat ws)^[k] (gapStart (Disc.stoks Cat ws d) n)) ≤
      2000000002 * ((prodBitEncoding (gapStateB P) (dtoksBits P)).size
        ((gapFixed Cat ws, gapStart (Disc.stoks Cat ws d) n), Disc.stoks Cat ws d) + 1)^4 := by
  let B := (prodBitEncoding (gapStateB P) (dtoksBits P)).size
    ((gapFixed Cat ws, gapStart (Disc.stoks Cat ws d) n), Disc.stoks Cat ws d)
  have ha : 2 ≤ B ∧ 2 * gapFixedB.size (gapFixed Cat ws) + 1 ≤ B ∧
      (cupScanB P).size ([], Disc.stoks Cat ws d, n) ≤ B ∧ (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B := by
    simp only [B, gapStateB, gapScanB, gapStart, prodBitEncoding_size]
    omega
  obtain ⟨hb, hfixed, hi, ht⟩ := ha
  have hc : programBits.size (Cat.plusProgram ws) ≤ B ∧
      LNB.size (wordLens (Cat.plusProgram ws)) ≤ B := by
    simp only [gapFixed, gapFixedB, prodBitEncoding_size] at hfixed
    omega
  have hx : swBits.size [] ≤ B := by rw [swBits, lsize_nil]; exact hb
  have hm := sInsertCup_size Cat ws d n [] B hc.1 hc.2 ht hx
  have hf := (length_le_listBitEncodingSize (dtokBits P) _).trans ht
  have hs := cupTick_prefix Cat ws [] ([], Disc.stoks Cat ws d, n) k _ hk B hb hc.2 hi
    (by rw [cupTick_inserts]; exact hm) hf
  have hpow := Nat.le_self_pow (n := 4) (by decide) (B + 1)
  change _ ≤ 2000000002 * (B + 1)^4
  rw [gapStateB, prodBitEncoding_size, gapScanB, prodBitEncoding_size (cupScanB P) BB]
  simp only [gapStart, gapTick_iter_fst, BB, boolBitEncoding_size]
  omega

/-- Advance one step of the placeability test, retaining the fixed word data. -/
def gapFoldTickP : Program (GapState P × DTok P) (GapState P)
    (prodBitEncoding (gapStateB P) (dtokBits P)) (gapStateB P) :=
  let s := projectFirst (gapStateB P) (dtokBits P)
  let a := (projectFirst gapFixedB (gapScanB P)).comp s
  let W := (projectFirst programBits LNB).comp a
  let lens := (projectSecond programBits LNB).comp a
  let cursor := (projectSecond gapFixedB (gapScanB P)).comp s
  a.fanout (gapTickP W lens cursor)

theorem gapFoldTickP_run (s : GapScan P) (t : DTok P) :
    gapFoldTickP.run ((gapFixed Cat ws, s), t) = (gapFixed Cat ws, gapTick Cat ws s) := by
  rw [gapFoldTickP, Program.fanout_run, gapTickP_run Cat ws _ _ _ _ rfl rfl]
  rfl

def gapFoldP : Program (GapState P × List (DTok P)) (GapState P)
    (prodBitEncoding (gapStateB P) (dtoksBits P)) (gapStateB P) :=
  boundedFold (gapStateB P) (dtokBits P) gapFoldTickP (([], []), ([], [], 0), true) 2000000002 4

private theorem gap_fold_iterate (ts : List (DTok P)) (s : GapScan P) :
    ts.foldl (fun y t => gapFoldTickP.run (y, t)) (gapFixed Cat ws, s) =
      (gapFixed Cat ws, (gapTick Cat ws)^[ts.length] s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, gapFoldTickP_run, ih, List.length_cons, Function.iterate_succ_apply]

/-- The bounded program recovers both the cup scan and the placeability bit. -/
theorem gapFoldP_run :
    gapFoldP.run ((gapFixed Cat ws, gapStart (Disc.stoks Cat ws d) n), Disc.stoks Cat ws d) =
      (gapFixed Cat ws, (gapTick Cat ws)^[(Disc.stoks Cat ws d).length]
        (gapStart (Disc.stoks Cat ws d) n)) := by
  rw [gapFoldP, boundedFold_run]
  · exact gap_fold_iterate Cat ws _ _
  intro l r he
  unfold stateAfter
  rw [gap_fold_iterate]
  exact gap_state_bound Cat ws d n l.length (by rw [he, List.length_append]; omega)


end SymPlGH.Paper.Section14Record
