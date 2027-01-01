module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupPrefix
public import SymPlGH.Paper.Section14PlusDiscFamilyCupSize
public import SymPlGH.Paper.Section14PlusDiscFamilyScanRun
public import SymPlGH.Paper.Section14PlusDiscFamilyTrackLen
public import SymPlGH.Paper.Section14PlusDiscFamilyTrackCode
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! Bounded insertion scan carrying its trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

abbrev TrackFixed := WordProgram × List ℕ
abbrev trackFixedB : BitEncoding TrackFixed := prodBitEncoding programBits LNB

abbrev TrackState (P : PlusData) := TrackFixed × TrackedScan P
abbrev trackStateB (P : PlusData) : BitEncoding (TrackState P) := prodBitEncoding trackFixedB (trackedScanB P)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

def trackFixed : TrackFixed := (Cat.plusProgram ws, wordLens (Cat.plusProgram ws))

def trackStart (ts : List (DTok P)) (n : ℕ) : TrackedScan P := (([], ts, n), [], 0)

variable (d : SDisc P) (n : ℕ)

/-- The scan contributes a quartic bound. The trace adds only linearly many bits. -/
private theorem track_state_bound (k : ℕ) (hk : k ≤ (Disc.stoks Cat ws d).length) :
    (trackStateB P).size (trackFixed Cat ws, (trackedTick Cat ws)^[k] (trackStart (Disc.stoks Cat ws d) n)) ≤
      2000001026 * ((prodBitEncoding (trackStateB P) (dtoksBits P)).size
        ((trackFixed Cat ws, trackStart (Disc.stoks Cat ws d) n), Disc.stoks Cat ws d) + 1)^4 := by
  let B := (prodBitEncoding (trackStateB P) (dtoksBits P)).size
    ((trackFixed Cat ws, trackStart (Disc.stoks Cat ws d) n), Disc.stoks Cat ws d)
  have ha : 2 ≤ B ∧ 2 * trackFixedB.size (trackFixed Cat ws) + 1 ≤ B ∧
      (cupScanB P).size ([], Disc.stoks Cat ws d, n) ≤ B ∧ (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B := by
    simp only [B, trackStateB, trackedScanB, trackStart, prodBitEncoding_size]
    omega
  obtain ⟨hb, hfixed, hi, ht⟩ := ha
  have hc : programBits.size (Cat.plusProgram ws) ≤ B ∧
      LNB.size (wordLens (Cat.plusProgram ws)) ≤ B := by
    simp only [trackFixed, trackFixedB, prodBitEncoding_size] at hfixed
    omega
  have hx : swBits.size [] ≤ B := by rw [swBits, lsize_nil]; exact hb
  have hm := sInsertCup_size Cat ws d n [] B hc.1 hc.2 ht hx
  have hf := (length_le_listBitEncodingSize (dtokBits P) _).trans ht
  have hs := cupTick_prefix Cat ws [] ([], Disc.stoks Cat ws d, n) k _ hk B hb hc.2 hi
    (by rw [cupTick_inserts]; exact hm) hf
  have hpow := Nat.le_self_pow (n := 4) (by decide) (B + 1)
  have htrace := trackedTick_trace_bound Cat ws (Disc.stoks Cat ws d) n k
  change _ ≤ 2000001026 * (B + 1)^4
  rw [trackStateB, prodBitEncoding_size, trackedScanB, prodBitEncoding_size (cupScanB P) cupTraceB]
  simp only [trackStart, trackedTick_iter_fst]
  omega

/-- Advance one step of the tracked scan, retaining the fixed word data. -/
def trackFoldTickP : Program (TrackState P × DTok P) (TrackState P)
    (prodBitEncoding (trackStateB P) (dtokBits P)) (trackStateB P) :=
  let s := projectFirst (trackStateB P) (dtokBits P)
  let a := (projectFirst trackFixedB (trackedScanB P)).comp s
  let W := (projectFirst programBits LNB).comp a
  let lens := (projectSecond programBits LNB).comp a
  let cursor := (projectSecond trackFixedB (trackedScanB P)).comp s
  a.fanout (trackedTickP W lens cursor)

theorem trackFoldTickP_run (s : TrackedScan P) (t : DTok P) :
    trackFoldTickP.run ((trackFixed Cat ws, s), t) = (trackFixed Cat ws, trackedTick Cat ws s) := by
  rw [trackFoldTickP, Program.fanout_run, trackedTickP_run Cat ws _ _ _ _ rfl rfl]
  rfl

def trackFoldP : Program (TrackState P × List (DTok P)) (TrackState P)
    (prodBitEncoding (trackStateB P) (dtoksBits P)) (trackStateB P) :=
  boundedFold (trackStateB P) (dtokBits P) trackFoldTickP (([], []), ([], [], 0), [], 0) 2000001026 4

private theorem track_fold_iterate (ts : List (DTok P)) (s : TrackedScan P) :
    ts.foldl (fun y t => trackFoldTickP.run (y, t)) (trackFixed Cat ws, s) =
      (trackFixed Cat ws, (trackedTick Cat ws)^[ts.length] s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, trackFoldTickP_run, ih, List.length_cons, Function.iterate_succ_apply]

/-- The bounded program recovers both the cup scan and its insertion trace. -/
theorem trackFoldP_run :
    trackFoldP.run ((trackFixed Cat ws, trackStart (Disc.stoks Cat ws d) n), Disc.stoks Cat ws d) =
      (trackFixed Cat ws, (trackedTick Cat ws)^[(Disc.stoks Cat ws d).length]
        (trackStart (Disc.stoks Cat ws d) n)) := by
  rw [trackFoldP, boundedFold_run]
  · exact track_fold_iterate Cat ws _ _
  intro l r he
  unfold stateAfter
  rw [track_fold_iterate]
  exact track_state_bound Cat ws d n l.length (by rw [he, List.length_append]; omega)


end SymPlGH.Paper.Section14Record
