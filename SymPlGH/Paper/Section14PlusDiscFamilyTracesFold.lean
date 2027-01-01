module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupsCode
public import SymPlGH.Paper.Section14PlusDiscFamilyTrack
public import SymPlGH.Paper.Section14PlusDiscFamilyTrackDiscLen
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! Print one trace per cup, carrying the symbolic insertion state between consecutive cups. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)
open SymPlGH.Paper.Section14Composite

abbrev TracesState (P : PlusData) := CupsState P × List CupTrace

abbrev tracesStateB (P : PlusData) : BitEncoding (TracesState P) :=
  prodBitEncoding (cupsStateB P) (listBitEncoding cupTraceB)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The token count before each insertion is bounded linearly by the initial
count and the number of insertions. Charge that many steps to each trace. -/
theorem sCupTraces_size (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) :
    (listBitEncoding cupTraceB).size (sCupTraces Cat ws d n Xs) ≤
      2 + Xs.length * (2 * (1024 * ((Disc.stoks Cat ws d).length + 5 * Xs.length + 1) + 1)) := by
  induction Xs generalizing d n with
  | nil => simp only [sCupTraces, lsize_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, le_refl]
  | cons X Xs ih =>
    have hcount := sInsertCup_count Cat ws d n X
    have hfirst := sInsTrace_size Cat ws d n
    have hnext := (ih (sInsertCup Cat ws d n X) (n + sWLen Cat ws X)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left Xs.length
        (show _ ≤ 2 * (1024 * ((Disc.stoks Cat ws d).length + 5 * (Xs.length + 1) + 1) + 1)
          from by omega)) 2)
    rw [sCupTraces, listBitEncoding_size_cons', List.length_cons, Nat.succ_mul Xs.length _]
    omega

variable (tick : Program (TracesState P × List SItem) (TracesState P)
    (prodBitEncoding (tracesStateB P) swBits) (tracesStateB P))

/-- The state contains the tokens and the traces emitted so far. -/
def tracesFoldP : Program (TracesState P × List (List SItem)) (TracesState P)
    (prodBitEncoding (tracesStateB P) (listBitEncoding swBits)) (tracesStateB P) :=
  boundedFold (tracesStateB P) swBits tick (([], [], 0, []), []) 200000 4

private theorem tracesState_prefix (d : SDisc P) (n : ℕ) (ys zs : List (List SItem)) :
    (tracesStateB P).size (cupsState Cat ws (sInsertCups Cat ws d n ys)
      (n + (ys.map (sWLen Cat ws)).sum), sCupTraces Cat ws d n ys) ≤
    200000 * ((prodBitEncoding (tracesStateB P) (listBitEncoding swBits)).size
      ((cupsState Cat ws d n, []), ys ++ zs) + 1)^4 := by
  let B := (prodBitEncoding (tracesStateB P) (listBitEncoding swBits)).size
    ((cupsState Cat ws d n, []), ys ++ zs)
  have h0 : programBits.size (Cat.plusProgram ws) ≤ B ∧
      LNB.size (wordLens (Cat.plusProgram ws)) ≤ B ∧ NB.size n ≤ B ∧
      (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B ∧
      (listBitEncoding swBits).size (ys ++ zs) ≤ B := by
    simp only [B, cupsState, cupsStateB, tracesStateB, prodBitEncoding_size]
    omega
  obtain ⟨hw, hl, hn, hd, hx⟩ := h0
  have hy := (listBitEncoding_size_append_le swBits ys zs).trans hx
  have ht := sInsertCups_size_tight Cat ws d n ys B hw hl hd hy
  have hu := sum_sWLen_cash_le Cat ws ys
  have hsum := cup_nb_add_max n (ys.map (sWLen Cat ws)).sum
  have htn := (length_le_listBitEncodingSize (dtokBits P) _).trans hd
  have hyn := (length_le_listBitEncodingSize swBits _).trans hy
  have hs : (listBitEncoding cupTraceB).size (sCupTraces Cat ws d n ys) ≤ 20000 * (B + 1)^2 := by
    refine (sCupTraces_size Cat ws d n ys).trans ?_
    refine (Nat.add_le_add_left (Nat.mul_le_mul hyn
      (show _ ≤ 2 * (1024 * (B + 5 * B + 1) + 1) from by omega)) 2).trans ?_
    ring_nf
    omega
  have hpow := Nat.le_self_pow (n := 4) (by decide) (B + 1)
  have hsq : (B + 1)^2 ≤ (B + 1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change _ ≤ 200000 * (B + 1)^4
  simp only [tracesStateB, cupsState, cupsStateB, prodBitEncoding_size]
  omega

/-- A trace is read at the gap before inserting the next block. -/
theorem tracesFoldP_run
    (htick : ∀ (d : SDisc P) (n : ℕ) (acc : List CupTrace) (X : List SItem),
      tick.run ((cupsState Cat ws d n, acc), X) =
        (cupsState Cat ws (sInsertCup Cat ws d n X) (n + sWLen Cat ws X),
          acc ++ [sInsTrace Cat ws d n]))
    (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) :
    (tracesFoldP tick).run ((cupsState Cat ws d n, []), Xs) =
      (cupsState Cat ws (sInsertCups Cat ws d n Xs) (n + (Xs.map (sWLen Cat ws)).sum),
        sCupTraces Cat ws d n Xs) := by
  have hfold (l : List (List SItem)) (a : SDisc P) (k : ℕ) (acc : List CupTrace) :
      l.foldl (fun s X => tick.run (s, X)) (cupsState Cat ws a k, acc) =
        (cupsState Cat ws (sInsertCups Cat ws a k l) (k + (l.map (sWLen Cat ws)).sum),
          acc ++ sCupTraces Cat ws a k l) := by
    induction l generalizing a k acc with
    | nil => simp only [List.foldl_nil, sInsertCups, sCupTraces, List.append_nil,
        List.map_nil, List.sum_nil, Nat.add_zero]
    | cons X l ih =>
      rw [List.foldl_cons, htick, ih, sInsertCups, sCupTraces, List.map_cons, List.sum_cons,
        Nat.add_assoc, List.append_assoc, List.singleton_append]
  rw [tracesFoldP, boundedFold_run]
  · rw [hfold, List.nil_append]
  intro ys zs he
  unfold stateAfter
  rw [hfold, List.nil_append, he]
  exact tracesState_prefix Cat ws d n ys zs

end SymPlGH.Paper.Section14Record
