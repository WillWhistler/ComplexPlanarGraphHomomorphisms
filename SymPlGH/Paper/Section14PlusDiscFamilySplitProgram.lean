module

public import SymPlGH.Paper.Section14PlusDiscFamilySplitRun
public import SymPlGH.Paper.Section14PlusDiscFamilySplitTick
public import SymPlGH.Paper.Section14PlusDiscFamilySplitSize

/-! Computing both halves of a symbolic string at a cut in binary coordinates. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

def splitPortFoldP : Program (SplitCursor × List (WordProgram × List ℕ)) SplitCursor
    (prodBitEncoding splitCursorB (listBitEncoding splitSourceB)) splitCursorB :=
  linFold splitCursorB splitSourceB splitTickP 8 24 (by
    rintro s ⟨W,lens⟩
    rw [splitTickP_run]
    exact splitTick_size s W lens)

theorem splitPortFoldP_run (s : SplitCursor) (W : WordProgram) (lens : List ℕ) (f : ℕ) :
    splitPortFoldP.run (s, List.replicate f (W,lens)) = (splitTick W lens)^[f] s := by
  rw [splitPortFoldP, linFold_run]
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    rw [List.replicate_succ, List.foldl_cons, splitTickP_run, ih, Function.iterate_succ_apply]

variable {I : Type} {eI : BitEncoding I} (W : Program I WordProgram eI programBits)
    (lens : Program I (List ℕ) eI LNB) (w : Program I (List (ℕ × Bool)) eI RB) (n : Program I ℕ eI NB)

/-- Clock the split by the input list once and the word program twice. -/
def sSplitP : Program I (List (ℕ × Bool) × List (ℕ × Bool)) eI (prodBitEncoding RB RB) :=
  let src := W.fanout lens
  let whole := mapWithProgram w (inProgram src)
  let part := mapWithProgram W (inProgram src)
  let init := n.fanout (w.fanout (constant _ RB []))
  let st := splitPortFoldP.comp (init.fanout (appP whole (appP part part)))
  let pair := (projectSecond NB (prodBitEncoding RB RB)).comp st
  ((projectSecond RB RB).comp pair).fanout ((projectFirst RB RB).comp pair)

theorem sSplitP_run (x : I) (hl : lens.run x = wordLens (W.run x)) :
    (sSplitP W lens w n).run x = sSplit (W.run x) (w.run x) (n.run x) := by
  simp only [sSplitP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    mapWithProgram_run, inProgram_run, appP_run, constant_run, hl, List.map_const',
    ← List.replicate_add, splitPortFoldP_run]
  have h := splitTick_sSplit (W.run x) (w.run x) (n.run x)
  rw [two_mul] at h
  exact h

end SymPlGH.Paper.Section14Record
