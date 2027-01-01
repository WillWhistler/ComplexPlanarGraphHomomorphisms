module

public import SymPlGH.Paper.Section14PlusDiscFamilyTracesFold
public import SymPlGH.Paper.Section14PlusDiscFamilyTraceCode

/-! A program for the sequence of position traces of nested cups. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (ts : Program I (List (DTok P)) eI (dtoksBits P)) (n : Program I ℕ eI NB)
    (Xs : Program I (List (List SItem)) eI (listBitEncoding swBits))

/-- Read the trace before modifying the disc, then retain the new disc and gap. -/
def tracesTickP : Program (TracesState P × List SItem) (TracesState P)
    (prodBitEncoding (tracesStateB P) swBits) (tracesStateB P) :=
  let st := projectFirst (tracesStateB P) swBits
  let X := projectSecond (tracesStateB P) swBits
  let s := (projectFirst (cupsStateB P) (listBitEncoding cupTraceB)).comp st
  let acc := (projectSecond (cupsStateB P) (listBitEncoding cupTraceB)).comp st
  let w := (projectFirst programBits _).comp s
  let l := (projectSecond programBits _).comp s
  let ls := (projectFirst LNB _).comp l
  let m := (projectFirst NB _).comp ((projectSecond LNB _).comp l)
  let t := cupsTokensP.comp s
  (cupsTickP.comp (s.fanout X)).fanout (appP acc (singleProgram (sInsTraceP w ls t m)))

theorem tracesTickP_run (d : SDisc P) (m : ℕ) (acc : List CupTrace) (X : List SItem) :
    (tracesTickP (P := P)).run ((cupsState Cat ws d m, acc), X) =
      (cupsState Cat ws (sInsertCup Cat ws d m X) (m + sWLen Cat ws X),
        acc ++ [sInsTrace Cat ws d m]) := by
  rw [tracesTickP, Program.fanout_run, appP_run, singleProgram_run,
    sInsTraceP_run Cat ws _ _ _ _ _ d rfl rfl rfl]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    cupsTickP_run]
  rfl

/-- All traces in insertion order, by one fold through the cup blocks. -/
def sCupTracesP : Program I (List CupTrace) eI (listBitEncoding cupTraceB) :=
  let initial := (W.fanout (lens.fanout (n.fanout ts))).fanout (constant _ (listBitEncoding cupTraceB) [])
  (projectSecond (cupsStateB P) (listBitEncoding cupTraceB)).comp
    ((tracesFoldP tracesTickP).comp (initial.fanout Xs))

theorem sCupTracesP_run (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sCupTracesP W lens ts n Xs).run x = sCupTraces Cat ws d (n.run x) (Xs.run x) := by
  simp only [sCupTracesP, Program.comp_run, Program.fanout_run, constant_run, projectSecond_run,
    hw, hl, ht]
  change ((tracesFoldP tracesTickP).run ((cupsState Cat ws d (n.run x), []), Xs.run x)).2 = _
  rw [tracesFoldP_run Cat ws tracesTickP (tracesTickP_run Cat ws)]

end SymPlGH.Paper.Section14Record
