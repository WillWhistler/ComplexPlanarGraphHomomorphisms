module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupsFold
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg
public import SymPlGH.Paper.Section14PlusDiscFamilyCupCode

/-! Insert a list of nested cups, moving the gap by each spelled length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (Cat : PlusCatalogue P) (ws : WordProgram)
    (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (ts : Program I (List (DTok P)) eI (dtoksBits P)) (n : Program I ℕ eI NB)
    (Xs : Program I (List (List SItem)) eI (listBitEncoding swBits))

/-- Project the tokens of the final state. -/
def cupsTokensP : Program (CupsState P) (List (DTok P)) (cupsStateB P) (dtoksBits P) :=
  (projectSecond NB (dtoksBits P)).comp
    ((projectSecond LNB _).comp (projectSecond programBits _))

theorem cupsTokensP_run (d : SDisc P) (m : ℕ) :
    (cupsTokensP (P := P)).run (cupsState Cat ws d m) = Disc.stoks Cat ws d := rfl

/-- Insert one string at the current gap and advance by the width of that string. -/
def cupsTickP : Program (CupsState P × List SItem) (CupsState P)
    (prodBitEncoding (cupsStateB P) swBits) (cupsStateB P) :=
  let s := projectFirst (cupsStateB P) swBits
  let X := projectSecond (cupsStateB P) swBits
  let w := (projectFirst programBits _).comp s
  let l := (projectSecond programBits _).comp s
  let ls := (projectFirst LNB _).comp l
  let m := (projectFirst NB _).comp ((projectSecond LNB _).comp l)
  let t := cupsTokensP.comp s
  w.fanout (ls.fanout ((addP m (sWLenP ls X)).fanout (sInsertCupP w ls t m X)))

theorem cupsTickP_run (d : SDisc P) (m : ℕ) (X : List SItem) :
    (cupsTickP (P := P)).run (cupsState Cat ws d m, X) =
      cupsState Cat ws (sInsertCup Cat ws d m X) (m + sWLen Cat ws X) := by
  rw [cupsTickP, Program.fanout_run, Program.fanout_run, Program.fanout_run, addP_run,
    sInsertCupP_run Cat ws _ _ _ _ _ _ d rfl rfl rfl, sWLenP_run (Cat := Cat) ws _ _ _ rfl]
  rfl

/-- The program reads only the symbolic tokens, gap and strings, together with
the expanded program and its table of lengths. -/
def sInsertCupsP : Program I (List (DTok P)) eI (dtoksBits P) :=
  cupsTokensP.comp ((cupsFoldP cupsTickP).comp
    ((W.fanout (lens.fanout (n.fanout ts))).fanout Xs))

theorem sInsertCupsP_run (x : I) (d : SDisc P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Disc.stoks Cat ws d) :
    (sInsertCupsP W lens ts n Xs).run x =
      Disc.stoks Cat ws (sInsertCups Cat ws d (n.run x) (Xs.run x)) := by
  simp only [sInsertCupsP, Program.comp_run, Program.fanout_run, hw, hl, ht]
  change cupsTokensP.run ((cupsFoldP cupsTickP).run (cupsState Cat ws d (n.run x), Xs.run x)) = _
  rw [cupsFoldP_run Cat ws cupsTickP (cupsTickP_run Cat ws), cupsTokensP_run]

end SymPlGH.Paper.Section14Record
