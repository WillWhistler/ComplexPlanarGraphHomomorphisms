module

public import SymPlGH.Paper.Section14PlusDiscFamilyROff
public import SymPlGH.Even.Direct.LiftSelTypedProg

/-! Permutations of a symbolic string and its dual, read from the table of oriented words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram
  entProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Read a single port from the oriented permutation table. Taking the dual
exchanges the two columns independently of the orientation of the port. -/
def rOffPortP (H : Type) [Group H] [Fintype H] (dual : Bool) :
    Program (SItem × List (H × H)) H (prodBitEncoding PB (liftTableBits H)) (finTypeBits H) :=
  let q := projectFirst PB (liftTableBits H)
  let tab := projectSecond PB (liftTableBits H)
  let pair := getDP ((projectFirst NB BB).comp q) tab (1, 1)
  let b := (projectSecond NB BB).comp q
  let fwd := (projectFirst (liftBits H) (liftBits H)).comp pair
  let rev := (projectSecond (liftBits H) (liftBits H)).comp pair
  if dual then ifProgram b fwd rev else ifProgram b rev fwd

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
    (T : LiftedLetters RT R.letters H) (X : CompressedExpansion R.signature)

theorem rOffPortP_run (dual : Bool) (ws : WordProgram) (q : SItem) :
    (rOffPortP H dual).run (q, wordPermTable T X ws) =
      if dual then dualPortPerm T X ws q else portWordPerm T X ws q := by
  cases dual <;> simp only [rOffPortP, Bool.false_eq_true, ↓reduceIte, ifProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, getDP_run, portWordPerm_table, dualPortPerm_table]

omit [Fintype H] in
private theorem rOff_perm_direct (ws : WordProgram) (w : List SItem) :
    listPerm (w.map (portWordPerm T X ws)) = wordPerm T.σ ((w.flatMap (portWordAt ws)).map X.letterOf) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [List.map_cons, listPerm, ih, List.flatMap_cons, List.map_append, wordPerm_append]
    rfl

omit [Fintype H] in
private theorem rOff_perm_dual (ws : WordProgram) (w : List SItem) :
    listPerm (w.map (dualPortPerm T X ws)).reverse =
      wordPerm T.σ ((WordNode.dualWord (w.flatMap (portWordAt ws))).map X.letterOf) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    have hdual (U V : Word) : WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := by
      simp [WordNode.dualWord]
    rw [List.map_cons, List.reverse_cons, listPerm_append, listPerm, listPerm, one_mul, ih, List.flatMap_cons,
      hdual, List.map_append, wordPerm_append]
    rfl

variable (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- Use the opposite column and reverse the list of factors for a dual string. -/
def rOffPermP (dual : Bool) : Program (WordProgram × List SItem) H
    (prodBitEncoding programBits (listBitEncoding PB)) (finTypeBits H) :=
  let ws := projectFirst programBits (listBitEncoding PB)
  let ports := projectSecond programBits (listBitEncoding PB)
  let tab := (wordPermTableProgram T X letterP letter_run).comp ws
  let factors := mapWithProgram ports ((rOffPortP H dual).comp ((entProgram PB).fanout (inProgram tab)))
  permFoldProgram.comp ((constant _ (liftBits H) 1).fanout (if dual then revProgram factors else factors))

theorem rOffPermP_run (dual : Bool) (ws : WordProgram) (w : List SItem) :
    (rOffPermP T X letterP letter_run dual).run (ws, w) =
      wordPerm T.σ ((if dual then WordNode.dualWord (w.flatMap (portWordAt ws))
        else w.flatMap (portWordAt ws)).map X.letterOf) := by
  cases dual <;>
    simp only [rOffPermP, Bool.false_eq_true, ↓reduceIte, Program.comp_run, Program.fanout_run,
      constant_run, revProgram_run, mapWithProgram_run, projectSecond_run, projectFirst_run, entProgram_run,
      inProgram_run, wordPermTableProgram_run, rOffPortP_run, permFoldProgram_run, mul_one]
  · exact rOff_perm_direct T X ws w
  · exact rOff_perm_dual T X ws w


end SymPlGH.Paper.Section14Record
