module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg
public import SymPlGH.Paper.Section14PlusDiscFamilySplitProgram

/-!
# Inserting a symbolic cup into an identity port

The first token identifies an identity and carries its symbolic string.
The length table splits that string at the insertion point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (Cat : PlusCatalogue P) (ws : WordProgram)
  (W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (ts : Program I (List (DTok P)) eI (dtoksBits P)) (n : Program I ℕ eI NB)
  (X : Program I (List SItem) eI swBits)

/-- The target of a symbolic cup is its string followed by its dual. -/
def sCupStrP : Program I (List SItem) eI swBits := appP X (dualPortsP X)

theorem sCupStrP_run (x : I) : (sCupStrP X).run x = X.run x ++ sDualW (X.run x) := by
  rw [sCupStrP, appP_run, dualPortsP_run]
  rfl

/-- Print the cup as a symbolic bend with an empty source. -/
def sCupPieceP : Program I (SPiece P) eI (spieceBits P) :=
  spieceP .bend (constant _ _ none) (constant _ swBits []) (sCupStrP X)

theorem sCupPieceP_run (x : I) :
    (sCupPieceP (P := P) X).run x = sCupPiece (X.run x) := by
  rw [sCupPieceP, spieceP_run, constant_run, constant_run, sCupStrP_run]
  rfl

/-- Test the identity tag, then print the tensor of the initial identity,
the inserted cup and the remaining identity. -/
def sPortCupP : Program I (Option (List (DTok P))) eI (optionBitEncoding (dtoksBits P)) :=
  let first := getDP (constant eI NB 0) ts (0, [], none, [], 0)
  let tag := (projectFirst NB _).comp first
  let strs := (projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp first)
  let w := getDP (constant eI NB 0) strs []
  let parts := sSplitP W lens w n
  let left := (projectFirst swBits swBits).comp parts
  let right := (projectSecond swBits swBits).comp parts
  let out := tensToksP (identToksP left) (tensToksP (atomToksP (sCupPieceP (P := P) X)) (identToksP right))
  ifProgram (isNatProgram tag 10) ((optionSome (dtoksBits P)).comp out)
    (constant eI (optionBitEncoding (dtoksBits P)) none)

theorem sPortCupP_run (x : I) (t : STerm P) (hw : W.run x = Cat.plusProgram ws)
    (hl : lens.run x = wordLens (Cat.plusProgram ws)) (ht : ts.run x = Term.stoks t) :
    (sPortCupP W lens ts n X).run x = (sPortCup Cat ws t (n.run x) (X.run x)).map (Term.stoks (P := P)) := by
  have hlen : lens.run x = wordLens (W.run x) := by rw [hw, hl]
  simp only [sPortCupP, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, getDP_run, constant_run, ht, optionSome_run, tensToksP_run, identToksP_run,
    atomToksP_run, sCupPieceP_run, sSplitP_run W lens _ n x hlen, hw]
  cases t <;> simp [sPortCup, Term.stoks, sTakeW, sDropW, sKinds]

end SymPlGH.Paper.Section14Record
