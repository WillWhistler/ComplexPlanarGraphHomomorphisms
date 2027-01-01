module

public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute
public import SymPlGH.Even.Direct.Even.EvenRouteCircleCuts
public import SymPlGH.Even.Direct.Compile.CompileProgramCircleCuts
public import SymPlGH.Evaluation.Odd.Record.ReaderCountBound

/-!
# The variables of the text of the even record route, with their labels and slot images

See Lemmas 14.34, 14.36 and 13.27, and Theorem 12.10. For a record datum and the compressed expression of every state:

* the labels (`textLabelCount`, `textLabelCode`): the codes of the slot permutations, followed by room for every reader
  slot (`readerCount_le_textLabelCount`);
* the blocks of the labels on code legs (`frameKinds`), with the kinds of `Expr.kindIdx`; on the slot legs
  (`slotCodeLegs`, `RecordCodeLegs.ofSlots`) a slot permutation is read on one leg per slot, valued in its slot image, a
  reader slot on one leg;
* the variables of the text of a state (`textArityAt`, `textSelectAt`) among the labels of its closed expansion
  (`termAt`), their kinds (`kindOfAt`), and the program listing them from the tokens of the compressed expression
  (`kindProgramAt`, `kindProgramAt_run` on a closed expansion);
* the support condition (`supportAt`): at a tuple where the record on the variables of the text is nonzero, every
  label is the block of slot images of the kind of its variable.

`routeTextArity`, `routeSelect`, `routeKindOf`, `routeKindProgram` are these for the even record route: the
compressed expression of the route (`compressReplay` over the drawing), its compiled expression `routeTerminal`,
and the states of the replay. `routeTextArityC`, `routeSelectC`, `routeKindOfC`, `routeKindProgramC` are these for the
route with the readers at the cuts of its circles (Lemma 14.34): the compressed expression `routeCC` over the
words `routeWordsC` of the drawing with the cuts, its compiled expression `routeTerminalC`, and the program of the
kinds from a program of the cuts (`routeKindProgramC_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ## Labels and slot images of a record datum -/

/-- The number of labels: the codes of the slot permutations, then room for every reader slot. -/
def textLabelCount : ℕ := Fintype.card R.Perms + R.slotWidth + 1

/-- There is a text label. -/
theorem textLabelCount_pos : 0 < textLabelCount R := by
  unfold textLabelCount; omega

/-- **The code of a slot permutation among the labels.** -/
def textLabelCode : R.Perms ↪ Fin (textLabelCount R) :=
  (Fintype.equivFin R.Perms).toEmbedding.trans (Fin.castLEEmb (by unfold textLabelCount; omega))

/-- The readers of a letter are at most the number of text labels. -/
theorem readerCount_le_textLabelCount (a : Fin R.letters) : R.readerCount a ≤ textLabelCount R :=
  R.readerCount_le_of_code (textLabelCode R) a

/-- **The blocks of the labels on code legs** (Lemma 13.27, Theorem 12.10): the kinds of `Expr.kindIdx`, a
slot permutation read on its block of legs, a reader slot on the legs of its letter. -/
def frameKinds (laws : R.Laws) {q : ℕ} (CL : RecordCodeLegs R laws q) (hq : 0 < q) :
    RecordLegKinds R laws (textLabelCode R) :=
  CL.legKinds (textLabelCode R) (readerCount_le_textLabelCount R) hq

/-! ## The variables of the text of the states -/

variable {R} (X : CompressedExpansion R.signature) (wsOf : MacroState → WordProgram)
  (cOf : MacroState → CExpr R.signature)

/-- The closed expansion of the compressed expression of a state. -/
def termAt (p : MacroState) : OExpr R.signature [] [] := closedOf (CExpr.expandVars X (wsOf p) (cOf p))

/-- **The number of variables of the text of a state.** -/
def textArityAt (p : MacroState) : ℕ := (CExpr.textVars X (wsOf p) (cOf p)).length

/-- **The variables of the text of a state among the labels of its closed expansion.** -/
def textSelectAt (p : MacroState) :
    Fin (textArityAt X wsOf cOf p) ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity (termAt X wsOf cOf p)) :=
  CExpr.textSelect X (wsOf p) (cOf p)

variable (laws : R.Laws)

/-! ## The even record route -/

namespace EvenDatumCore

open SymPlGH.Record.Direct.CompileProg

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L' : ExactFieldPresentation} [StarRing L'.K]
  (f : ℂ → L'.K) (conj : L'.K →+* L'.K) (T : ReplayTable L'.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature)

/-- The compressed expression of a state of the route. -/
abbrev routeC (p : MacroState) : CExpr (C.datum f conj).signature :=
  compressReplay (C.routeExpansion f conj rail table) NT T drawingProg drawingAddr drawingRa p

/-! ### The text of the route with the readers at the cuts of its circles -/

variable (cutsOf : MacroState → List (ℕ × ℕ))

/-- **The words of a state of the route with the cuts of its circles** (Lemma 14.34): the word program of the drawing,
followed by the pieces of the cuts of the state. -/
abbrev routeWordsC (p : MacroState) : WordProgram :=
  compressWords (drawingProgCut fun _ => cutsOf p) drawingAddr p

/-- **The compressed expression of a state of the route with the readers at the cuts of its circles** (Lemma 14.34). -/
abbrev routeCC (p : MacroState) : CExpr (C.datum f conj).signature :=
  compressReplayC (C.routeExpansion f conj rail table) NT T (drawingProgCut fun _ => cutsOf p) drawingAddr drawingRa
    (routeCutCap (fun _ => cutsOf p) (C.routeExpansion f conj rail table)) p

/-- **The compiled expression of a state of the route with the readers at the cuts** (Lemma 14.34). -/
def routeTerminalC (p : MacroState) : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature [] [] :=
  termAt (C.routeExpansion f conj rail table) (routeWordsC cutsOf) (C.routeCC f conj T rail table NT cutsOf) p

/-- **The number of variables of the text of a state of the route with the readers at the cuts.** -/
def routeTextArityC (p : MacroState) : ℕ :=
  textArityAt (C.routeExpansion f conj rail table) (routeWordsC cutsOf) (C.routeCC f conj T rail table NT cutsOf) p

/-- **The variables of the text among the labels of the compiled expression of the route with the readers at the
cuts.** -/
def routeSelectC (p : MacroState) :
    Fin (C.routeTextArityC f conj T rail table NT cutsOf p) ↪
      Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity (C.routeTerminalC f conj T rail table NT cutsOf p)) :=
  textSelectAt (C.routeExpansion f conj rail table) (routeWordsC cutsOf) (C.routeCC f conj T rail table NT cutsOf) p

end EvenDatumCore

end SymPlGH.Record.Direct
