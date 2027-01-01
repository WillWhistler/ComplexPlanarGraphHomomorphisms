module

public import SymPlGH.Even.Direct.Route.RouteReps
public import SymPlGH.Even.Direct.Replay.ReplayTransportStart
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# The node tables of the route as programs

Lemma 14.34 (every strand has a start with a variable of the text), Lemma 14.24
(the current arguments of a transport are two bounded ends with their own positions), Lemma 14.37
(the physical rails are not reader-line letters).

Over the route, the first output of a transport (its new current) and of a chart (the current of the chart) start
strands read by variables of the text; no other output of a table does (`routeFreshFlags`). The labels whose first
output is read form a fixed finite list (`routeHeadLabels`), so the flags of the route are a program
(`routeFlagsProgram`), and the node tables of the route are programs (`routeNodeTablePrograms`), with the datum letter
of a letter read by `nameLetterProgram`.

A transport reads its old current, the last piece of its source (`routeInFlags`), and these flags are a program
(`routeInFlagsProgram`). The readers of the read inputs of a table are the readers of the fresh outputs with its source
and its target exchanged, over the flags of the inputs (`NodeTables.inAsFresh`, `inReadOf_eq_swap`), when the table
reads a fresh output; so their tokens are a program (`inTokensProgram`), and node tables given as programs keep being
programs with flags of the inputs of their own (`NodeTablePrograms.withInFlags`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K]

/-- **The labels whose first output starts a strand read by the text**: the transport label and the charts whose first
output has no source. -/
def routeHeadLabels (T : ReplayTable L.K) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) : List ℕ :=
  transportLabel :: (T.charts false ++ T.charts true).filter fun l => (tableSrcAt transportLabel coreOf l 0 1 0).isNone

/-- The head-fresh labels of the route are its head labels. -/
theorem headFresh_route (T : ReplayTable L.K) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l : ℕ) :
    headFresh transportLabel coreOf (routeChartL T) l = decide (l ∈ routeHeadLabels T transportLabel coreOf) := by
  by_cases ht : l = transportLabel
  · subst ht
    unfold headFresh lineOut routeChartL routeHeadLabels
    simp [tableSrcAt]
  · have hm : l ∈ routeHeadLabels T transportLabel coreOf ↔
        (l ∈ T.charts false ∨ l ∈ T.charts true) ∧ (tableSrcAt transportLabel coreOf l 0 1 0).isNone = true := by
      simp only [routeHeadLabels, List.mem_cons, ht, false_or, List.mem_filter, List.mem_append]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hm]
    unfold headFresh lineOut routeChartL
    cases (tableSrcAt transportLabel coreOf l 0 1 0).isNone <;> simp [ht]

/-- One flag of the route: the first output, at a label whose first output is read. -/
def routeFlagEntry : Program ((ℕ × ℕ) × Bool) Bool (prodBitEncoding (prodBitEncoding NB NB) BB) BB :=
  let I := prodBitEncoding (prodBitEncoding NB NB) BB
  andP (equal.comp (((projectFirst NB NB).comp (projectFirst _ _)).fanout (constant I NB 0))) (projectSecond _ BB)

/-- Running the program `routeFlagEntry` on `((j, x), b)` returns `(decide (j = 0) && b)`. -/
theorem routeFlagEntry_run (j x : ℕ) (b : Bool) : routeFlagEntry.run ((j, x), b) = (decide (j = 0) && b) := by
  simp [routeFlagEntry, andP_run, equal_run, projectFirst_run, projectSecond_run, constant_run]

/-- **The flags of the route as a program**, input `(l, (source pieces, target pieces))`. -/
def routeFlagsProgram (T : ReplayTable L.K) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) :
    Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB) :=
  let I := flagsInB
  let l : Program _ ℕ I NB := projectFirst NB _
  let ts : Program _ (List ℕ) I LNB := (projectSecond LNB LNB).comp (projectSecond NB _)
  let hf : Program _ Bool I BB := memConst l (routeHeadLabels T transportLabel coreOf)
  (mapFramedList routeFlagEntry).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) BB).comp
    (((enumerateFramedList NB).comp ts).fanout hf))

/-- Running the program `routeFlagsProgram T transportLabel coreOf` on `(l, (ss, ts))` returns
`routeFreshFlags transportLabel coreOf (routeChartL T) l ss.length ts.length`. -/
theorem routeFlagsProgram_run (T : ReplayTable L.K) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l : ℕ)
    (ss ts : List ℕ) :
    (routeFlagsProgram T transportLabel coreOf).run (l, (ss, ts)) =
      routeFreshFlags transportLabel coreOf (routeChartL T) l ss.length ts.length := by
  rw [routeFreshFlags_eq, headFresh_route]
  simp only [routeFlagsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run, memConst_run]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [routeFlagEntry_run]
  congr

/-- One input flag of the route: the input piece `j` of `n` pieces is the last one, at a transport. -/
def routeInFlagEntry :
    Program ((ℕ × ℕ) × (ℕ × Bool)) Bool (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB BB)) BB :=
  andP (equal.comp ((successor.comp ((projectFirst NB NB).comp (projectFirst _ _))).fanout
    ((projectFirst NB BB).comp (projectSecond _ _)))) ((projectSecond NB BB).comp (projectSecond _ _))

/-- Running the program `routeInFlagEntry` on `((j, x), (len, b))` returns `(decide (j + 1 = len) &&
b)`. -/
theorem routeInFlagEntry_run (j x len : ℕ) (b : Bool) :
    routeInFlagEntry.run ((j, x), (len, b)) = (decide (j + 1 = len) && b) := by
  simp [routeInFlagEntry, andP_run, equal_run, successor_run, projectFirst_run, projectSecond_run]

/-- **The flags of the inputs of the route as a program** (Lemma 14.24), input `(l, (pieces of the target, pieces of the
source))`: one flag per piece of the source, the last one at the transport label (`routeInFlags`). -/
def routeInFlagsProgram (transportLabel : ℕ) :
    Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB) :=
  let I := flagsInB
  let l : Program _ ℕ I NB := projectFirst NB _
  let ts : Program _ (List ℕ) I LNB := (projectSecond LNB LNB).comp (projectSecond NB _)
  (mapFramedList routeInFlagEntry).comp
    ((attachRetainedToFramedList (prodBitEncoding NB NB) (prodBitEncoding NB BB)).comp
    (((enumerateFramedList NB).comp ts).fanout (((lengthFramedList NB).comp ts).fanout (memConst l [transportLabel]))))

/-- Running the input flags program returns the input flags of the route. -/
theorem routeInFlagsProgram_run (transportLabel l : ℕ) (ss ts : List ℕ) :
    (routeInFlagsProgram transportLabel).run (l, (ss, ts)) =
      (List.range ts.length).map fun j => (routeInFlags transportLabel l ts.length ss.length).getD j false := by
  simp only [routeInFlagsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run, lengthFramedList_run, memConst_run,
    List.mem_singleton]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < ts.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range, routeInFlagEntry_run]
  by_cases hl : l = transportLabel
  · simp [hl, routeInFlags, List.getD_eq_getElem?_getD, List.getElem?_range hi, Bool.and_comm]
  · simp [hl, routeInFlags]

section InTokens

variable {n : ℕ} {S : CouponSignature n}

/-- **The node tables reading the inputs as fresh outputs**: the flags of the inputs, one per piece, with the numbers
of pieces of the source and of the target exchanged, as the flags of the fresh outputs. -/
def NodeTables.inAsFresh (NT : NodeTables S) : NodeTables S :=
  { NT with freshFlags := fun l ns nt => (List.range nt).map fun j => (NT.inFlags l nt ns).getD j false }

/-- **The readers of the read inputs are the readers of the fresh outputs with the source and the target exchanged**,
when the table reads a fresh output. -/
theorem inReadOf_eq_swap (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    inReadOf NT ws l s t =
      match freshReadOf NT ws l s t with
      | none => none
      | some _ => freshReadOf NT.inAsFresh ws l t s := by
  unfold inReadOf
  cases freshReadOf NT ws l s t with
  | none => rfl
  | some _ =>
      unfold freshReadOf pieceFlags pieceInFlags NodeTables.inAsFresh
      rfl

/-- **The tokens of the readers of the read inputs of a table**, input `(ws, (l, (s, t)))`: none when the table reads
no fresh output, else the program of the fresh readers on `(ws, (l, (t, s)))` over the flags `flagsP` of the inputs. -/
def inTokensProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (flagsP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (freshP : Program (WordProgram × (ℕ × (ℕ × ℕ))) (Option (List CToken)) FreshInB (optionBitEncoding TB)) :
    Program (WordProgram × (ℕ × (ℕ × ℕ))) (Option (List CToken)) FreshInB (optionBitEncoding TB) :=
  let I := FreshInB
  let ws : Program _ WordProgram I WPB := projectFirst _ _
  let l : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let s : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  ifProgram ((optionIsSome TB).comp freshP) ((freshTokensProgram b letterP flagsP).comp (ws.fanout (l.fanout (t.fanout s))))
    (constant I _ none)

/-- **The program of the readers of the read inputs computes their tokens**, given the program of the fresh readers,
the letters, and the flags of the inputs, one per piece with the numbers of pieces exchanged, as programs. -/
theorem inTokensProgram_run {b : ℕ} (hb : 1 ≤ b) (NT : NodeTables S) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (NT.readLetter x).val)
    (flagsP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (flags_run : ∀ l ss ts, flagsP.run (l, (ss, ts)) =
      (List.range ts.length).map fun j => (NT.inFlags l ts.length ss.length).getD j false)
    (freshP : Program (WordProgram × (ℕ × (ℕ × ℕ))) (Option (List CToken)) FreshInB (optionBitEncoding TB))
    (fresh_run : ∀ ws l s t, freshP.run (ws, (l, (s, t))) = (freshReadOf NT ws l s t).map CExpr.tokens)
    (ws : WordProgram) (l s t : ℕ) :
    (inTokensProgram b letterP flagsP freshP).run (ws, (l, (s, t))) = (inReadOf NT ws l s t).map CExpr.tokens := by
  have hrun := freshTokensProgram_run hb NT.inAsFresh letterP letter_run flagsP flags_run ws l t s
  rw [inReadOf_eq_swap]
  simp only [inTokensProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, fresh_run, constant_run]
  cases freshReadOf NT ws l s t with
  | none => rfl
  | some _ => exact hrun

/-- **Node tables given as programs, with flags of the inputs of their own** (Lemma 14.24): the flags `fl` of the inputs
given, one per piece and with the numbers of pieces of the source and of the target exchanged, by the program `flP`. -/
def NodeTablePrograms.withInFlags {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b)
    (fl : ℕ → ℕ → ℕ → List Bool) (flP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (flP_run : ∀ l ss ts, flP.run (l, (ss, ts)) = (List.range ts.length).map fun j => (fl l ts.length ss.length).getD j
      false) :
    NodeTablePrograms { NT with inFlags := fl } b where
  occBound := P.occBound
  occNodeBound := P.occNodeBound
  listOne := P.listOne
  listOne_run := P.listOne_run
  occOf := P.occOf
  occOf_run := P.occOf_run
  occNode := P.occNode
  occNode_run := P.occNode_run
  listOneNode := P.listOneNode
  listOneNode_run := P.listOneNode_run
  freshTokens := P.freshTokens
  freshTokens_run := P.freshTokens_run
  decoder := P.decoder
  decoder_run := P.decoder_run
  readLetter := P.readLetter
  readLetter_run := P.readLetter_run
  inTokens := inTokensProgram b P.readLetter flP P.freshTokens
  inTokens_run ws l s t :=
    inTokensProgram_run hb { NT with inFlags := fl } P.readLetter P.readLetter_run flP flP_run P.freshTokens
      P.freshTokens_run ws l s t

end InTokens

namespace RouteCoupons

end RouteCoupons

end SymPlGH.Record.Direct
