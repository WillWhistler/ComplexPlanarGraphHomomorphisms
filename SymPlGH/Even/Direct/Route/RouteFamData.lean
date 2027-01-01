module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleRoute
public import SymPlGH.Even.Direct.Route.RouteFamMarks

/-!
# The data of the walks of the route at its inputs

For Lemmas 14.34, 14.36 and 14.37: the cut graph of the walk.

At an input `x`, with a state `p x`, a straight-line program `S x` of the keys of its recipe words, table pieces, a
starts list and read lists of its cut graph, the walk of the route runs on the compressed program of the cut graph
(`routeFamPf`), the expression of an entry over it (`routeFamCf`), the merged table of the entry split by the kinds of
the word nodes (`routeFamTm`) with its group words (`routeFamWo`), the shared words of the cut graph (`routeFamWs`),
the turn coordinates of the word nodes (`routeFamWp`), the start marks of the typing (`routeFamMk`) and the reading
of the decorations at a tuple of codes (`routeFamD₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1

variable {Ctx : Type} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
  (TP : Ctx → TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))) (ss : Ctx → List CEnd)
      (rd : Ctx → ℕ → ℕ → List (ℕ × ℕ)) (S : Ctx → KeySLP)

/-- The compressed program of the walk at an input: the compact program of the cut graph. -/
def routeFamPf (x : Ctx) : DecoProgram :=
  compactProg CRB[p x, hpos, TP x, ss x, rd x] PCW[p x, S x]

/-- The expression of the walk at an input: the expression of an entry over the compressed program. -/
def routeFamCf (x : Ctx) : CExpr (routeRd X).signature :=
  routeExpr WF[p x, hpos] PHI[p x, S x]

/-- The merged table of an entry at an input with its group words. -/
def routeFamMerged (x : Ctx) :=
  routeMerged CRB[p x, hpos, TP x, ss x, rd x] PCW[p x, S x] PHI[p x, S x] (routeRail X)
    (CRB[p x, hpos, TP x, ss x, rd x]).turns (routeOriginTable X (p x) hpos)

/-- The merged table of the walk at an input, split by the kinds of the word nodes. -/
def routeFamTm (x : Ctx) :=
  normTurns (routeFamPf X p hpos TP ss rd S x).len
    (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel (routeFamCf X p hpos S x))
    (routeFamMerged X p hpos TP ss rd S x).1

/-- The group words of the merged table of the walk at an input. -/
def routeFamWo (x : Ctx) := (routeFamMerged X p hpos TP ss rd S x).2

/-- The shared words of the walk at an input: the words of the cut graph. -/
def routeFamWs (x : Ctx) := (CRB[p x, hpos, TP x, ss x, rd x]).words

/-- The word coordinates of the walk at an input: the turn coordinates of the word nodes. -/
def routeFamWp (x : Ctx) :=
  turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (routeFamPf X p hpos TP ss rd S x))

/-- The start marks of the walk at an input: the marks of the typing of the state. -/
def routeFamMk (x : Ctx) : StartMarks := (routeFamMarks X (p x), [])

/-- The reading of the decorations of the walk at an input and a tuple of codes. -/
def routeFamD₀ (x : Ctx) (Y : List (Fin (textLabelCount (routeTDatum X)))) : DecoReading (routeRd X) :=
  marksReading (routeEx X).letterOf (routeFamSlot0 X hpos) (routeFamMarks X (p x)) Y (routeFamVals X)

end Route

end CutGraph

end SymPlGH.Record.Direct
