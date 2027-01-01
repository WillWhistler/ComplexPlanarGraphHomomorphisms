module

public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.Route.RouteTablesFlow
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip

/-!
# The compressed positions of the far words of the island strips

See Section 14.

The instrumented elimination of a state of the decorated replay (`decoFinalW`) starts every node with the members of its
runs read off the decorations (`nodePortsDeco`), the oracle values of its word nodes (`nodeTurnsOf`, at the tables
`routeTabVOf`) and its carried positions (`nodeCarriedOf`). At an island strip the oracle value reads its far word
letter by letter, each letter of the far word and of its dual under the member of its own segment
(`stripLetterVal`); after the elimination these members are group terms in the variables of the compiled expression.
The position theorem (`PositionsDeco`) says that one decorated word program, extending the labelled program of the state
by decoration nodes, carries all of them: at every island strip the far word is one node of it read under one member,
each letter at the product of that member and the decorations on its path.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The size of a group term. -/
def AccTerm.size : AccTerm → ℕ
  | .var _ => 1
  | .frame _ => 1
  | .one => 1
  | .mul a b => a.size + b.size + 1
  | .inv a => a.size + 1

section Positions

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The value of an island strip letter by letter** (Lemma 14.37): at the strip from the words at `a` to
`b`, whose target segments are the far word, those of the source and the dual of the far word, the far word under the
members of its output segments, then its dual under the members of theirs. -/
def stripLetterVal (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (p : MacroState) (_v : MacroVertex)
    (_l a b : ℕ) (_msIn msOut : List AccTerm) : Option (DecoSel R AccTerm) :=
  some (.cat (segSel ((segsAt p b).take (((segsAt p b).length - (segsAt p a).length) / 2))
      (msOut.take (((segsAt p b).length - (segsAt p a).length) / 2)))
    (segSel (dualSegs ((segsAt p b).take (((segsAt p b).length - (segsAt p a).length) / 2)))
      (msOut.drop (((segsAt p b).length - (segsAt p a).length) / 2 + (segsAt p a).length))))

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (stripL : ℕ → Bool)

/-- The compiled caps of the decorated replay: the caps of the words with the readers of their cuts. -/
abbrev decoCapOf : MacroState → ℕ → CExpr R.signature := cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt

/-- **The instrumented compiled expression of the decorated replay** at a state (Section 12): every node
started with the members of its runs read off the decorations, the unit at the reset reads (`ReplayDeco.resetFlags`),
the oracle values of its word nodes (the tables at `routeTabVOf`, the island strips letter by letter) and its carried
positions. -/
def decoFinalW (p : MacroState) : NodeW R :=
  finalW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf
    (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT))
    (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
    (nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p

end Positions

section Route

end Route

end SymPlGH.Record.Direct
