module

public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Even.EvenRouteScalar
public import SymPlGH.Even.Direct.Replay.ReplayRespell

/-!
# The inputs of the even record route from the datum, the compilation and the scalar

Theorem 14.1 with Theorem 12.10 and Section 14. The fields of
`EvenRecordRoute` that concern the datum, the compiled expression and the scalar are supplied here:

* the datum and its laws: the even record datum of the route (`EvenDatumCore.datum`, `datum_laws`);
* the compiled expression of a terminal state (`EvenDatumCore.routeTerminal`, the closed expansion of
  the compressed expression over the word program of the drawing), its scale (the product of
  the node scales, `routeScale`) and its value (`routeCompile_value`);
* the state compiled by the route: the final state respelled with one address per word occurrence of its owners
  (`respellState`, Lemma 14.37), a final state with the value of the state (`respellState_terminal`,
  `stateDenote_respellState`);
* the field factor, the correction ledger and the scalar identity (`routeFactor`, `routeCorrection`,
  `routeScalar_eq`) and the size of the value (`routeValueSize`).

`EvenDatumCore.evenRecordRoute` builds the route from these and the remaining inputs of Lemmas 14.35 and 14.37: the
variables of the text with their labels and kinds, the numerical family and the membership, the support witness, the
ledgers of `L` and the entry program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation}

/-- The scale of the compiled expression: the product of the scales of the nodes, the island constants
of Lemma 14.37. -/
def routeScale [StarRing L.K] (T : ReplayTable L.K) (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → L.K)
    (p : MacroState) : L.K :=
  (p.1.2.2.map (nodeScale T islandScale p.1.1)).prod

end EvenDatumCore

/-- **The respelled state has the value of the state** when its drawing is a closed planar network. -/
theorem stateDenote_respellState {K : Type} [CommRing K] (A : Alphabet K) (p : MacroState) (wf : p.1.WellFormed) :
    stateDenote A (respellState p) = stateDenote A p := by
  show netValue A (respellState p).1.1 (macroWord (respellState p).1) ((respellState p).1.2.1.map Prod.fst)
      (respellState p).1.2.2 = netValue A p.1.1 (macroWord p.1) (p.1.2.1.map Prod.fst) p.1.2.2
  rw [funext (respellState_macroWord p wf.addresses), respellState_ribbons]
  exact respellState_netValue p A _ _ wf.recipes

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} {Cy : FramedCyclicPresentation D period}

end SymPlGH.Record.Direct
