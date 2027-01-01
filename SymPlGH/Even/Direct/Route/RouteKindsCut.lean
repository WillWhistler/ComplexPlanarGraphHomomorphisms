module

public import SymPlGH.Even.Direct.LabelledKindsCut
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.Route.RouteFreshPrograms
public import SymPlGH.Even.Direct.Replay.ReplayRespellProgram

/-!
# The kinds of the labelled route with the readers at the cuts at the route

Lemmas 14.34, 14.35 and 14.37 in the
labelled frame.

The node tables of the route with the island cores are programs (`RouteCoupons.routeCoreNodeTablePrograms`: those of
the catalogue with the labels of list `1` of the island cores, the flags of the fresh outputs over the kinds of the
island cores, and the decoders of the two islands), and the respelled final state of a replay is a program of the input
(`replayFinalProgram`). These are the programs from which, at the final states of a replay that write the empty live
map and are typed at the typing of the route, the program of the kinds with the readers at the cuts of the input lists
the kinds of the variables of the text of the labelled route (`routeKindProgramCI_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
  SymPlGH.UnitEquation SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Record.Direct.CompileProg (NodeTablePrograms nameLetterProgram nameLetterProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The node tables of the route with the island cores as programs -/

namespace RouteCoupons

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The node tables of the route with the island cores as programs** (Section 14): those of the catalogue with the
labels of list `1` of the island cores, the datum letters by `nameLetterProgram`, the flags of the fresh outputs over
the kinds of the island cores by `routeFlagsProgram`, the decoders of the two islands, and the flags of the inputs by
`routeInFlagsProgram`. -/
def routeCoreNodeTablePrograms (transportLabel : ℕ) (lab : IslandShape → ℕ) :
    NodeTablePrograms (H.routeCoreNodeTables f conj transportLabel lab) (max 1 (routeCatalogue κ (T := T)).occBound) :=
  NodeTablePrograms.withInFlags ((catalogueTablePrograms (routeCatalogue κ (T := T))
    (C.catIdx (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons) (routeCoreListOne T transportLabel lab)
    C.lo (routeFreshFlags transportLabel (routeCoreOf T lab) (routeChartL T))
    (fun k => C.catIdx_val (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons k)
    (nameLetterProgram κ.names) (fun x => by rw [nameLetterProgram_run, C.lo_val])
    (routeFlagsProgram T transportLabel (routeCoreOf T lab))
    (routeFlagsProgram_run T transportLabel (routeCoreOf T lab))).withDecoders (T.decoders false ++ T.decoders true))
    (le_max_left _ _) (routeInFlags transportLabel) (routeInFlagsProgram transportLabel)
    (routeInFlagsProgram_run transportLabel)

end RouteCoupons

/-! ## The respelled final state as a program -/

section Final

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The respelled final state of a replay as a program of the input** (Lemma 14.34). -/
def replayFinalProgram (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits) :
    Program (Input D) MacroState (InputBits D) macroStateBits :=
  respellStateProgram.comp ((projectFirst macroStateBits (scalarLedgerBits G k)).comp design.replay)

/-- Running the program `replayFinalProgram design` on `x` returns `respellState (design.replay.run
x).1`. -/
theorem replayFinalProgram_run (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (x : Input D) : (replayFinalProgram design).run x = respellState (design.replay.run x).1 := by
  simp only [replayFinalProgram, Program.comp_run, projectFirst_run, respellStateProgram_run]

end Final

/-! ## The kinds at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The node tables of the table side of the route as programs** (Section 14). -/
abbrev routeNTPrograms :
    NodeTablePrograms (routeTableSide X).NT
      (max 1 (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).occBound) :=
  (routeCouponsAt X (routeTyping X)).routeCoreNodeTablePrograms (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).transportLabel
    (routeTable X (routeTyping X)).islandLabel

end Route

end SymPlGH.Record.Direct
