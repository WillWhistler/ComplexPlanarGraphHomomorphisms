module

public import SymPlGH.Even.Direct.Route.RouteCutsAt
public import SymPlGH.Even.Direct.CyclicAtTagPeriod
public import SymPlGH.Even.Direct.Even.EvenRouteEntrance
public import SymPlGH.Even.Direct.LabelledWitness
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOn
public import SymPlGH.Even.Direct.Even.EvenRouteLedger
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteIslandLeaves
public import SymPlGH.Even.Direct.Route.RouteProbeRowBank
public import SymPlGH.Even.Direct.Route.RouteTDCouponsAt
public import SymPlGH.Even.Direct.Route.RouteRailNatural
public import SymPlGH.Statement.FieldLogHeightBitSize
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension

/-!
# The data of the labelled record route at every even datum

Theorem 14.1 with Section 14, read in the labelled frame of Section 13.

At an even datum with a framed cyclic presentation of finite raw type and a conjugation with the roots of the copy
scales, the route has its entrance (`exists_evenRouteEntrance`), and the presentation is one at its tag period with
finite raw type there (`FramedCyclicPresentation.atTagPeriod`). At the entrance the inputs of the
labelled record route are those of the route: the replay ledger (Lemma 14.37),
the letters and the replay table with the design of the route and its move identities (Section 14, `routeMovesAt`),
the datum of the route with its expansion and node tables (Sections 13 and 14), the cuts of the circles of the
respelled final states with their program of the input (Section 14, `routeCutsP`), the node representations at those
states (Section 14, `routeReplay_reps`), the datum of the typed names with its letter permutations, typed coupons,
twists and lines (Section 13, `routeTD`, `routeTD_exists_multLines`), the data of the island cores (Lemma 14.37,
`routeIslandCReplay` with the shapes of the final states, `route_shapes_at`), the bank of the probe rows (Lemma 14.37,
`routeTD_probeRowBank`), the code legs with the physical frame realizing the twisted resolutions (Section 13,
`routeTD_parts`), the kinds program of the text (Lemma 14.35, `labelledKindProgramCI`), the ledgers of the record
field covering the factors of the entries (Lemma 14.37, `exists_routeLedger_covering`) and the scale (Lemma 14.38,
`routeScaleProgram`), together with three statements at the route (`RouteOpenInputs`):

* every word node of the table is untwisted at the typed letters (`RouteWordNodesUntwisted`;
  Section 13 and Theorem 14.1);
* a support witness program of the record of the text (`RouteWitnessAt`; Lemma 14.36), which the
  witness program of a fold of its support provides (`RouteWitnessAt.of_fold`, Lemma 12.4);
* the entry of the record on every faithful S-unit ledger whose values contain finitely many nonzero factors
  (`RouteEntryAt`; Lemma 14.37), which entry programs with the marginals of the lifted record provide
  (`RouteEntryAt.of_ledgerValues`).

From these the data of the labelled record route exist at every design with move identities whose final states are
route-typed and have the shapes of the route (`LabelledRouteData.nonempty_of_moves`), so at the design of the route
(`LabelledRouteData.nonempty_ofRoute`, `LabelledRouteData.ofRoute`), at every even datum
(`labelledRouteData_of_evenDatum`): the input `labelled` of the statements (`labelled_of_routeOpenInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The datum of the typed names at the route -/

/-- **The datum of the typed names of the route read in the field of its letters** (for Lemma 14.32). -/
abbrev routeTDatum : RecordDatum (routeLetters X).K :=
  (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

/-- **The code legs of the typed datum of the route on its slots** (Section 13). -/
abbrev routeCodeLegs : RecordCodeLegs (routeTDatum X) (routeTD_laws X (routeTyping X)) (routeTDatum X).slotWidth :=
  RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X))

/-- **The readers of the untyped letters of the route**, those of their typed letters at every lift
(`routeTD_readerCount_lifted`). -/
abbrev routeReaders : Fin (2 * (routeKeyData X (routeTyping X)).names.length) → ℕ :=
  fun a => ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).readerCount a

/-- The permutations of the variants by the letters of the table of the route (Section 13). -/
abbrev routePerm : Letter → Equiv.Perm (ClassVariant D DL DR C) := tablePerm D DL DR C X.fixed X.finite

/-! ## The statements of the route -/

/-- **Every word node of the route is untwisted at the typed letters** (Section 13 and Theorem 14.1): every entry of
the table of the route has input and output words of one permutation of the typed names. -/
def RouteWordNodesUntwisted : Prop :=
  ∀ (l : ℕ) (u v : Word)
    (e' : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)),
    (routeTableSide X).table l u v = some e' →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted
        (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (routePerm X)).σ e'

/-- **A support witness program of the record of the text at the states of the inputs** (Lemma 14.36): at every input
the program prints a support witness of the lifted record of the compiled expression of its state, with the readers at
the cuts of its circles, read on the code legs of the kinds of its variables. -/
def RouteWitnessAt (st : Input D → MacroState) : Prop :=
  ∃ w : Program (Input D) (List Unit × List (List (Fin (routeTDatum X).slotWidth))) (InputBits D)
      (physicalTypeSearchSourceEncoding (routeTDatum X).slotWidth),
    ∀ x : Input D,
      IsSupportWitness (routeLetters X).K
        (blockRecord
          (fun j => (routeCodeLegs X).kindWidth
            (labelledKindOfC (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
              (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT
              (routeCutsOf X) (st x) j))
          (fun j => (routeCodeLegs X).kindBlocks (textLabelCode (routeTDatum X))
            (labelledKindOfC (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
              (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT
              (routeCutsOf X) (st x) j))
          (liftedTextRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
            (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X)))
            (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
            (textLabelCode (routeTDatum X))
            ((routeDatumAt X (routeTyping X)).routeTerminalC (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X)
              (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) (st x))
            ((routeDatumAt X (routeTyping X)).routeSelectC (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X)
              (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) (st x))))
        (w.run x)

/-- **The entry of the record of the text at the states of the inputs on every faithful S-unit ledger containing
finitely many nonzero factors** (Lemma 14.37): at every tuple of the variables of the text with the
readers at the cuts, the entry program prints the ledger of the lifted record. -/
def RouteEntryAt (st : Input D → MacroState) : Prop :=
  ∃ F : Set (routeLetters X).K.K, F.Finite ∧ (0 : (routeLetters X).K.K) ∉ F ∧
    ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (routeLetters X).K.K)))
      (emb : ScalarLedger Γ k →* units.unit (routeLetters X).K.K),
      Function.Injective emb → (∀ c ∈ F, ∃ g, ((emb g).val : (routeLetters X).K.K) = c) →
      ∃ entry : Program (RecordEntryQuery (Input D) (textLabelCount (routeTDatum X))) (Option (ScalarLedger Γ k))
          (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits Γ k)),
        ∀ (x : Input D)
          (z : Fin ((routeDatumAt X (routeTyping X)).routeTextArityC (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
            (routeTableSide X).NT (routeCutsOf X) (st x)) → Fin (textLabelCount (routeTDatum X))),
          probeCoordinateValue (((units.unit (routeLetters X).K.K).subtype).comp emb) (entry.run (x, List.ofFn z)) =
            liftedTextRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
              (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X)))
              (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
              (textLabelCode (routeTDatum X))
              ((routeDatumAt X (routeTyping X)).routeTerminalC (rangeSection (routeLetters X).K)
                (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X)
                (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) (st x))
              ((routeDatumAt X (routeTyping X)).routeSelectC (rangeSection (routeLetters X).K)
                (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X)
                (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) (st x)) z

/-- **The witness program of a fold of the support of the record of the text is a support witness at the route**
(Lemmas 12.4 and 14.36; `labelledWitness_sound` at the compile with the readers at the cuts). -/
theorem RouteWitnessAt.of_fold (st : Input D → MacroState) (hq : 0 < (routeTDatum X).slotWidth) {r : ℕ} [NeZero r]
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth}
    (malTsev : IsMalTsev op)
    (Pf : SupportFoldProgram (InputBits D) (routeTDatum X).slotWidth r op
      (fun x => textBlockArity (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (routeCodeLegs X)
        ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (EvenDatumCore.routeWordsC (routeCutsOf X))
        ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X))
        (st x))
      (fun x t => textBlockRecord (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X))
        (routeTD_laws X (routeTyping X)) (routeCodeLegs X) (routeTwist X (routeTyping X)) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
        ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (EvenDatumCore.routeWordsC (routeCutsOf X))
        ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X))
        (st x) t ≠ 0)) :
    RouteWitnessAt X st :=
  ⟨labelledWitness _ _ _ _ _ _ _ _ _ _ _ st hq Pf,
    fun x => labelledWitness_sound _ _ _ _ _ _ _ _ _ _ _ st malTsev hq Pf x⟩

/-- **Entry programs with the marginals of the lifted record give the entry of the record at the route**
(Lemma 14.37; `routeEntryOn_of_ledgerValues`), at states whose compressed expressions with the readers at
the cuts have closed expansions. -/
theorem RouteEntryAt.of_ledgerValues (st : Input D → MacroState)
    (hclosed : ∀ x, ∃ E ps, CExpr.expandVars
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      (EvenDatumCore.routeWordsC (routeCutsOf X) (st x))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (st x)) = some (⟨[], [], E⟩, ps))
    (F : Set (routeLetters X).K.K) (hF : F.Finite) (h0 : (0 : (routeLetters X).K.K) ∉ F)
    (hentry : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
      (∀ c ∈ F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) →
      ∃ entry : Program (RecordEntryQuery (Input D) (textLabelCount (routeTDatum X))) (Option (ScalarLedger Γ k))
          (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits Γ k)),
        ∀ x (E : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K)).signature [] []) (ps : List ℕ)
          (hE : CExpr.expandVars
            ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
            (EvenDatumCore.routeWordsC (routeCutsOf X) (st x))
            ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X)
              (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) (st x)) = some (⟨[], [], E⟩, ps))
          (z' : Fin ps.length → Fin (textLabelCount (routeTDatum X))),
          ((entry.run (x, List.ofFn z')).elim 0
              (fun g => ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K))) =
            marginal (CExpr.selectOf _ _ hE)
              (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord (textLabelCode (routeTDatum X))
                fun ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X) (routeTD_laws X (routeTyping X))
                  (routeDatumAt X (routeTyping X)) (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X)))
                  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 1 E ℓ) z') :
    RouteEntryAt X st :=
  ⟨F, hF, h0, routeEntryOn_of_ledgerValues _ _ _ _ _ _ _ _ _ _ _ _ _ (InputBits D) st F hclosed hentry⟩

variable [DecidableEq (routeLetters X).K.K] {n : ℕ} (Cp : FramedCyclicPresentation D n)
  (finite : Cp.HasFiniteRawType)

/-- **The respelled final states of the replay of the design of the route** (Lemma 14.34): at every input,
the final state of the replay of the design at its constants, respelled. -/
def routeStOf [NumberField (Fld D 0)] : Input D → MacroState :=
  fun x => respellState ((routeDesignAt X 0 Cp finite).replay.run x).1

/-- **The inputs of the labelled record route that are statements of the route** (Lemma 14.38), at the respelled final
states of the replay of the design of the route: every word node of the table is untwisted at the typed letters
(Section 13 and Theorem 14.1), a support witness program of the record of the text
(Lemma 14.36), and the entry of that record on every faithful S-unit ledger of the field of the letters
whose values contain finitely many nonzero factors (Lemma 14.37). -/
structure RouteOpenInputs : Prop where
  untwisted : RouteWordNodesUntwisted X
  witness : RouteWitnessAt X (routeStOf X Cp finite)
  entry : RouteEntryAt X (routeStOf X Cp finite)

/-- **The compressed expressions of the respelled final states of the route with the readers at the cuts have closed
expansions** (Section 14; `EvenDatumCore.routeCC_closed`): the final states are terminal, their cuts are
letters of their words and their nodes are represented by their expressions over the words with the cuts. -/
theorem routeFinal_closed (x : Input D) :
    ∃ E ps, CExpr.expandVars
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      (EvenDatumCore.routeWordsC (routeCutsOf X) (respellState ((routeDesignAt X 0 Cp finite).replay.run x).1))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (respellState ((routeDesignAt X 0 Cp finite).replay.run x).1)) = some (⟨[], [], E⟩, ps) := by
  have den := routeFinal_denotes X 0 Cp finite
  have terminal := respellState_terminal (routeTable X (routeTyping X)) _
    (terminalState_of_denotes (liveMapAt_final_count (fun x => dartShore x) x) (den x))
    (probesWithin_of_denotes (den x))
  exact (routeDatumAt X (routeTyping X)).routeCC_closed (routeCutsOf X) (routeTable X (routeTyping X))
    (routeDatum_rangeSection X (routeTyping X)) rfl (routeNames_old X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (fun _ _ => 1) terminal (routeCuts_lt X 0 Cp finite x)
    (routeReplay_reps X (routeCutsOf X) den (routeFinal_typed X 0 Cp finite) x)

end Route

end SymPlGH.Record.Direct
