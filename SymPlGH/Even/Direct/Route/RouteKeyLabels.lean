module

public import SymPlGH.Even.Direct.Elim.ElimLabelsFinal
public import SymPlGH.Even.Direct.Route.RouteLiveOrigins
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP
public import SymPlGH.Even.Direct.OrbitKeysStateProgram
public import SymPlGH.Even.Direct.EndRoute

/-!
# The labels of the letters of the positions with sharing at the keys of the route

See Lemmas 14.34 and 14.37.

The positions with sharing share the keys of the oracle of the elimination (`PositionsSharedAt`), and at a key the
decorated letters of the value built off the cut graph carry labels of decorated letters of the oracle value
(`CutGraph.expandM_build_decoFinalW`). So every decorated letter of a compact value at a key has the label of a
decorated letter of a value of the oracle (`keyLabels_of_build`); at the route, from the facts of its respelled
terminal state (`routeKeyLabels`), the hypothesis `hkey` of `routeLiveData` and `routeStartFacts_merged`. The
straight-line program of the keys of the route gives the keys of its recipe words (`routeKeyWord_ok`), the hypothesis
`KeySLPOK` of `routeOrigins_movedW`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Two tables with the same keys**: a key with a value in the first has a value in the second. -/
theorem exists_lookup_of_map_fst {β γ : Type} :
    ∀ (l : List (ℕ × β)) (l' : List (ℕ × γ)), l.map Prod.fst = l'.map Prod.fst →
      ∀ {a : ℕ} {b : β}, l.lookup a = some b → ∃ c, l'.lookup a = some c
  | [], _, _, _, _, h => by simp [List.lookup] at h
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | (k, v) :: l, (k', v') :: l', h, a, b, hl => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      by_cases hak : a = k
      · subst hak
        exact ⟨v', by simp [List.lookup]⟩
      · have hb : (a == k) = false := by simpa using hak
        simp only [List.lookup, hb] at hl ⊢
        exact exists_lookup_of_map_fst l l' h hl

namespace CutGraph

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **Every decorated letter of the positions with sharing at a key has the label of a decorated letter of a value of
the oracle** (Lemmas 14.34 and 14.37): at a terminal state, when the positions with sharing built
off the cut graph share the
keys of the oracle of the elimination. -/
theorem keyLabels_of_build
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {sm : Fin R.letters → Bool} {isStrip : ℕ → Bool} {inp : List (ℕ × DecoSel R AccTerm)}
    (hS : PositionsSharedAt rail sm ((termDeco NT listOne tsrc rail p).prog p)
      (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) isStrip inp
      (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build) :
    ∀ off τ, (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.turns.lookup off = some τ →
      ∀ x ∈ expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
          TP ss rd).build.extra τ, ∃ off' σ,
        (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off' =
          some σ ∧
        ∃ y ∈ expandM ((termDeco NT listOne tsrc rail p).prog p) σ, y.1.2.1 = x.1.2.1 := by
  intro off τ hτ x hx
  obtain ⟨σ, hσ⟩ := exists_lookup_of_map_fst _ _ hS.2.1 hτ
  obtain ⟨y, hy, hyl⟩ := expandM_build_decoFinalW X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd off τ σ hτ hσ x hx
  exact ⟨off, σ, hσ, y, hy, hyl⟩

end Terminal

end CutGraph

section Route

open SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The straight-line program of the keys of the route** at its respelled state, over the pieces of the letter
sources of its tables. -/
abbrev routeKeyWord (p : MacroState) : KeySLP :=
  OrbitKeys.keyWord (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (letterSrcTablePieces (routeTableSide X).NT.listOne) (respellState p)

/-- **The straight-line program of the keys of the route gives the keys of its recipe words** (Lemma 14.34): the
hypothesis `KeySLPOK` of the address map at the respelled terminal state of the route. -/
theorem routeKeyWord_ok {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
      (routeKeyWord X p) :=
  OrbitKeys.keyWord_ok _ (route_seg_facts X hT hprobes typed hlabels)
    (OrbitKeys.routeRespell_circleTyped X hT hprobes typed hlabels)

/-- **Every decorated letter of the positions with sharing of the route at a key has the label of a decorated letter
of a value of the oracle of its decorated replay** (Lemmas 14.34 and 14.37): the hypothesis `hkey`
of `routeStartFacts_merged`,
for positions with sharing built off the cut graph of the respelled terminal state and sharing the keys of the oracle.
-/
theorem routeKeyLabels {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {S : SharedPositions (routeRd X)}
    (hbuild : S = (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) TP ss
      rd).build)
    {sm : Fin (routeRd X).letters → Bool} {inp : List (ℕ × DecoSel (routeRd X) AccTerm)}
    (hS : PositionsSharedAt (routeRail X) sm ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)) (routeStripL X) inp S) :
    ∀ off τ, S.turns.lookup off = some τ → ∀ x ∈ expandM S.extra τ, ∃ off' σ,
      (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.lookup off' = some σ ∧
      ∃ y ∈ expandM ((routeDeco X p).prog (respellState p)) σ, y.1.2.1 = x.1.2.1 := by
  subst hbuild
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  exact CutGraph.keyLabels_of_build _ _ _ _ _ _ hpos _ _ _ _ _ _ _ hB
    (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) (partnersClosed_route X hT hprobes typed hlabels hLC)
    hSF.ports hSF.rails hSF.off
    (fun _ _ _ hr _ ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1) TP hss hrd hS

end Route

end SymPlGH.Record.Direct
