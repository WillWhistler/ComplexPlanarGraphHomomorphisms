module

public import SymPlGH.Even.Direct.Route.RouteLiveAssembly
public import SymPlGH.Even.Direct.Cut.CutRunLabels
public import SymPlGH.Even.Direct.CompactPhiW

/-!
# The pieces of the origins of the keys of the route

Lemmas 14.36 and 14.37 (Section 14).

At the table of origins of the keys of the route, the pieces of the origins of its keys, every stretch reads a live
node (`routeOrigins_live`): a wrapper of a port of a row or the address of a word of an owner recipe. The address map
of the compressed program moves each such node with its decorated word (`routeOrigins_movedW`). These are the hypotheses
`hlivep` and `hmoved` of `routeLiveData` and `routeStartFacts_merged` at the table of origins.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The table of origins of the keys of the route**: at every key, the pieces of its origin. -/
abbrev routeOrigins (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (ks : List (ℕ × CutGraph.KeyOrigin)) :
    List (ℕ × List (KeyPiece (routeRd X))) :=
  ks.map fun t => (t.1, CutGraph.originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p) t.2)

/-- **Every stretch of the table of origins of the route reads a live node** (Lemma 14.34): the hypothesis `hlivep`. -/
theorem routeOrigins_live (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (ks : List (ℕ × CutGraph.KeyOrigin)) :
    ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ ((routeOrigins X p hpos ks).lookup off).getD [] →
      RouteLiveNode X p w :=
  fun off _ _ _ _ _ h => CutGraph.keyPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p) ks off h

/-- **The address map of the compressed program moves every stretch of the table of origins of the route with its
decorated word** (Lemma 14.34): the hypothesis `hmoved`. -/
theorem routeOrigins_movedW {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Sk : KeySLP}
    (hSk : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) Sk)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (ks : List (ℕ × CutGraph.KeyOrigin)) :
    ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ ((routeOrigins X p hpos ks).lookup off).getD [] →
      phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) Sk)
          (routeRecipeDatum X p).cuts) w <
        (compactDecoW (respellState p) (slpChains (respellState p) Sk) (routeRecipeDatum X p).cuts).length ∧
      (compactDecoW (respellState p) (slpChains (respellState p) Sk) (routeRecipeDatum X p).cuts).word
          (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) Sk)
            (routeRecipeDatum X p).cuts) w) = ((routeDeco X p).prog (respellState p)).word w :=
  routePhiOfW_origins X hT hprobes typed hlabels hLC hSk (routeOrigins X p hpos ks)
    fun off w b s e y h => by
      rcases routeOrigins_live X p hpos ks off w b s e y h with ⟨_, _, e', _, rfl⟩ | ⟨_, _, _, t, _, rfl⟩
      · exact Or.inl ⟨e'.1, rfl⟩
      · exact Or.inr ⟨t, rfl⟩

end Route

end SymPlGH.Record.Direct
