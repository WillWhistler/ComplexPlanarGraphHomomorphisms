module

public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.TerminalStartPlaces
public import SymPlGH.Even.Direct.Replay.ReplayDecoRanks
public import SymPlGH.Even.Direct.Route.RouteLetterSorts
public import SymPlGH.Even.Direct.StartsDistinct

/-!
# The decorated replay of the even record route

Lemmas 14.34 and 14.37 (the decorated replay program of a terminal state,
its segments and the tables of its owners).

The table sources of a state (`chainTableSrc`) read the letter sources of the route at the lengths of the words of the
chain skeleton: a copied recipe word has the word of the drawing (`chainSkeleton_word`), so at every coupon of an owner
the table sources are the letter sources (`chainTableSrc_tab`). At the route, the decorated replay of the respelled
terminal state (`routeDeco`) is the decorated replay of the recipe datum of the route, the terminal datum of the
respelled state (`routeRecipeDatum`), and it holds the statements of the decorated replay (`routeDeco_laws`): the
recipe datum of the route holds its laws with these table sources and the island strips (`routeTableSide_datumLaws`,
the tables once by `tablesOnce_of_shaped`, the node starts distinct by `nodeStartPlaces_nodup_of_terminal`, the ports
once by `ports_nodup_of_opposite`), its starts are distinct (`MacroState.StartsHistory.nodup`), and the sorts of its
letters do not change under the dual (`EvenDatumCore.routeExpansion_letterSort_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The table sources of a state -/

/-- **The table sources of a state** (Lemma 14.34: the tables carry the list `1`): at a label and two indices
of the chain skeleton of the state, the letter sources of the route at the lengths of the words of the skeleton at the
indices. -/
def chainTableSrc (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (p₀ : MacroState) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  fun l a b j => letterSrcAt transportLabel coreOf l ((eraseDecorated (chainSkeleton p₀).1).word a).length
    ((eraseDecorated (chainSkeleton p₀).1).word b).length j

/-- **A recipe word copied into the chain skeleton has the word of the drawing.** -/
theorem chainSkeleton_word {p : MacroState} {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) :
    (eraseDecorated (chainSkeleton p).1).word ((chainSkeleton p).2 w) = p.1.1.word w :=
  (copyChains_copyRel p.1.1 ((ribbonProgram p).map (DecoNode.mapLetter eraseLabel))
    (fun w => (p.1.1.word w).map fun _ => ((0 : ℕ), (0 : ℕ))) (recipeAddrs p) w (recipeAddrs_of_owner hv hr hw)
    (chainSkeleton p).1 (Ext.refl _)).word

/-- **At every coupon of an owner the table sources of the state are the letter sources** (the hypothesis `htab` of the
recipe datum of the respelled state). -/
theorem chainTableSrc_tab (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (listOne : ℕ → Bool) (p : MacroState) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < (p.1.1.word c.2.2).length,
        chainTableSrc transportLabel coreOf p c.1 ((chainSkeleton p).2 c.2.1) ((chainSkeleton p).2 c.2.2) j =
          letterSrcAt transportLabel coreOf c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j := by
  intro v hv r hr c hc _ j _
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  unfold chainTableSrc
  rw [chainSkeleton_word hv hr hs, chainSkeleton_word hv hr ht]

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The decorated replay of the route at a state** (Lemma 14.34): the decorated replay of the
recipe datum of the route,
the terminal datum of the respelled state, over the node tables of the table side of the route. -/
def routeDeco (p : MacroState) : ReplayDeco :=
  derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p

/-- **The decorated replay of the route holds its statements at the respelled terminal state**
(Section 12), from the typing of the terminal state, its owner labels and its label components. -/
theorem routeDeco_laws {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    (routeDeco X p).ReplayDecoLaws ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))
      (chainTableSrc (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hd := routeTableSide_datumLaws X
    (chainTableSrc (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
    (routeStripL X) (routeStripL_sl X) hT hprobes typed hlabels
    (tablesOnce_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
    hLC
    (nodeStartPlaces_nodup_of_terminal (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      hT.wellFormed hT.opposite hT.history)
    (ports_nodup_of_opposite p.1 hT.wellFormed hT.opposite)
    (chainTableSrc_tab _ _ _ (respellState p))
  exact derivedDeco_laws _ _ _ _ _ _ _ _ _ (respellState p) hd
    (ports_nodup_of_opposite _ hT'.wellFormed hT'.opposite) hT'.history.nodup
    ((routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)

end Route

end SymPlGH.Record.Direct
