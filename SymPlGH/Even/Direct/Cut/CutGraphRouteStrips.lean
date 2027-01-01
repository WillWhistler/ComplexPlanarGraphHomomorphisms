module

public import SymPlGH.Even.Direct.Cut.CutGraphStripKeys
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase

/-!
# The strip nodes of the compiled expression of the route

Lemmas 14.22, 14.23 and 14.37.

At the respelled terminal state of the route every island strip of the compiled expression sits at a key of the
tracking elimination whose origin is a word node of an owner, and the table there is an island strip of its recipe: a
table of list `1`, not the transport, of strip kind (`stripAt_origin_route`). The compiled expressions of the oracle
and of the tracking elimination are one (`SimAt.expr`), and at the start the island strips of every vertex are keys of
its oracle values (`stripsOK_nodes_mirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every island strip of the compiled expression of the route sits at a key of a word node of an owner, where its
recipe has an island strip** (Lemmas 14.22, 14.23 and 14.37): at the respelled terminal state, under the hypotheses
of `routeDeco_laws`, the key of the strip has the origin `.word v k`, the vertex `v` is an owner with recipe `r`, the
compiled recipe has the strip at its word node `k`, and its label is a table of list `1`, not the transport, of strip
kind. -/
theorem stripAt_origin_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt (routeStripL X) (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 off l s t) :
    ∃ v k r, (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.lookup off = some (KeyOrigin.word v k) ∧
      (vertexAt (respellState p) v).1 = .inr r ∧
      StripAt (routeStripL X) (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r) k l s t ∧
      (routeTableSide X).NT.listOne l = true ∧ l ≠ (routeTable X (routeTyping X)).transportLabel ∧
      ∃ b, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl b) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hfin := simAt_final_terminal _ _ (routeTable X (routeTyping X)) _ _ _ hpos _ _ _ _ _ _ _
    (fun _ : ℕ => (1 : Multiplicative ℤ)) hB
    hL.passage
  obtain ⟨_, -, hsim, hK⟩ := hfin
  have he : (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 =
      (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 := hsim.expr
  rw [he] at hs
  -- at the start the island strips of every vertex are keys of its oracle values
  have hmirror := stripsOK_nodes_mirror ((routeDatumAt X (routeTyping X)).routeExpansion
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
    (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeStripL X) (chainTableSrc (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
    (respellState p) (routeDeco_coupon X hT) (routeDeco_stripKind X) hL.table hL.strips
    (routeDeco_letter X hT hprobes typed hlabels hLC) (routeDeco_src X hT hprobes typed hlabels)
  obtain ⟨v, k, hv, hm, hk⟩ := stripAt_finalKt ((routeDatumAt X (routeTyping X)).routeExpansion
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
    (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeRail X) (respellState p) (routeStripL X)
    (fun v hv off' l' s' t' hs' => by
      obtain ⟨σ, hσ, -⟩ := (hmirror _ (vertexAt_mem _ hv)).2 off' l' s' t' hs'
      exact ⟨σ, hσ⟩) off l s t hs
  have hlook := lookup_of_mem_nodup hK.2 hm
  have hvm := vertexAt_mem _ hv
  have hc := stripAt_withReads (routeStripL X) _ _ _ _ _ _ _ hk
  have hS := stripAt_table (routeStripL X) _ _ _ _ _ hc
  obtain ⟨hlist, hne, b, hb⟩ := routeDeco_stripKind X l hS
  generalize hvv : vertexAt (respellState p) v = vv at hc hvm
  obtain ⟨kind, row⟩ := vv
  cases kind with
  | inl c =>
      have hc' : StripAt (routeStripL X) (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X))
          (respellState p).1.1 ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).raOf (respellState p)) (.inl c, row)) k l s t := hc
      exact absurd hc' (not_stripAt_of_tableFree (routeStripL X) _
        (tableFree_nodeExpr_coupon (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
          ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).raOf (respellState p)) row (routeDeco_coupon X hT _ hvm c rfl)) k l s t)
  | inr r =>
      exact ⟨v, k, r, hlook, by rw [hvv], hc, hlist, hne, b, hb⟩

end Route

end CutGraph

end SymPlGH.Record.Direct
