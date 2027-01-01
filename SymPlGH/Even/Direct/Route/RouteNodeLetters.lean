module

public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.NodeCover
public import SymPlGH.Even.Direct.Route.RouteStartsRead
public import SymPlGH.Even.Direct.Route.RouteDecoderFlags

/-!
# The letters of the nodes of the route

Theorem 14.1, Section 14 (a decoder ends on the strand
`A_L`), Section 14 (the replay keeps only the old letters).

At the respelled terminal state of the route, in the decorated replay of the route, an occurrence of an owner writes
old letters on its target, but the leg of a decoder (`routeOccTarget_offRail`): the type of an old label is a word of
old letters, a further label not of list `1` is a decoder, whose type is a word of old letters before its strand, and
the target of a decoder of an owner is a concatenation ending with its leg (`Expr.LegsOn`), so its leg is split off
(`routeDecoderLeg_some`). Old letters are off the rails. This is the premise `hoffOcc` of `ownerLiveFacts_route`.

Every node of the respelled state writes the letters of the words of its ports (`routeNodeExprReadsC_out`): a coupon
node is an occurrence on the word of its row, an owner is typed by segments from the empty word to the segments of its
ports, and the readers of the strand starts keep the output letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A decoder of an owner of the respelled state splits off its leg** (Section 14): the target of
a decoder of an owner
is a concatenation ending with a one-letter word, the leg, read at the last output letter of the decoder. -/
theorem routeDecoderLeg_some {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {tl : ℕ}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder tsrc rail tl p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hd : (routeTableSide X).NT.decoder c.1 = true)
    {k : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature.coupons}
    (hk : (routeTableSide X).NT.occOf c.1 (((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) c.2.1)) (((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) c.2.2)) = some k) :
    ∃ b, decoderLeg (routeTableSide X).NT ((routeDeco X p).words (respellState p)) c.1
      ((routeDeco X p).raOf (respellState p) c.2.2) k = some b := by
  have hwf := hT.wellFormed.recipes
  have hlegs : DecoderLegTargets (routeTableSide X).NT.decoder (respellState p) :=
    DecoderLegTargets.respell (fun v hv r hr => (hshapes v hv r hr).2.2.2.1) hwf
  have ht : c.2.2 ∈ r.addresses := (recipeTriples_addresses r c hc).2
  have hLT : LegTarget ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.2) :=
    CopyRel.leg_target (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p)
      (recipeAddrs_of_owner hv hr ht)) (hlegs v hv r hr c hc hd)
  obtain ⟨a, b, y, hn, ha, hb, hy⟩ := hLT
  set ws := (routeDeco X p).words (respellState p)
  set t := (routeDeco X p).raOf (respellState p) c.2.2
  have hlt : t < ws.length := lt_length_of_getD_ne_empty (by rw [hn]; simp)
  have hword : ws.word t = ws.word a ++ [y] := by
    rw [WordProgram.word_node ws hlt, hn, ← hy]
    simp [WordNode.read, ha, hb]
  obtain ⟨-, hout, -, -⟩ := routeNT_occOf X hk
  refine ⟨b, decoderLeg_of_cat hd hn ha hb (x := (routeDatumAt X (routeTyping X)).lo y) ?_ ?_⟩
  · rw [hy]
    rfl
  · refine (congrArg List.getLast? hout).trans ?_
    rw [hword, List.map_append, List.map_singleton]
    exact List.getLast?_concat

/-- **The occurrences of the owners of the respelled state write old letters, off the rails, but the legs of the
decoders** (Theorem 14.1): at the respelled terminal state of the route, in the decorated replay of the
route, every letter of the target of an occurrence of an owner read by a segment of the occurrence, the leg of a
decoder excepted, is off the rails. -/
theorem routeOccTarget_offRail {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {tl : ℕ}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder tsrc rail tl p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      ∀ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = false → ∀ k,
      (routeTableSide X).NT.occOf c.1 (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) c.2.1)) (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) c.2.2)) = some k →
      ∀ j < (match decoderLeg (routeTableSide X).NT ((routeDeco X p).words (respellState p)) c.1
          ((routeDeco X p).raOf (respellState p) c.2.2) k with
        | some _ => ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).dropLast
        | none => (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length,
        routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, j)) = false := by
  intro v hv r hr c hc hl k hk j hj
  have hold : ∀ a : Letter, a.1 ∈ (routeTable X (routeTyping X)).oldLetters → routeRail X a = false := by
    intro a ha
    have hlt : a.1 < (routeLetters X).letterCount := List.mem_range.mp ha
    rw [routeRail_eq X (routeTyping X), decide_eq_false_iff_not, routeStrandL_eq X (routeTyping X),
      routeStrandR_eq X (routeTyping X)]
    omega
  have hnd0 := routeCoreNodup X (routeTyping X)
  have hS := segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2 hnd0)
  have ht : c.2.2 ∈ r.addresses := (recipeTriples_addresses r c hc).2
  have hlen : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length =
      ((respellState p).1.1.word c.2.2).length :=
    (congrArg List.length (segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hS hv hr ht)).trans
      (by rw [List.length_map, Expr.length_posWord])
  have hword := routeDeco_word X hv hr ht
  obtain ⟨-, -, hlab, htype⟩ := routeNT_occOf X hk
  rw [hword] at htype
  have hjw : j < ((respellState p).1.1.word c.2.2).length := by
    rw [← hlen]
    split at hj
    · exact lt_of_lt_of_le hj ((List.dropLast_sublist _).length_le)
    · exact hj
  have hmem : Expr.letterOf (respellState p).1.1 (c.2.2, j) ∈ (respellState p).1.1.word c.2.2 := by
    simp only [Expr.letterOf]
    rw [List.getD_eq_getElem _ _ hjw]
    exact List.getElem_mem hjw
  rcases hlab with hold' | hext
  · exact hold _ ((routeOldType X hold' htype).2 _ hmem)
  · obtain ⟨s, hs⟩ := routeExtra_decoder X hext hl
    have hd : (routeTableSide X).NT.decoder c.1 = true := by
      rw [routeNT_decoder X, decide_eq_true_eq]
      cases s
      · exact List.mem_append_left _ hs
      · exact List.mem_append_right _ hs
    obtain ⟨b, hb⟩ := routeDecoderLeg_some X hT hshapes hv hr hc hd hk
    rw [hb] at hj
    have hjd : j < ((respellState p).1.1.word c.2.2).dropLast.length := by
      rw [List.length_dropLast, ← hlen]
      simpa [List.length_dropLast] using hj
    have hmem' : Expr.letterOf (respellState p).1.1 (c.2.2, j) ∈ ((respellState p).1.1.word c.2.2).dropLast := by
      simp only [Expr.letterOf]
      rw [List.getD_eq_getElem _ _ hjw, ← List.getElem_dropLast hjd]
      exact List.getElem_mem hjd
    exact hold _ ((routeDecoderType X hs htype).2 _ hmem')

end Route

end SymPlGH.Record.Direct
