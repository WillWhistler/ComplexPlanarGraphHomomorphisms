module

public import SymPlGH.Even.Direct.Lifted.LiftedPermsUntw
public import SymPlGH.Even.Direct.Route.RouteSegWords
public import SymPlGH.Even.Direct.NodeCover
public import SymPlGH.Even.Direct.RecipeLettersCut
public import SymPlGH.Even.Direct.OwnerJunction

/-!
# The permutations of the words of the route's nodes compose

Section 14, read at the lifts (Section 13). A coupon node of the route reads
an occurrence whose output is the word of its row; an owner reads its recipe with compiled caps, typed by segments, so
its letters compose and it outputs the word of its row (`letters_recipeC_cuts`, the ribbons spelling their words);
its leaves are untwisted when its tables are. The reads of the strand starts cut the words of their ports
(`routeDeco_readCuts`). So the permutations of the words of every node of the route compose (`routeNodes_permsL`), the
premise `hperm` of `compatZ_routeS`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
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
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
  {inProgram outP : CExpr (routeRd X).signature → H}

/-- **The permutations of the words of every node of the route compose** (Section 13): when the permutations
of the two sides of every expression are those of its letters, the coupon nodes read occurrences outputting the words
of their rows, and the compiled recipes of the owners have untwisted leaves. -/
theorem routeNodes_permsL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hin : ∀ c, inProgram c = wordPerm TL.σ (inLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false ∧
      ∃ k, (routeTableSide X).NT.occNode l (rowWord ((routeDeco X p).words (respellState p))
          ((routeDeco X p).addrOf (respellState p)) v.2) = some k ∧
        (routeRd X).signature.output k = (rowWord ((routeDeco X p).words (respellState p))
          ((routeDeco X p).addrOf (respellState p)) v.2).map (routeEx X).letterOf)
    (huntw : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      LeavesUntwisted TL (routeEx X) ((routeDeco X p).words (respellState p))
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r)) :
    ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v) := by
  intro v hv
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, (((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a := fun a => word_eraseDecorated _ a
  have he0 : portWordAt ((routeDeco X p).words (respellState p))
      (((routeDeco X p).progOf (respellState p)).length, false) = [] :=
    portWordAt_empty (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)
      fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1
  have hpieces := fun st hst (_ : readPort (readEnd ((routeDeco X p).prog (respellState p))) st ∈ v.2) =>
    routeDeco_readCuts X hT hprobes st hst
  cases hv1 : v.1 with
  | inl l =>
      obtain ⟨hL1, k, hk, hok⟩ := hcoupon v hv l hv1
      unfold nodeExprReadsC
      erw [nodeExprC_coupon (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (respellState p) v l k hv1 hL1 hk]
      exact permsL_withReads_occExpr TL (routeEx X) _ _ _ _ _ v.2 hin hout he0 _ k hpieces hok
  | inr r =>
      obtain ⟨hW, -, htgt⟩ := hL.owners v hv r hv1
      have hlet := letters_recipeC_cuts (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
        ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).prog (respellState p)) (routeEx X) _ hws
        (fun _ => rfl) r hW
      have hc : outLettersC (routeEx X) ((routeDeco X p).words (respellState p))
          (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
            ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r) =
          (rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p)) v.2).map
            (routeEx X).letterOf := by
        refine hlet.2.1.trans ?_
        rw [segDecoWord_congr_key _ htgt]
        exact segDecoWord_ports (routeEx X) _ _ _ _ hws v.2 (fun q hq => hL.ribbons v hv q hq)
      unfold nodeExprReadsC
      erw [nodeExprC_owner (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (respellState p) v r hv1]
      exact permsL_withReads TL (routeEx X) _ _ _ _ _ v.2 hin hout he0 _ _ hpieces hc hlet.2.2 (huntw v hv r hv1)

end Route

end SymPlGH.Record.Direct
