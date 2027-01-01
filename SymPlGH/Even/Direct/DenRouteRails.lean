module

public import SymPlGH.Even.Direct.DenRailOrigins
public import SymPlGH.Even.Direct.DenRailExplicit
public import SymPlGH.Even.Direct.Cut.CutTableShapes
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The keys of the route with a rail read explicit words only

Lemma 14.37 (the rails are never selected at a block; the strip of an island
core runs its far word of old letters, a leaf reads old letters, a transport writes its new current), Lemma 14.23.

At the respelled terminal state of the route the stretches of the keys are off the rails (`routeOffFacts`): the cups
close words off the rails (`CupsOffAt`), a read cap off the rail words is on a pure word, hence off the rails
(`PureCapsAt`), the letter of a transport is its new current, the halves of an island strip are its far word, the word
of a leaf is a word of old letters, and the ribbons of the ports are off the rails. So every origin reads explicit words
only or carries no rail (`routeOrigins_explicitOrOff`), and every key whose pieces carry a rail reads explicit words
only (`routeRailKeys_explicit`), at the table of the origins of the tracking elimination, over the compact program
of any positions with sharing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Recipes

/-- **A condition on the cups holding at the addresses of a recipe passes to a weaker one.** -/
theorem cupsIn_of_addresses {P Q : ℕ → Prop} :
    ∀ r : Recipe, r.CupsIn P → (∀ w ∈ r.addresses, P w → Q w) → r.CupsIn Q
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup w, h, hPQ => hPQ w (by simp [Expr.addresses]) h
  | .cap _, _, _ => trivial
  | .comp f g, h, hPQ => ⟨cupsIn_of_addresses f h.1 fun w hw => hPQ w (List.mem_append_left _ hw),
      cupsIn_of_addresses g h.2 fun w hw => hPQ w (List.mem_append_right _ hw)⟩
  | .tensor f g, h, hPQ => ⟨cupsIn_of_addresses f h.1 fun w hw => hPQ w (List.mem_append_left _ hw),
      cupsIn_of_addresses g h.2 fun w hw => hPQ w (List.mem_append_right _ hw)⟩

/-- **A condition on the caps holding at the addresses of a recipe passes to a weaker one.** -/
theorem capsIn_of_addresses {P Q : ℕ → Prop} :
    ∀ r : Recipe, r.CapsIn P → (∀ w ∈ r.addresses, P w → Q w) → r.CapsIn Q
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap w, h, hPQ => hPQ w (by simp [Expr.addresses]) h
  | .comp f g, h, hPQ => ⟨capsIn_of_addresses f h.1 fun w hw => hPQ w (List.mem_append_left _ hw),
      capsIn_of_addresses g h.2 fun w hw => hPQ w (List.mem_append_right _ hw)⟩
  | .tensor f g, h, hPQ => ⟨capsIn_of_addresses f h.1 fun w hw => hPQ w (List.mem_append_left _ hw),
      capsIn_of_addresses g h.2 fun w hw => hPQ w (List.mem_append_right _ hw)⟩

/-- **A pure word which is no rail word is off the rails.** -/
theorem off_of_pure_not_railWord {rail : Letter → Bool} {w : Word} (hp : PureWord rail w)
    (hr : railWord rail w = false) : ∀ a ∈ w, rail a = false := by
  rcases hp with h | h
  · intro a ha
    exfalso
    have hne : w.isEmpty = false := by
      cases w with
      | nil => exact absurd ha List.not_mem_nil
      | cons _ _ => rfl
    have hall : w.all rail = true := List.all_eq_true.mpr h
    simp [railWord, hne, hall] at hr
  · exact h

/-- **Keys of pieces that fit a program carry a rail over a longer compact program exactly when they do over it.** -/
theorem any_pieceHasRail_compactProg {L : ExactFieldPresentation} {R : RecordDatum L} (S : SharedPositions R)
    (P : DecoProgram) (rail : Letter → Bool) :
    ∀ l : List (KeyPiece R), (∀ q ∈ l, PieceFits P q) →
      l.any (pieceHasRail (compactProg S P) rail) = l.any (pieceHasRail P rail)
  | [], _ => rfl
  | q :: l, h => by
      simp only [List.any_cons, pieceHasRail_compactProg S P rail (h q List.mem_cons_self),
        any_pieceHasRail_compactProg S P rail l fun x hx => h x (List.mem_cons_of_mem _ hx)]

end Recipes

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The word of a leaf of an owner of the respelled state of the route is a word of old letters** (Lemma 14.37):
its target at the shape of the leaf. -/
theorem leafWords_route {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) {l s t : ℕ}
    (hc : Expr.coupon l s t ∈ leavesOf r) {b : Bool} (hk : CO l = some (.dl b)) :
    ∀ y ∈ (respellState p).1.1.word t, y.1 ∈ (TT).oldLetters := by
  have hv := vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)
  obtain ⟨v₀, hv₀, r₀, hr₀, c, hc₀, e1, -, e3, -, -⟩ :=
    respell_triple hT.wellFormed.recipes hv hr (triple_of_coupon_mem_leavesOf hc)
  rw [e3.word]
  simp only at e1
  rw [e1] at hk
  obtain ⟨-, -, -, hisl, -⟩ := typed.2.2.2 v₀ hv₀ r₀ hr₀ c hc₀
  obtain ⟨s', hs'⟩ := mem_islandLabels_of_routeCoreOf TT hk
  obtain ⟨Z, hZ, hZeq⟩ := coreShapeAt_of_coreShapeOf (T := TT)
    (types := routeTypes TT (routeKeyData X (routeTyping X)).couponType (routeKeyData X (routeTyping X)).extraTypes)
    (lab := (TT).islandLabel) (routeCoreNodup X (routeTyping X)) hk (hisl s' hs')
  obtain ⟨-, hw2⟩ := Prod.mk.inj hZeq
  rw [hw2]
  exact hZ

/-- **A word of an owner off the rails is off the rails in both orientations of its node.** -/
theorem wordOff_route {p : MacroState} {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) (h : ∀ y ∈ (respellState p).1.1.word a, routeRail X y = false) :
    WordOff (routeDeco X p) (routeRail X) (respellState p) a := by
  have hlt := letters_decoWordAt_route X hr ha
  have htrue : ∀ t ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) a)
      true, routeRail X t.1 = false := by
    intro t ht
    have : t.1 ∈ (respellState p).1.1.word a := by
      rw [← hlt]
      exact List.mem_map_of_mem ht
    exact h _ this
  intro b t ht
  cases b with
  | true => exact htrue t ht
  | false =>
      have hm : t.1 ∈ (decoWordAt ((routeDeco X p).prog (respellState p))
          ((routeDeco X p).raOf (respellState p) a) false).map Prod.fst := List.mem_map_of_mem ht
      rw [letters_decoWordAt_false] at hm
      obtain ⟨u, hu, e⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      rw [← e, routeRail_dual]
      exact htrue u hu

/-- **The stretches of the keys of the owners of the respelled terminal state of the route are off the rails**
(Lemma 14.37): cups and read caps off the rail words on words off the rails, the new
current of a transport, the far word of an island strip, the old letters of a leaf. -/
theorem routeOffFacts {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p) :
    ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      OffFacts (routeTableSide X).NT (routeDeco X p) TL CO (routeRail X) (respellState p) r := by
  intro v r hr
  have wf := hT.wellFormed
  have hv := vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)
  have typed' := MacroState.routeTyped_respell (T := TT) (routeTyping X) wf typed
  have hcups' := hcups.respell wf.recipes
  have hcaps' := hcaps.respell wf.recipes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  refine ⟨cupsIn_of_addresses r (hcups' _ hv r hr) fun w hw h => wordOff_route X hr hw h,
    capsIn_of_addresses r (hcaps' _ hv r hr) fun w hw hpw hrw => wordOff_route X hr hw ?_, ?_, ?_, ?_⟩
  · refine off_of_pure_not_railWord hpw ?_
    have e := routeDeco_word X hv hr hw
    simpa [portWordAt, e] using hrw
  · intro l s t hc _ htl
    have htr := triple_of_coupon_mem_leavesOf hc
    have hta : t ∈ r.addresses := (recipeTriples_addresses r _ htr).2
    obtain ⟨Xw, M, -, hM, -, ht⟩ := (typed'.2.2.2 _ hv r hr _ htr).1 htl
    have hcur : ∀ Y : Word, (routeTyping X).cur (trW (routeTyping X).tr Y M) := by
      intro Y
      induction Y with
      | nil => exact hM
      | cons x Y ih => exact (routeTyping X).cur_closed _ ih x
    have hrail : (routeTyping X).rail = routeRail X := rfl
    have h0 := (routeTyping X).cur_offRail _ (hcur Xw)
    rw [hrail] at h0
    rw [railIn_letters, letters_decoWordAt_route X hr hta]
    simp only at ht
    rw [ht]
    simpa using h0
  · intro l s t hc hl1 hne b hb
    have htr := triple_of_coupon_mem_leavesOf hc
    have hsa : s ∈ r.addresses := (recipeTriples_addresses r _ htr).1
    have hta : t ∈ r.addresses := (recipeTriples_addresses r _ htr).2
    obtain ⟨A, Y, hY, hws, hwt⟩ := stripWords_route X hT typed hr hc hb
    have hlt := letters_decoWordAt_route X hr hta
    have hns : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s)).length = 3 := by
      have h : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s)).length =
          ((respellState p).1.1.word s).length :=
        segsLen_terminal (NT := (routeTableSide X).NT) (rail := routeRail X) hB.segs hv hr hsa
      rw [h, hws]
      rfl
    have hnt : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length =
        Y.length + 3 + Y.length := by
      have h : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length =
          ((respellState p).1.1.word t).length :=
        segsLen_terminal (NT := (routeTableSide X).NT) (rail := routeRail X) hB.segs hv hr hta
      rw [h, hwt]
      simp [enlargedLegWord, WordNode.dualWord]
      omega
    have hZ : (enlargedLegWord A ++ WordNode.dualWord Y).length = Y.length + 3 := by
      simp [enlargedLegWord, WordNode.dualWord]
    have hYr : ∀ y ∈ Y, routeRail X y = false := fun y hy => routeRail_old X y (hY y hy)
    obtain ⟨h1, h2⟩ := any_far_false (Z := enlargedLegWord A ++ WordNode.dualWord Y) hYr (routeRail_dual X)
    have hk : (Y.length + 3 + Y.length - 3) / 2 = Y.length := by omega
    have hk' : Y.length + 3 + Y.length - Y.length = Y.length + 3 := by omega
    rw [hns, hnt, hk, hk']
    refine ⟨?_, ?_⟩
    · rw [railIn_letters, hlt, hwt, Nat.sub_zero]
      exact h1
    · rw [railIn_letters, letters_decoWordAt_false,
        show (fun x : DecoLetter => dualLetter x.1) = dualLetter ∘ Prod.fst from rfl, ← List.map_map, hlt, hwt,
        show Y.length + 3 + Y.length - (Y.length + 3) = Y.length by omega, ← hZ]
      exact h2
  · intro l s t hc _ _ b hb
    have hta : t ∈ r.addresses := (recipeTriples_addresses r _ (triple_of_coupon_mem_leavesOf hc)).2
    exact wordOff_route X hr hta fun y hy => routeRail_old X y (leafWords_route X hT typed hr hc hb y hy)

/-- **Every origin of a key of the respelled terminal state of the route reads explicit words only or carries no
rail** (Lemma 14.37), the ribbons of its ports being off the rails (`hports`). -/
theorem routeOrigins_explicitOrOff {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p)
    (hports : ∀ q vk, portVertex (respellState p) q = some vk → ∀ b,
      ∀ t ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).addrOf (respellState p) q.1) b,
        routeRail X t.1 = false) (hpos : ∀ a, 0 < (RD).readerCount a) (o : KeyOrigin) :
    (∀ q ∈ originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) o,
        ∃ s, q = .inl s) ∨
      (originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)
        o).any (pieceHasRail ((routeDeco X p).prog (respellState p)) (routeRail X)) = false :=
  originPieces_explicitOrOff (routeEx X) hpos (routeOffFacts X hT hprobes typed hlabels hLC hcaps hcups)
    hports o

/-- **Every key of the route whose pieces carry a rail reads explicit words only** (Lemma 14.37),
over the compact program of any positions with sharing: the premise of `noRailSlot_of_explicit` at the route. -/
theorem routeRailKeys_explicit {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p)
    (hports : ∀ q vk, portVertex (respellState p) q = some vk → ∀ b,
      ∀ t ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).addrOf (respellState p) q.1) b,
        routeRail X t.1 = false)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (S : SharedPositions (routeRd X))
    (off : ℕ)
    (hr : ((((finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
        (respellState p)).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
          TL CO (routeRail X) (respellState p) t.2)).lookup off).getD []).any
      (pieceHasRail (compactProg S ((routeDeco X p).prog (respellState p))) (routeRail X)) = true) :
    ∀ q ∈ (((finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
        (respellState p)).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
          TL CO (routeRail X) (respellState p) t.2)).lookup off).getD [], ∃ s, q = .inl s := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X (respellState_terminal TT p hT hprobes)
  rw [lookup_map_snd] at hr ⊢
  cases ho : ((finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.lookup off) with
  | none => rw [ho] at hr; simp at hr
  | some o =>
      rw [ho] at hr
      simp only [Option.map_some, Option.getD_some] at hr ⊢
      rcases routeOrigins_explicitOrOff X hT hprobes typed hlabels hLC hcaps hcups hports hpos o with h | h
      · exact h
      · exfalso
        have hfit : ∀ q ∈ originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X)
            (respellState p) o, PieceFits ((routeDeco X p).prog (respellState p)) q := fun q hq =>
          originPieces_fits (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TL CO
            (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr o q hq
        rw [any_pieceHasRail_compactProg S _ (routeRail X) _ hfit, h] at hr
        exact Bool.false_ne_true hr

end Route

end CutGraph

end SymPlGH.Record.Direct
