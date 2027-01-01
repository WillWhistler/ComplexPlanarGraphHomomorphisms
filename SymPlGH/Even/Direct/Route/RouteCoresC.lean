module

public import SymPlGH.Even.Direct.Route.RouteIslandCoreWords
public import SymPlGH.Even.Direct.ShapeDecOut
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps

/-!
# The island cores of the decorated replay of the route read their decoder legs on summed letters

For Lemma 14.37 (the island cores, retaining every coordinate in both physical rails; the decoders sit inside the
island cores) and Lemma 14.34 (the cuts and the travelling positions), read at the respelled
terminal state of the route.

An island core with independent leg addresses admits its decoders at addresses of a set holding its addresses
(`islandCoreRK_restrict`). At a typed terminal state of the route with the shapes of the route, the islands of the
respelled owners are respelled island cores at the recipe addresses of the respelled state (`routeDeco_islandsAt`), the
compiled caps at the cap words without cuts are the plain caps (`routeDeco_capPlain`), no cut falls on a cap word
inside an island (`routeDeco_capsUncut`), the bare coupon owners are off list `1` (`routeDeco_bare`), and the
coupons of the respelled owners outside their islands are at labels of no decoder (`routeDeco_decOutR`). The admitted
decoders of the respelled islands compile to decoders whose legs are words of summed letters
(`routeDeco_decSummed`), so the islands translate to island cores with independent leg addresses reading their
decoder legs on summed letters (`routeDeco_islandCores`), and the compiled expression of the decorated replay has its
island cores of that form (`routeDeco_coresC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Restrict

variable {localL stripL leafL closeL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop} {A : ℕ → Prop}

/-- An enlarged root with independent leg addresses admits its decoders at addresses of a set holding its
addresses. -/
theorem enlargedRK_restrict {U : Recipe} (h : EnlargedRK localL stripL leafL decOK U) :
    (∀ a ∈ U.addresses, A a) → EnlargedRK localL stripL leafL (fun d s t => decOK d s t ∧ A s ∧ A t) U := by
  induction h with
  | node hl _ ih => exact fun hA => .node hl (ih fun a ha => hA a (List.mem_append_right _ ha))
  | tensor _ _ ihf ihg =>
    exact fun hA => .tensor (ihf fun a ha => hA a (List.mem_append_left _ ha))
      (ihg fun a ha => hA a (List.mem_append_right _ ha))
  | strip hl _ ih => exact fun hA => .strip hl (ih fun a ha => hA a (by simp [Expr.addresses, ha]))
  | leaf hl => exact fun _ => .leaf hl
  | decLeaf hd hl => exact fun hA => .decLeaf ⟨hd, hA _ (by simp [Expr.addresses]),
      hA _ (by simp [Expr.addresses])⟩ hl

/-- **An island core with independent leg addresses admits its decoders at addresses of a set holding its
addresses.** -/
theorem islandCoreRK_restrict {e : Recipe} (h : IslandCoreRK closeL localL stripL leafL decOK e)
    (hA : ∀ a ∈ e.addresses, A a) :
    IslandCoreRK closeL localL stripL leafL (fun d s t => decOK d s t ∧ A s ∧ A t) e :=
  match e, h with
  | .comp (.coupon _ _ _) _, ⟨hcl, hU⟩ => ⟨hcl, enlargedRK_restrict hU fun a ha => hA a (List.mem_append_right _ ha)⟩

end Restrict

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The island property of the respelled owners of the route**: an island core with independent leg addresses whose
decoders respell decoders of the owners at their words, at recipe addresses of the respelled state. -/
abbrev RouteIslandP (p : MacroState) (e : Recipe) : Prop :=
  IslandCoreRK (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X))
      (coreLeafL (routeIslandKinds X))
      (RespellDecOK ((routeCouponsAt X (routeTyping X)).IslandDecOK (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).transportLabel
        (routeTable X (routeTyping X)).islandLabel p.1.1 id) p.1.1 (respellState p).1.1) e ∧
    ∀ a ∈ e.addresses, a ∈ recipeAddrs (respellState p)

/-- **The cap words of the decorated replay without cuts compile to the plain caps** (Lemma 14.34). -/
theorem routeDeco_capPlain (p : MacroState) (w : ℕ) (hw : (routeDeco X p).cutsAt (respellState p) w = []) :
    decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p) w =
      .cap ((routeDeco X p).raOf (respellState p) w, false) := by
  show cutCap _ _ (((routeDeco X p).cutsAt (respellState p) w).map Prod.snd) = _
  rw [hw]
  rfl

variable {X}

/-- **The bare coupon owners of the respelled state are occurrences off list `1`** (Lemma 14.34). -/
theorem routeDeco_bare {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p) (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ l s t, r = .coupon l s t →
      (routeTableSide X).NT.listOne l = false := by
  have hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length := fun v hv r hr =>
    hT.wellFormed.recipes v hv r hr
  intro v' hv' r' hr' l s t e
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respellRel_owner hwf hv' hr'
  subst e
  cases r with
  | coupon l₀ s₀ t₀ =>
      obtain ⟨rfl, -, -⟩ := hrel
      exact (hs v hv _ hr).1.listOne_of_coupon rfl
  | _ => exact hrel.elim

/-- **No cut of the decorated replay falls on a cap word inside an island of a respelled owner**
(Lemmas 14.34 and 14.37): the caps inside the islands close words of rails, and the cuts of the
circles lie off the rails. -/
theorem routeDeco_capsUncut {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      IslandCapsUncut (coreCloseL (routeIslandKinds X))
        (fun w => (routeDeco X p).cutsAt (respellState p) w = []) r := by
  have hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length := fun v hv r hr =>
    hT.wellFormed.recipes v hv r hr
  have hcap : IslandCapRailsAt (coreCloseL (routeIslandKinds X)) (routeRail X) p := fun v hv r hr =>
    (RouteOwnerShapes.capRails hs v hv r hr).mono_close fun l h => routeIslandClose_owner X h
  have hcap' := islandCapRailsAt_respell hcap hwf
  intro v' hv' r' hr'
  refine islandCapsUncut_of_islandsR ((hcap' v' hv' r' hr').imp fun e he => allCaps_iff.mpr fun w hw => ?_)
  refine List.eq_nil_iff_forall_not_mem.mpr fun c hc => ?_
  exact not_mem_circleCuts_of_rails _ _ (routeRail X) (x := (w, c.1))
    ((allCaps_iff (P := fun w => ∀ a ∈ (respellState p).1.1.word w, routeRail X a = true)).mp he w hw)
    (mem_circleCuts_of_cutsAt hc)

/-- **The islands of the respelled owners of the route are respelled island cores at the recipe addresses of the
respelled state** (Lemma 14.37). -/
theorem routeDeco_islandsAt {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      Expr.IslandsR (coreCloseL (routeIslandKinds X)) (RouteIslandP X p) r := by
  have hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length := fun v hv r hr =>
    hT.wellFormed.recipes v hv r hr
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respellRel_owner hwf hv' hr'
  have h₁ := Expr.islandsR_respell (routeIslandsR X hs (routeOwner_islandDecOK X hT typed hs) v hv r hr) hrel
  have h₂ : Expr.IslandsR (coreCloseL (routeIslandKinds X))
      (fun e => ∀ a ∈ e.addresses, a ∈ recipeAddrs (respellState p)) r' :=
    Expr.islandsR_addresses (TrackW.mem_recipeAddrs_of_vertex (p := respellState p) hv' hr')
  exact (h₁.and h₂).imp fun e ⟨⟨e₀, hc, hr₀⟩, ha⟩ => ⟨islandCoreRK_of_respell hc hr₀, ha⟩

/-- **The coupons of the respelled owners of the route outside their islands are at labels of no decoder**
(Lemma 14.37): the owners have the shapes of the route, and respelling keeps the labels and the island test. -/
theorem routeDeco_decOutR {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      DecOutR (coreCloseL (routeIslandKinds X)) (routeTableSide X).NT r := by
  have hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length := fun v hv r hr =>
    hT.wellFormed.recipes v hv r hr
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respellRel_owner hwf hv' hr'
  exact decOutR_of_respellRel hrel (RouteRecipeShape.decOutR (routeIslandLabelFacts X) (routeDecoder_old X)
    (routeDecoder_transport X) (hs v hv r hr).1)

/-- **The admitted decoders of the respelled islands of the route compile to decoders reading their legs on summed
letters** (Lemmas 14.13 and 14.37): a decoder at copies of the words of a decoder of an owner, at recipe addresses of
the respelled state, is a decoder at the words of the decorated replay, whose leg is a word of rail letters. -/
theorem routeDeco_decSummed {p : MacroState} (d s t : ℕ)
    (h : RespellDecOK ((routeCouponsAt X (routeTyping X)).IslandDecOK (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).transportLabel
        (routeTable X (routeTyping X)).islandLabel p.1.1 id) p.1.1 (respellState p).1.1 d s t)
    (hs' : s ∈ recipeAddrs (respellState p)) (ht' : t ∈ recipeAddrs (respellState p)) :
    ∃ k r, couponExpr (routeTableSide X).NT (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf
        (respellState p)) d ((routeDeco X p).raOf (respellState p) s) ((routeDeco X p).raOf (respellState p) t) =
        decoderExpr k r ∧
      ∀ a ∈ portWordAt (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) (r, false),
        RouteCoupons.routeSm (routeKeyData X (routeTyping X)) ((routeDatumAt X (routeTyping X)).lo a) = true := by
  obtain ⟨s₀, t₀, h₀, cs, ct⟩ := h
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  have h₁ := H.islandDecOK_copy f conj Tb.transportLabel Tb.islandLabel cs ct h₀
  have h₂ := H.islandDecOK_copy f conj Tb.transportLabel Tb.islandLabel
    (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) hs')
    (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) ht') h₁
  exact H.islandDec_routeCore_summed f conj Tb.transportLabel Tb.islandLabel _ id
    (routeDecoderTypes_rail X (routeTyping X)) (routeRailNames X (routeTyping X)) d _ _ h₂

/-- **The respelled islands of the route translate to island cores with independent leg addresses reading their
decoder legs on summed letters** (Lemma 14.37): the coupons of the island cores are of list `1` without fresh
outputs, and the admitted decoders compile to decoders with summed legs (`routeDeco_decSummed`). -/
theorem routeDeco_islandCores (p : MacroState) (e : Recipe) (he : RouteIslandP X p e) :
    IslandCoreCK (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X))
        (coreLeafL (routeIslandKinds X))
        (translateRecipeAt ((routeDeco X p).raOf (respellState p)) (couponExpr (routeTableSide X).NT
          (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))) e) ∧
      EnlargedLegsC (RouteCoupons.routeSm (routeKeyData X (routeTyping X))) (routeDatumAt X (routeTyping X)).lo
        (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        (translateRecipeAt ((routeDeco X p).raOf (respellState p)) (couponExpr (routeTableSide X).NT
          (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))) e) := by
  have hk := islandCoreRK_restrict he.1 he.2
  refine ⟨islandCoreCK_translate _ _ _ (fun l hl => (routeIslandClass_listOne X hl).1)
      (fun l hl => (routeIslandClass_listOne X hl).2) (fun d s t h => ?_) hk,
    enlargedLegsC_islandCore_translate _ _ _ _ _ (fun l hl => (routeIslandClass_listOne X hl).1)
      (fun l hl => (routeIslandClass_listOne X hl).2) (fun d s t h => routeDeco_decSummed d s t h.1 h.2.1 h.2.2) hk⟩
  obtain ⟨k, r, h₁, -⟩ := routeDeco_decSummed d s t h.1 h.2.1 h.2.2
  exact ⟨k, r, h₁⟩

/-- **The compiled expression of the decorated replay of the route has its island cores with independent leg
addresses reading their decoder legs on summed letters** (Lemmas 14.34 and 14.37): at the respelled
terminal state of a typed state with the shapes of the route, every composite passing the island test in the compiled
expression with the readers at the cuts is the translation of a respelled island core of an owner. -/
theorem routeDeco_coresC {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    CExpr.CoresC (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X))
      (coreLeafL (routeIslandKinds X)) (RouteCoupons.routeSm (routeKeyData X (routeTyping X)))
      (routeDatumAt X (routeTyping X)).lo
      (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
      (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) :=
  CExpr.coresC_of_occurs (islandsC_compressReplayC (coreCloseL (routeIslandKinds X)) (routeCompileX X)
    (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf
    (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)
    (routeTableSide_listOneNode X) (fun w => cTableFree_cutCap _ _ _) (routeDeco_capPlain X p)
    (routeDeco_bare hT hs) (routeDeco_capsUncut hT hs) (fun l hl => (routeIslandClass_listOne X (Or.inl hl)).2)
    (routeDeco_islandsAt hT typed hs) fun e he _ => routeDeco_islandCores p e he)

end Route

end SymPlGH.Record.Direct
