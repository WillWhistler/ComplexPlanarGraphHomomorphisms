module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTableKinds
public import SymPlGH.Even.Direct.Route.RouteOwnerTables
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.RecipeCupsOff
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.Route.RouteNodesLive
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.Route.RouteCatalogue
public import SymPlGH.Even.Direct.RecipeRanges
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteNodeLetters

/-!
# The oracle values of an owner of the route are typed

Lemma 14.37, at the typed datum (Section 13 and Lemma 14.37).

At the respelled terminal state of the route every coupon of list `1` of an owner has an entry in the table of the
route (`routeOwner_table_some`): the transports, the strips, the leaves, COPY and the coupons of the island cores at the
words of their shapes. At lifted letters whose rail and strand letters have the trivial permutation and whose dual
letters permute by the inverse, a transport entry and a strip entry read one run from the left lift of their output and
a leaf entry reads the lifts of a leaf on its target word (`routeTable_leafLifts`). The far word of a strip and the
target of a leaf are old words, off the rails, and so is the new current of a transport. So every table of an owner is
typed when its coupon is (`tableTyped_routeOwner`). With the cups and the pure caps off the rails (`turnsOffRails_of`)
and the values of the ends carried by the flow of the owner, the oracle values of the owner satisfy their conditions
(`turnVals_routeOwner`), the premise `hturns` of the owner nodes of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Words of four-letter blocks -/

/-- **Words of blocks `f y, g y, g y, f y` determine the letters `f y`.** -/
theorem map_eq_of_flatMap_four {α β : Type} (f g : α → β) : ∀ Z W : List α,
    (Z.flatMap fun y => [f y, g y, g y, f y]) = (W.flatMap fun y => [f y, g y, g y, f y]) → Z.map f = W.map f
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | z :: Z, w :: W, h => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, -, -, -, h5⟩ := h
      simp only [List.map_cons, h1, map_eq_of_flatMap_four f g Z W h5]

/-! ## The cups and the caps off the rails -/

/-- **The cups and the read caps of a recipe are off the rails** (`TurnsOffRails`) when its cups close words off the
rails, its caps are pure and its words are those of a program `ws0`. -/
theorem turnsOffRails_of {ws ws0 : WordProgram} {ra : ℕ → ℕ} {rail : Letter → Bool} :
    ∀ r : Recipe, (∀ a ∈ r.addresses, ws.word (ra a) = ws0.word a) →
      r.CupsIn (fun w => ∀ a ∈ ws0.word w, rail a = false) → r.PureCaps ws0 rail → TurnsOffRails ws ra rail r
  | .coupon _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup w, hw, hc, _ => by
      show ∀ x ∈ ws.word (ra w), rail x = false
      rw [hw w (by simp [Expr.addresses])]
      exact hc
  | .cap w, hw, _, hp => by
      show railWord rail (portWordAt ws (ra w, false)) = false → ∀ x ∈ ws.word (ra w), rail x = false
      intro hr
      have e := hw w (by simp [Expr.addresses])
      rw [portWordAt_false, e] at hr
      rw [e]
      rcases (hp : PureWord rail (ws0.word w)) with h | h
      · intro x hx
        exfalso
        have hne : ws0.word w ≠ [] := List.ne_nil_of_mem hx
        have : railWord rail (ws0.word w) = true := by
          simp only [railWord, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
            List.all_eq_true]
          exact ⟨hne, h⟩
        rw [hr] at this
        exact absurd this (by decide)
      · exact h
  | .comp f g, hw, hc, hp =>
      ⟨turnsOffRails_of f (fun a ha => hw a (List.mem_append_left _ ha)) hc.1 hp.1,
        turnsOffRails_of g (fun a ha => hw a (List.mem_append_right _ ha)) hc.2 hp.2⟩
  | .tensor f g, hw, hc, hp =>
      ⟨turnsOffRails_of f (fun a ha => hw a (List.mem_append_left _ ha)) hc.1 hp.1,
        turnsOffRails_of g (fun a ha => hw a (List.mem_append_right _ ha)) hc.2 hp.2⟩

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

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "COR" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "LOD" => loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-! ### The entries of the tables of the owners -/

/-- **Every coupon of list `1` of an owner of the respelled terminal state has an entry in the table of the route**
(Lemma 14.37): the transports, the strips and COPY by their shapes, the island core coupons at the words
of their kinds (`listOneEntries_routeCore` at the arguments of the table side of the route). -/
theorem routeOwner_table_some {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hl : (routeTableSide X).NT.listOne c.1 = true) :
    ∃ e, (routeEx X).table c.1
      (portWordAt (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).raOf (respellState p) c.2.1, false))
      (portWordAt (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).raOf (respellState p) c.2.2, false)) = some e := by
  have hT' := respellState_terminal TT p hT hprobes
  have typed' := MacroState.routeTyped_respell TT (routeTyping X) hT.wellFormed typed
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  have hws : ∀ a ∈ r.addresses,
      (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)).word
        ((routeDeco X p).raOf (respellState p) a) = (respellState p).1.1.word a :=
    fun a ha => routeDeco_word X hv hr ha
  obtain ⟨e, he, -⟩ := (routeCouponsAt X (routeTyping X)).listOneEntries_routeCore
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
    (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X))
    (routeLine X (routeTyping X)) ((routeDatumAt X (routeTyping X)).lo ((TT).L.host, false))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRail X) (TT).transportLabel
    (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeDatum_rangeSection X (routeTyping X)) rfl (routeRotTable X (routeTyping X))
    (routeStrands_ne X (routeTyping X))
    (fun s => by cases s; exacts [(routeNames_phys X (routeTyping X)).1, (routeNames_phys X (routeTyping X)).2.1])
    (routeNames_old X (routeTyping X)) (routeLine_old X (routeTyping X))
    ⟨(TT).transportApart.2.1, fun s => ((TT).transportApart.2.2.2.2 s).1⟩ (routeRailIn X (routeTyping X))
    (routeRail_strand X (routeTyping X))
    (fun Y M hY hM => routeTransportEntries X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) Y M hY hM)
    routeStripShape
    (route_strip_entries X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) _
    (route_chart_entries X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (fun s ch hch t ht => (mem_keys_occ (routeKeyData X (routeTyping X))).mpr
      ⟨Or.inr (routeClosureExtra X (routeTyping X) s ch hch), ht⟩)
    (routeCoreNodup X (routeTyping X)) (fun M hM x => routeCur_closed X (routeTyping X) M hM x)
    (routeRail_bankLetter X) (fun _ hM => decide_eq_true hM) (routeShaped_routeTr X typed'.2.2.2)
    (chartTyped_of_shaped _ hT'.oldNodes typed'.2.2.2 _) v hv r hr c hc hl
  rw [portWordAt_false, portWordAt_false, hws _ hs, hws _ ht]
  exact ⟨e, he⟩

/-! ### The lifts read by the entries -/

/-- **An entry of the table of the route off the leaves reads one run from the left lift of its
output** (Lemma 14.37), at lifted letters whose rail and strand letters have the trivial permutation
and whose dual letters permute by
the inverse. -/
theorem routeTable_readsInRun {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL : LiftedLetters RT (routeRd X).letters H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((TT).L.strand s, b)) = 1)
    {l : ℕ} {u v : Word}
    {e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (v.map (routeEx X).letterOf)}
    (he : (routeEx X).table l u v = some e) (hleaf : leafOfCore COR l = false) : ReadsInRunAt TL e :=
  (routeSideTable_lifts (routeCouponsAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) (routeRotIdx X (routeTyping X))
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((TT).L.host, false))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRail X) (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    TL (fun _ _ _ => rfl) (fun _ _ _ => rfl) hσ (fun s => hstrand s true) (fun s => hstrand s false) hmate he).1 hleaf

/-- **A leaf entry of the table of the route reads the lifts of a leaf on its target word** (Lemma 14.37), at lifted
letters whose rail and strand letters have the trivial permutation and whose dual letters permute by the inverse: the
leaf the entry reads is its target word, its read letters being the blocks of the letters of the target. -/
theorem routeTable_leafLifts {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL : LiftedLetters RT (routeRd X).letters H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((TT).L.strand s, b)) = 1)
    {l : ℕ} {sh : Bool} (hk : COR l = some (.dl sh)) {u v : Word}
    {e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (v.map (routeEx X).letterOf)}
    (he : (routeEx X).table l u v = some e) (ρ : H) :
    TL.readLifts ρ e = leafLiftsL (leftLift TL.σ (v.map (routeEx X).letterOf) ρ)
      (v.map fun y => TL.σ ((routeEx X).letterOf y)) := by
  have he' : (routeTableSide X).table l u v = some e := he
  obtain ⟨Z, hZ1, hZ2⟩ := (routeSideTable_lifts (routeCouponsAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) (routeRotIdx X (routeTyping X))
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((TT).L.host, false))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRail X) (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    TL (fun _ _ _ => rfl) (fun _ _ _ => rfl) hσ (fun s => hstrand s true) (fun s => hstrand s false) hmate he').2
    (by simp [leafOfCore, hk])
  have hrl : Expr.readLetters e = v.flatMap fun y => [(routeDatumAt X (routeTyping X)).lo y,
      (routeDatumAt X (routeTyping X)).lo (dualLetter y), (routeDatumAt X (routeTyping X)).lo (dualLetter y),
      (routeDatumAt X (routeTyping X)).lo y] := by
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he'
    exact coreAt_dl_letters (L := (routeLetters X).K) _ he'
  have hZv := map_eq_of_flatMap_four (routeEx X).letterOf (fun y => (routeEx X).letterOf (dualLetter y)) Z v
    (hZ2.symm.trans hrl)
  have hmap : ∀ W : Word, W.map (fun y => TL.σ ((routeEx X).letterOf y)) =
      (W.map (routeEx X).letterOf).map TL.σ := fun W => by
    rw [List.map_map]
    rfl
  have h1 : Z.map (fun y => TL.σ ((routeEx X).letterOf y)) = v.map (fun y => TL.σ ((routeEx X).letterOf y)) := by
    rw [hmap Z, hmap v, hZv]
  exact (hZ1 ρ).trans (congrArg (leafLiftsL (leftLift TL.σ (v.map (routeEx X).letterOf) ρ)) h1)

/-! ### The tables of the owners -/

/-- **Every table of list `1` of an owner of the respelled terminal state of the route is typed when its coupon is**
(Section 13 and Lemma 14.37), at lifted letters whose rail and strand letters have the trivial permutation and whose
dual letters permute by the inverse, for any members `mem` and values `valT` of the ends: the entry of a transport and
of a strip reads one run from the left lift of its output, the entry of a leaf the lifts of a leaf on its target; the
values carry the letters read by the entries; the segments of the words are letters spelling them, a transport writes
its new current and a strip its far word, its source and the dual of the far word, the source being of strand letters;
and the new current of a transport, the far word of a strip and the target of a leaf are off the rails. -/
theorem tableTyped_routeOwner {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (TT).transportLabel COR) p)
    (hLC : LabelComponents TT (routeTableSide X).NT.listOne (letterSrcAt (TT).transportLabel COR) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((TT).L.strand s, b)) = 1)
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
    (valT : (ℕ × ℕ) × Bool → AccTerm) (leaf fr : ℕ → H)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hl : (routeTableSide X).NT.listOne c.1 = true) :
    TableTyped TL (routeEx X) (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
      (routeTableSide X).NT ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p)) mem
      (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
        (TT).transportLabel COR (stripLetterVal (routeDeco X p).segsAt) (respellState p) v) (routeRail X)
      (turnCoords (routeEx X) (letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
          ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K)))
        (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)))
      st tw (compressDeco (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) (respellState p).1.1 valT
      leaf fr c.1 c.2.1 c.2.2 := by
  obtain ⟨l, s, t⟩ := c
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r _ hc
  simp only at hl hs ht ⊢
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  have typed' := MacroState.routeTyped_respell TT (routeTyping X) hT.wellFormed typed
  have hws : ∀ a, (((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a := fun a => word_eraseDecorated _ a
  have hwd : ∀ a ∈ r.addresses,
      (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)).word
        ((routeDeco X p).raOf (respellState p) a) = (respellState p).1.1.word a :=
    fun a ha => routeDeco_word X hv hr ha
  obtain ⟨hW, -, -⟩ := hL.owners v hv r hr
  obtain ⟨-, hRF, -, -⟩ := ownerSegsReaders_route X hT hprobes typed hlabels hLC
    (routeOccTarget_offRail X hT hprobes typed hlabels hshp) (fun _ _ _ _ _ _ => none) v hv r hr
  have hdeco := wordsOK_atom r hW
  obtain ⟨e, he⟩ := routeOwner_table_some X hT hprobes typed hv hr hc hl
  have hnd := routeCoreNodup X (routeTyping X)
  have hLm : l ∈ routeCoreListOne TT (TT).transportLabel (TT).islandLabel := of_decide_eq_true hl
  -- the shapes of the island cores at the owner
  have hshape : ∀ k, COR l = some k →
      coreShapeAt TT (routeTypes TT (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (TT).islandLabel k
        ((respellState p).1.1.word s, (respellState p).1.1.word t) := by
    intro k hk
    rcases listOne_owner_cases TT _ typed'.2.2.2 (fun _ _ _ h => h) hnd hv hr hc hLm with h | ⟨h, -⟩ | ⟨k', hk', hsh⟩
    · rw [show l = (TT).transportLabel from h,
        routeCoreOf_islandLabel_none (TT).transportLabel_not_mem_islandLabels] at hk
      cases hk
    · rw [show l = (TT).L.copy from h,
        routeCoreOf_islandLabel_none (fun s hs => ((TT).apart_of_mem_islandLabels hs).2.1 rfl)] at hk
      cases hk
    · rw [hk] at hk'
      cases hk'
      exact hsh
  -- the entries of the island cores
  have hsl : ∀ l sh us vs e, COR l = some (.sl sh) → (routeTableSide X).table l us vs = some e →
      ∃ F : Word, vs = F ++ (us ++ WordNode.dualWord F) ∧
        Expr.readLetters e = (F ++ WordNode.dualWord F).map (routeDatumAt X (routeTyping X)).lo := by
    intro l sh us vs e hk he
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
    exact coreAt_sl_letters (L := (routeLetters X).K) _ he
  have hdl : ∀ l sh us vs e, COR l = some (.dl sh) → (routeTableSide X).table l us vs = some e →
      Expr.readLetters e = vs.flatMap fun y => [(routeDatumAt X (routeTyping X)).lo y,
        (routeDatumAt X (routeTyping X)).lo (dualLetter y), (routeDatumAt X (routeTyping X)).lo (dualLetter y),
        (routeDatumAt X (routeTyping X)).lo y] := by
    intro l sh us vs e hk he
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hk] at he
    exact coreAt_dl_letters (L := (routeLetters X).K) _ he
  have htr : l = (TT).transportLabel → (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)
      ≠ [] := fun htl => by
    obtain ⟨Xs, μ, ν, -, hb⟩ := hL.transports v hv r hr (l, s, t) hc htl
    rw [hb]
    exact List.cons_ne_nil _ _
  have hstrS : ∀ sh, COR l = some (.sl sh) → ∃ σs,
      (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t) =
        σs ++ ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s) ++ dualSegs σs) :=
    fun sh hk => hL.strips v hv r hr (l, s, t) hc (by simp only [routeStripL, decide_eq_true_eq]; exact ⟨sh, hk⟩)
  have hspell : ∀ a ∈ r.addresses,
      segsLetters (routeEx X).letterOf (compressDeco (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        (segPairs ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a))) =
      ((compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)).word
        ((routeDeco X p).raOf (respellState p) a)).map (routeEx X).letterOf := fun a ha => by
    rw [segsLetters_segPairs, hdeco a ha, hws]
  refine tableTyped_routeTabVOf TL (routeEx X) _ _ _ mem (routeRail X) _ st tw _ _ valT leaf fr hpos _ _ _ _ _
    (respellState p) v hmate hl he ?_ ?_ ?_ ?_ (hRF.len t ht)
    (fun x hx => len_of_segWidth _ _ hws (hRF.one t ht x hx)) (hspell t ht) htr ?_ ?_ ?_ ?_
  · -- a transport reads one run
    intro htl
    refine routeTable_readsInRun X TL hmate hσ hstrand he ?_
    rw [htl]
    simp [leafOfCore, routeCoreOf_islandLabel_none (TT).transportLabel_not_mem_islandLabels]
  · -- a strip reads one run
    intro sh hk
    exact routeTable_readsInRun X TL hmate hσ hstrand he (by simp [leafOfCore, hk])
  · -- a leaf reads the lifts of a leaf on its target
    intro sh hk ρ
    exact routeTable_leafLifts X TL hmate hσ hstrand hk he ρ
  · -- the values carry the letters read by the entries
    intro msIn
    exact lettersRead_routeTabVOf hpos _ _ _ _ _ _ (respellState p) v hws (routeTableSide X).transportTableShape
      (fun _ => rfl) hsl hdl (hdeco s hs) (hdeco t ht) (hone v hv r hr t ht) htr hstrS msIn _ (by simp)
  · -- a strip: the far word, the source of strand letters and the dual of the far word
    intro sh hk
    obtain ⟨σs, hσs⟩ := hstrS sh hk
    refine ⟨σs, hσs, ?_⟩
    obtain ⟨Y, -, hY⟩ := hshape _ hk
    obtain ⟨hY1, -⟩ := Prod.mk.inj hY
    rw [hspell s hs, hwd s hs, hY1]
    simp only [IslandShape.source, enlargedLegWord, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil,
      hstrand, one_mul]
  · -- the new current of a transport is off the rails
    intro htl
    rw [hwd t ht]
    exact (hRF.offTr (l, s, t) hc htl).1
  · -- the far word of a strip and its dual are old letters
    intro sh hk σs hσs i hi hio
    rw [hwd t ht]
    obtain ⟨Y, hold, hY⟩ := hshape _ hk
    obtain ⟨hY1, hY2⟩ := Prod.mk.inj hY
    have hlt : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length =
        ((respellState p).1.1.word t).length := hRF.len t ht
    have hls : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s)).length =
        ((respellState p).1.1.word s).length := hRF.len s hs
    rw [hσs] at hlt
    rw [hY1] at hls
    rw [hY2] at hlt hi ⊢
    simp only [IslandShape.source, IslandShape.target, enlargedLegWord, List.length_append, List.length_cons,
      List.length_nil, length_dualWord, dualSegs, List.length_reverse, List.length_map] at hlt hls hi
    have hσY : σs.length = Y.length := by omega
    refine routeRail_old X _ ?_
    rcases hio with hio | hio
    · have hiY : i < Y.length := by omega
      first | rw [IslandShape.target, List.getD_append _ _ _ _ hiY, List.getD_eq_getElem _ _ hiY] | (rw [IslandShape.target]; dsimp only; rw [List.getD_append _ _ _ _ hiY, List.getD_eq_getElem _ _ hiY])
      exact hold _ (List.getElem_mem hiY)
    · have hj : i - Y.length - 3 < (WordNode.dualWord Y).length := by rw [length_dualWord]; omega
      have e1 : (Y ++ ((enlargedLegWord ((TT).L.strand sh)) ++ WordNode.dualWord Y)).getD i (0, false) =
          (WordNode.dualWord Y).getD (i - Y.length - 3) (0, false) := by
        rw [List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by simp [enlargedLegWord]; omega)]
        congr 1
      first | rw [IslandShape.target, e1, List.getD_eq_getElem _ _ hj] | (rw [IslandShape.target]; dsimp only; rw [e1, List.getD_eq_getElem _ _ hj])
      obtain ⟨b, hb, hba⟩ := mem_dualWord_fst (List.getElem_mem hj)
      rw [← hba]
      exact hold b hb
  · -- the target of a leaf is old
    intro sh hk i hi
    rw [hwd t ht]
    obtain ⟨Z, hold, hZ⟩ := hshape _ hk
    obtain ⟨-, hZ2⟩ := Prod.mk.inj hZ
    rw [hZ2] at hi ⊢
    simp only [IslandShape.target] at hi ⊢
    refine routeRail_old X _ ?_
    rw [List.getD_eq_getElem _ _ hi]
    exact hold _ (List.getElem_mem hi)

/-! ### The oracle values of the owners -/

/-- **The oracle values of an owner of the respelled terminal state of the route satisfy their conditions**
(Lemma 14.37; the premise `hturns` of the owner nodes of the route), read at any right
lift and leaves, at lifted letters whose rail and strand letters have the trivial permutation and whose dual letters
permute by the inverse, when the cups of the owners close words off the rails: the creators of the owner are those of
its recipe, the values of its ends, carried from its anchor values, are carried by its flow, its source is empty, its
cups and read caps are off the rails (its caps being pure) and its tables are typed when their coupons are. -/
theorem turnVals_routeOwner {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (TT).transportLabel COR) p)
    (hLC : LabelComponents TT (routeTableSide X).NT.listOne (letterSrcAt (TT).transportLabel COR) p)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((TT).L.strand s, b)) = 1)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) (ρ : H) (leaf fr : ℕ → H) :
    TurnVals TL (routeEx X) (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
      (routeTableSide X).NT ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p))
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
      (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
        (TT).transportLabel COR (stripLetterVal (routeDeco X p).segsAt) (respellState p) v) (routeRail X)
      (turnCoords (routeEx X) (letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
          ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K)))
        (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)))
      st tw (compressDeco (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)) (respellState p).1.1
      (fun e => (ownerVal (routeTableSide X).NT.listOne (letterSrcAt (TT).transportLabel COR) (routeRail X)
        (routeTableSide X).NT (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
        ((routeDeco X p).segsAt (respellState p)) (respellState p)
        (anchorValue (routeTableSide X).NT.listOne (letterSrcAt (TT).transportLabel COR) (routeRail X)
          (routeTableSide X).NT (respellState p) v r) v r e).eval leaf fr)
      leaf fr ρ r 0 0 [] := by
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hwf := hT.wellFormed.recipes
  have hlen : ∀ a ∈ r.addresses,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length := fun a ha => routeDeco_segs_length X hT hprobes typed hlabels hv hr ha
  obtain ⟨-, hsrc, -⟩ := hL.owners v hv r hr
  have hsrcP : (r.srcPos (respellState p).1.1).length = 0 := by
    rw [← length_segSrc _ _ _ r hlen, hsrc, List.length_nil]
  refine turnVals_of_flow TL (routeEx X) _ _ _ _ _ ((routeDeco X p).memOf (respellState p) v) _ _ _ _ _ st tw _ _ _
    leaf fr r ρ 0 0 [] (hB.segs.words v hv r hr).1 hlen
    (creatorsAt_decoOf _ _ _ _ _ _ _ (respellState p) v r hr)
    (flowLaws_terminal hB.segs (routeEx X) _ hB.coupons hv hr (hB.once v hv r hr)) (by rw [hsrcP]; rfl)
    (fun i hi => by rw [hsrcP] at hi; omega) ?_
    (fun c hc hl => tableTyped_routeOwner X hT hprobes typed hlabels hLC hshp hpos TL hmate hσ hstrand st tw _ _ leaf
      fr hv hr hc hl)
  exact turnsOffRails_of r (fun a ha => routeDeco_word X hv hr ha) (hcups.respell hwf v hv r hr)
    (RouteOwnerShapes.pureCaps_respell hshp hwf v hv r hr)

end Route

end SymPlGH.Record.Direct
