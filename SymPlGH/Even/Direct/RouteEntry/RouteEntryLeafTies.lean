module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryIslandForms
public import SymPlGH.Even.Direct.Route.RouteLeafTies
public import SymPlGH.Even.Direct.Route.RouteCoresC
public import SymPlGH.Even.Direct.Route.RouteFamCore

/-!
# The leg words of the leaves of the expression of the walk of the route

Lemma 14.37 (a decoder reads its old input word, then its physical leg),
Lemma 14.37.

A recipe in the enlarged form reading one leg word at addresses where a word program reads the words of the recipe
translates to an expression with tied leg words (`enlargedCT_translateOn`, `islandCoreCT_translateOn`), and tied leg
words are kept with the ports moved to ports of a second program carrying their words (`enlargedCT_mapAddr`,
`islandCoreCT_mapAddr`, `CExpr.IslandsCT.mapAddr`). At the respelled terminal state of a typed state with the shapes of
the route, the islands of the respelled owners are respelled island cores, so the compiled expression of the
decorated replay has its island cores with tied leg words (`routeDeco_islandsCT`). The leaf labels of the route are
not the transport (`routeLeafL_ne_transport`), the tables other than the transport lie inside the island cores, and so
every leaf of the expression of the walk of the route has tied leg words (`routeEntry_hties`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section TranslateOn

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop}
  (NT : NodeTables S) {ws ws' : WordProgram} (ra : ℕ → ℕ) {A : ℕ → Prop}

/-- **A recipe in the enlarged form reading one leg word translates to an expression with tied leg words** at
addresses `ra` of a word program reading the words of the recipe at the addresses of a set holding its addresses, its
coupons being of list `1` without fresh outputs and its decoders compiling to decoders. -/
theorem enlargedCT_translateOn (hra : ∀ a, A a → ws.word (ra a) = ws'.word a)
    (hone : ∀ l, localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, localL l = true ∨ stripL l = true ∨ leafL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt,
      b = false)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r)
    {e : Recipe} (h : EnlargedRT localL stripL leafL decOK ws' e) :
    (∀ a ∈ e.addresses, A a) → EnlargedCT localL stripL leafL ws (translateRecipeAt ra (couponExpr NT ws) e) := by
  have hc : ∀ l s t, localL l = true ∨ stripL l = true ∨ leafL l = true →
      couponExpr NT ws l s t = .table l (s, false) (t, false) := fun l s t h =>
    couponExpr_of_none (hone l h) (freshReadOf_eq_none (hfresh l h))
  induction h with
  | node hl _ ih =>
      intro hA
      simp only [translateRecipeAt, hc _ _ _ (Or.inl hl)]
      exact .node hl (ih fun a ha => hA a (List.mem_append_right _ ha))
  | tensor _ _ ihf ihg =>
      intro hA
      simp only [translateRecipeAt]
      exact .tensor (ihf fun a ha => hA a (List.mem_append_left _ ha))
        (ihg fun a ha => hA a (List.mem_append_right _ ha))
  | strip hl _ ih =>
      intro hA
      simp only [translateRecipeAt, hc _ _ _ (Or.inr (Or.inl hl))]
      exact .strip hl (ih fun a ha => hA a (by simp [Expr.addresses, ha]))
  | leaf hl =>
      intro _
      simp only [translateRecipeAt, hc _ _ _ (Or.inr (Or.inr hl))]
      exact .leaf hl
  | @decLeaf _ _ _ ds ds' _ _ _ _ _ _ _ hd hl hw =>
      intro hA
      have h₁ : ws.word (ra ds) = ws'.word ds := hra ds (hA ds (by simp [Expr.addresses]))
      have h₂ : ws.word (ra ds') = ws'.word ds' := hra ds' (hA ds' (by simp [Expr.addresses]))
      obtain ⟨k, r, hk⟩ := hdec _ _ _ hd
      simp only [translateRecipeAt, hk, hc _ _ _ (Or.inr (Or.inr hl))]
      refine .decLeaf hl ?_
      simp only [portWordAt, Bool.false_eq_true, ite_false, h₁, h₂, hw]

/-- **An island core recipe reading one leg word translates to an island core with tied leg words** at addresses
where the word program reads the words of the recipe. -/
theorem islandCoreCT_translateOn (hra : ∀ a, A a → ws.word (ra a) = ws'.word a)
    (hone : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true →
      ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r)
    {e : Recipe} (h : IslandCoreRT closeL localL stripL leafL decOK ws' e) (hA : ∀ a ∈ e.addresses, A a) :
    IslandCoreCT closeL localL stripL leafL ws (translateRecipeAt ra (couponExpr NT ws) e) := by
  cases e with
  | comp f U =>
      cases f with
      | coupon l s t =>
          obtain ⟨hl, hU⟩ := h
          simp only [translateRecipeAt, couponExpr_of_none (hone _ (Or.inl hl))
            (freshReadOf_eq_none (hfresh _ (Or.inl hl)))]
          exact ⟨hl, enlargedCT_translateOn NT ra hra (fun l h => hone l (Or.inr h))
            (fun l h => hfresh l (Or.inr h)) hdec hU fun a ha => hA a (List.mem_append_right _ ha)⟩
      | _ => exact False.elim h
  | _ => exact False.elim h

end TranslateOn

section MapAddr

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool}
  {closeL localL stripL leafL : ℕ → Bool}

/-- **An enlarged root with tied leg words keeps them with its ports moved** to ports of a second program carrying
their words, the moves keeping the orientations. -/
theorem enlargedCT_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) {U : CExpr S}
    (hU : EnlargedCT localL stripL leafL ws U) :
    U.PortsMoved ws ws' f → EnlargedCT localL stripL leafL ws' (U.mapAddr f) := by
  induction hU with
  | node hl _ ih => exact fun hm => .node hl (ih hm.2)
  | tensor _ _ ihf ihg => exact fun hm => .tensor (ihf hm.1) (ihg hm.2)
  | strip hl _ ih => exact fun hm => .strip hl (ih hm.2.2.1)
  | leaf hl => exact fun _ => .leaf hl
  | @decLeaf k r _ _ _ ds ds' _ _ _ _ hl ht =>
      intro hm
      have hds : portWordAt ws' (f ds) = portWordAt ws ds := hm.1.2.1.1.2
      have hds' : portWordAt ws' (f ds') = portWordAt ws ds' := hm.1.2.1.2.2.1
      simp only [CExpr.mapAddr]
      rw [decoderExpr_mapAddr hf k r]
      refine .decLeaf hl ?_
      rw [hds, hds']
      exact ht

/-- **An island core with tied leg words keeps them with its ports moved.** -/
theorem islandCoreCT_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) {J : CExpr S}
    (hJ : IslandCoreCT closeL localL stripL leafL ws J) (hm : J.PortsMoved ws ws' f) :
    IslandCoreCT closeL localL stripL leafL ws' (J.mapAddr f) :=
  match J, hJ, hm with
  | .comp (.table _ _ _) _, ⟨hcl, hU⟩, hm => ⟨hcl, enlargedCT_mapAddr hf hU hm.2⟩

/-- **The island cores of an expression keep their tied leg words with its ports moved** to ports of a second program
carrying their words (Lemma 14.37). -/
theorem CExpr.IslandsCT.mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) {c : CExpr S}
    (hc : CExpr.IslandsCT closeL localL stripL leafL ws c) (hm : c.PortsMoved ws ws' f) :
    CExpr.IslandsCT closeL localL stripL leafL ws' (c.mapAddr f) := by
  unfold CExpr.IslandsCT at hc ⊢
  intro J hJ hi
  obtain ⟨J₀, h₀, rfl⟩ := cOccurs_mapAddr_inv f c hJ
  rw [isIslandC_mapAddr] at hi
  exact islandCoreCT_mapAddr hf (hc J₀ h₀ hi) (hm.of_occurs h₀)

end MapAddr

section Deco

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

/-- **The leaf labels of the island cores of the route are not the transport** (Lemma 14.37). -/
theorem routeLeafL_ne_transport {l : ℕ} (h : coreLeafL (routeIslandKinds X) l = true) :
    decide (l ≠ (routeTable X (routeTyping X)).transportLabel) = true := by
  unfold coreLeafL at h
  cases hk : routeIslandKinds X l with
  | none =>
      rw [hk] at h
      exact absurd h (by simp)
  | some k =>
      obtain ⟨-, sh, rfl⟩ := routeCoreOf_some X hk
      simpa using (routeTable X (routeTyping X)).islandLabel_ne_transportLabel sh

/-- **The compiled expression of the decorated replay of the route has its island cores with tied leg words**
(Lemma 14.37): at the respelled terminal state of a typed state with the shapes of the
route, every composite passing the island test is the translation of a respelled island core of an owner, whose two
leg addresses at each decoder leaf are copies of one leg (`islandCoreRT_of_respell`), at recipe addresses of the
respelled state, where the words of the decorated replay are the recipe words. -/
theorem routeDeco_islandsCT {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    CExpr.IslandsCT (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X))
      (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (routeDecoWords X p) (routeDecoExpr X p) := by
  set p' := respellState p
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  have hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length := fun v hv r hr =>
    hT.wellFormed.recipes v hv r hr
  set decOK₀ := H.IslandDecOK f conj Tb.transportLabel Tb.islandLabel p.1.1 id
  have hown : ∀ v ∈ p'.1.2.2, ∀ r, v.1 = .inr r → Expr.IslandsR (coreCloseL (routeIslandKinds X))
      (fun e => IslandCoreRT (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X))
        (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (RespellDecOK decOK₀ p.1.1 p'.1.1)
        p'.1.1 e ∧ ∀ a ∈ e.addresses, a ∈ recipeAddrs p') r := by
    intro v' hv' r' hr'
    obtain ⟨v, hv, r, hr, hrel⟩ := exists_respellRel_owner hwf hv' hr'
    have h₁ := Expr.islandsR_respell (routeIslandsR X hs (routeOwner_islandDecOK X hT typed hs) v hv r hr) hrel
    have h₃ : Expr.IslandsR (coreCloseL (routeIslandKinds X)) (fun e => ∀ a ∈ e.addresses, a ∈ recipeAddrs p') r' :=
      Expr.islandsR_addresses (TrackW.mem_recipeAddrs_of_vertex (p := p') hv' hr')
    exact (h₁.and h₃).imp fun e ⟨⟨e₀, hc, hr₀⟩, ha⟩ => ⟨islandCoreRT_of_respell hc hr₀, ha⟩
  unfold CExpr.IslandsCT
  intro J hJ hi
  exact islandsC_compressReplayC (Q := IslandCoreCT (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X))
      (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (routeDecoWords X p))
    (coreCloseL (routeIslandKinds X)) (routeCompileX X) (routeTableSide X).NT Tb
    (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (decoCapOf (routeTableSide X).NT (routeDeco X p)) p' (routeTableSide_listOneNode X)
    (fun w => cTableFree_cutCap _ _ _) (routeDeco_capPlain X p) (routeDeco_bare hT hs) (routeDeco_capsUncut hT hs)
    (fun l hl => (routeIslandClass_listOne X (Or.inl hl)).2) hown (fun e he _ =>
      islandCoreCT_translateOn (routeTableSide X).NT ((routeDeco X p).raOf p') (A := fun a => a ∈ recipeAddrs p')
        (fun a ha => words_derivedRa (fun _ => routeRecipeDatum X p) p' ha)
        (fun l hl => (routeIslandClass_listOne X hl).1) (fun l hl => (routeIslandClass_listOne X hl).2)
        (fun d s t h => by
          obtain ⟨k, r, h₁, -⟩ := routeDeco_decSummed d s t h.1 h.2.1 h.2.2
          exact ⟨k, r, h₁⟩)
        (islandCoreRT_restrict he.1 he.2) he.2) J hJ hi

end Deco

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The island data of the route at the final states of the replay. -/
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn CExpr.PortsMoved
  SymPlGH.Complexity.Structured.Program.restrictInput
  fieldedCheckerboardReplayProgram

/-- **Every leaf of the expression of the walk of the route reached from its root has tied leg words**
(Lemma 14.37): the expression is the compiled expression of the respelled final state with its ports moved to the
compressed program of the walk (`routeExpr_decoFinalW`, `routeEnv_hc`), whose island cores have tied leg words
(`routeDeco_islandsCT`), and its tables other than the transport lie inside its island cores
(`routeEntry_coreTablesIn`), the leaf labels not being the transport. The hypothesis `hties` of
`routeIslPL_walk_routeCRW`. -/
theorem routeEntry_hties (x : Input D) :
    ∀ s q v, EvenProg.SubAt (𝐜𝐟 x) 0 0 s q v → isLeafC (𝐃ᵢ).leafL s = true →
      LeafTie (eraseDecorated (𝐏𝐟 x)) s := by
  have he : 𝐜𝐟 x = (routeDecoExpr X (((routeDesignAt X d Cp finite).replay.run x).1)).mapAddr
      (fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
        finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
        (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnvS X d Cp finite x))
        (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) := by
    unfold routeFamCf
    exact routeExpr_decoFinalW X ((routeDesignAt X d Cp finite).replay.run x).1 𝐡𝐩 _
  have hm := routeEnv_hc X d Cp finite x
  have hI0 := (routeDeco_islandsCT X (routeFinal_terminal X d Cp finite x) (routeFinal_typed X d Cp finite x)
      (route_shapes_at X d Cp finite x)).mapAddr (ws' := eraseDecorated (𝐏𝐟 x))
    (f := fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
        finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
        (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1) (routeEnvS X d Cp finite x))
        (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) (fun _ => rfl)
      (by kernel_exact hm)
  have hI : CExpr.IslandsCT (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X))
      (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) := by
    rw [he]
    kernel_exact hI0
  have hT : CExpr.CoreTablesIn (fun l => decide (l ≠ (routeTable X (routeTyping X)).transportLabel))
      (isIslandC (coreCloseL (routeIslandKinds X))) (𝐜𝐟 x) := by
    unfold routeFamCf
    exact routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite x) (route_shapes_at X d Cp finite x) _ _
  exact leafTies_subAt (fun l h => routeLeafL_ne_transport X h) hI hT

end Route

end SymPlGH.Record.Direct
