module

public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Typed.TypedNodeStrands
public import SymPlGH.Even.Direct.Replay.ReplayOracleStripBase
public import SymPlGH.Even.Direct.Degree.DegreeTwoHistoryA

/-!
# The table nodes of the owners of the route have entries

Lemma 14.37.

The table nodes of the expression of an owner are its coupons of list `1` at the addresses of their words
(`mem_tableNodesT_recipeC`): its caps hold no table. At a shaped state every coupon of list `1` of an owner has an entry
in the table of the table side of the route (`EvenTableSide.ofRoute_entries`, from `listOneEntries_routeCore`). At the
respelled terminal state of the route the words of the decorated replay at the addresses of the owners are the words
of the state, so every table node of an owner has an entry (`routeOwner_tableEntries`); a leaf reads a word of old
letters, none a rail letter of the catalogue (`routeOwner_leafOffRails`); and a transport reads a current of the
typing of the route at the end of its input word (`routeOwner_transportCur`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.GHStatement FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The table nodes of an owner -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The table nodes of an expression are its strip tables at the test `true`.** -/
theorem tableNodesT_eq_stripTables : ∀ c : CExpr R.signature,
    CExpr.tableNodesT c = stripTables (fun _ => true) c
  | .table l s t => by rw [stripTables_table]; rfl
  | .comp f g => by
      rw [stripTables_comp, CExpr.tableNodesT, tableNodesT_eq_stripTables f, tableNodesT_eq_stripTables g]
  | .tensor f g => by
      rw [stripTables_tensor, CExpr.tableNodesT, tableNodesT_eq_stripTables f, tableNodesT_eq_stripTables g]
  | .occ _ => by simp [CExpr.tableNodesT, stripTables, stripEntries]
  | .read _ => by simp [CExpr.tableNodesT, stripTables, stripEntries]
  | .select _ => by simp [CExpr.tableNodesT, stripTables, stripEntries]
  | .identity _ => by simp [CExpr.tableNodesT, stripTables, stripEntries]
  | .cup _ => by simp [CExpr.tableNodesT, stripTables, stripEntries]
  | .cap _ => by simp [CExpr.tableNodesT, stripTables, stripEntries]

/-- **The table nodes of the expression of a recipe are its coupons of list `1`** at the addresses of their words. -/
theorem mem_tableNodesT_recipeC (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (r : Recipe) {x : ℕ × (ℕ × Bool) × (ℕ × Bool)}
    (hx : x ∈ CExpr.tableNodesT (recipeC NT ws ra cutsAt r)) :
    ∃ c ∈ recipeTriples r, NT.listOne c.1 = true ∧ x = (c.1, (ra c.2.1, false), (ra c.2.2, false)) := by
  rw [tableNodesT_eq_stripTables, recipeC,
    stripTables_translateRecipeCut (fun _ => true) NT ws ra _ (fun w => tableFree_cutCap _ _ _) r,
    List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  unfold couponStrip at hx
  split_ifs at hx with h
  · simp only [Bool.and_true] at h
    exact ⟨c, hc, h, List.mem_singleton.mp hx⟩
  · exact absurd hx List.not_mem_nil

end Nodes

/-! ## The entries of a shaped state -/

section OfRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {Lm : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Tm : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData Lm) (DR : NativeBankShoreData Tm)
  (Ce : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **At a shaped state every coupon of list `1` of an owner has an entry in the table of the table side**
(Lemma 14.37): the strips, the transports and the charts by their shapes, the island core coupons
at the types of their labels (`listOneEntries_routeCore`). -/
theorem EvenTableSide.ofRoute_entries (L : ExactFieldPresentation) [StarRing L.K]
    (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (ι_emb : ∀ z, L.complexEmbedding (ι z) = D.presentation.field.complexEmbedding z)
    (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))
    (sqrtQ : L.K) (sqrtQ_sq : sqrtQ ^ 2 = (q : L.K))
    (T : ReplayTable L.K) (keyOf : ℕ → EntranceTableKey D period phasePeriod DL DR)
    (oldLetters_keys : ∀ x ∈ T.oldLetters, tableLetterIndex D DL DR (keyOf x) = x)
    (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K)
    (current : ℕ → List D.residuePalette.PortCurrent) (κ : RouteKeyData (K := L.K))
    (codeWord : ℕ → List Bool) (codeCurrent : ℕ → List D.residuePalette.PortCurrent)
    (codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K)
    (actual : ReplayTable.ActualFor D.residuePalette ι.toRingHom T fine embed current κ.couponType codeWord
      codeCurrent codeEmbed)
    (fine_key : ∀ x ∈ T.oldLetters, fine x = List.ofFn (entranceTableSegment D DL DR Ce (keyOf x)).word)
    (current_key : ∀ x ∈ T.oldLetters, current x = List.ofFn (entranceTableSegment D DL DR Ce (keyOf x)).currents)
    (old : ∀ x ∈ T.oldLetters, x ∈ κ.names)
    (phys : T.L.strandL ∈ κ.names ∧ T.L.strandR ∈ κ.names ∧ T.L.host ∈ κ.names) (nodup : κ.names.Nodup)
    (C : EvenDatumCore L.K L.complexEmbedding κ.names T.alphabet.dim) (H : RouteCoupons κ (T := T) C)
    (f : ℂ → L.K) (conj : L.K →+* L.K) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (rail : Letter → Bool) (railIn : ∀ a, rail a = true → RouteCoupons.nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters)
    (railStrand : ∀ s, rail (T.L.strand s, true) = true) (hLR : T.L.strandL ≠ T.L.strandR)
    (cur : ℕ → Prop) (cur_closed : ∀ M, cur M → ∀ x : Letter, cur (routeTr κ x M))
    (cur_offRail : ∀ M, cur M → rail (M, false) = false) (curKey : ∀ M, cur M → κ.isCurrent M = true)
    (stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (stripShape : Bool → Word → Word → Prop)
    (stripEntries : ∀ s u v, stripShape s u v → ∃ e, stripAt s u v = some e ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon (T.strip s) u v))
    (rotIdx : Bool → Letter → Fin C.coupons)
    (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
    (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
    (rotTable : ∀ s, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx s z) o i = rotRailEntry T s z o i)
    (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
    (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    (closureExtra : ∀ s, ∀ ch ∈ T.charts s, T.islandLabel (.cl (T.L.strand s) 0 ch) ∈ κ.extraLabels)
    (coreNodup : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (transportEntries : ∀ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) → cur M →
      T.alphabet.coupon T.transportLabel (X ++ [(M, false)]) ((trW (routeTr κ) X M, false) :: X) =
        transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (RouteCoupons.leafE (κ := κ))
          X M)
    (chartAt : ℕ → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (chartEntries : ∀ s, ∀ l ∈ T.charts s, ∀ u v, (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l →
      ∃ e, chartAt l u v = some e ∧
        MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon l u v))
    (block : ℕ → ℕ → D.presentation.field.K) (field : Bool → ℕ → ℕ → D.presentation.field.K)
    (entrance : EntranceCoupons T ι.toRingHom block field) (folded : T.FoldedExtraction) {p : MacroState}
    (shaped : p.ListOneShaped T T.transportLabel (routeTr κ) rail stripShape
      (coreShapeOf T (routeTypes T κ.couponType κ.extraTypes) T.islandLabel) cur)
    (charted : ∀ c ∈ macroTypedCoupons p.1, ∀ s, c.1 ∈ T.charts s → c.2 ∈ routeTypes T κ.couponType κ.extraTypes c.1)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {recipe : Recipe} (hr : v.1 = .inr recipe) {c : ℕ × ℕ × ℕ}
    (hcm : c ∈ recipeTriples recipe)
    (hlo : (EvenTableSide.ofRoute D DL DR Ce L ι ι_emb star_emb sqrtQ sqrtQ_sq T keyOf oldLetters_keys fine embed
        current κ codeWord codeCurrent codeEmbed actual fine_key current_key old phys nodup C H f conj hf hc rail railIn
        railStrand hLR cur cur_closed cur_offRail curKey stripAt stripShape stripEntries rotIdx rotIn rotOut rotTable
        line ℓ₀ lineOld closureExtra coreNodup transportEntries chartAt chartEntries block field entrance
        folded).NT.listOne c.1 = true) :
      ∃ e, (EvenTableSide.ofRoute D DL DR Ce L ι ι_emb star_emb sqrtQ sqrtQ_sq T keyOf oldLetters_keys fine embed
        current κ codeWord codeCurrent codeEmbed actual fine_key current_key old phys nodup C H f conj hf hc rail railIn
        railStrand hLR cur cur_closed cur_offRail curKey stripAt stripShape stripEntries rotIdx rotIn rotOut rotTable
        line ℓ₀ lineOld closureExtra coreNodup transportEntries chartAt chartEntries block field entrance folded).table
        c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some e :=
  (H.listOneEntries_routeCore f conj nodup rotIdx rotIn rotOut line ℓ₀ chartAt rail T.transportLabel stripAt hf rfl
    rotTable hLR (fun s => by cases s; exacts [phys.1, phys.2.1]) old lineOld
    ⟨T.transportApart.2.1, fun s => (T.transportApart.2.2.2.2 s).1⟩ railIn railStrand transportEntries stripShape
    stripEntries _ chartEntries
    (fun s ch hch t ht => (mem_keys_occ κ).mpr ⟨Or.inr (closureExtra s ch hch), ht⟩) coreNodup cur_closed
    cur_offRail curKey shaped charted v hv recipe hr c hcm hlo).imp fun _ h => h.1

end OfRoute

/-! ## The owners of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every coupon of list `1` of an owner of the respelled terminal state of the route has a table entry**
(Lemma 14.37), at the words of the respelled state. -/
theorem routeTableSide_entries_respell {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true →
      ∃ e, (routeTableSide X).table c.1 ((respellState p).1.1.word c.2.1) ((respellState p).1.1.word c.2.2) =
        some e := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  intro v hv r hr c hc hL
  exact EvenTableSide.ofRoute_entries D DL DR C (shaped := routeShaped_routeTr X typed'.2.2.2)
    (charted := chartTyped_of_shaped _ hT'.oldNodes typed'.2.2.2 _) (hv := hv) (hr := hr) (hcm := hc) (hlo := hL) ..

/-- The address of a coupon of an owner is a recipe word of the state. -/
theorem mem_recipeAddrs_of_triple {p : MacroState} {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) :
    c.2.1 ∈ recipeAddrs p ∧ c.2.2 ∈ recipeAddrs p := by
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  unfold recipeAddrs
  simp only [List.mem_dedup, List.mem_flatMap]
  exact ⟨⟨v, hv, by rw [hr]; exact hs⟩, ⟨v, hv, by rw [hr]; exact ht⟩⟩

/-- **The table nodes of an owner of the respelled terminal state of the route read their coupons**
(Lemma 14.34): each is a coupon of list `1` of the owner, at the words of the respelled state. -/
theorem routeOwner_tableNode {p : MacroState} {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {x : ℕ × (ℕ × Bool) × (ℕ × Bool)}
    (hx : x ∈ CExpr.tableNodesT (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r)) :
    ∃ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = true ∧ x.1 = c.1 ∧
      portWordAt ((routeDeco X p).words (respellState p)) x.2.1 = (respellState p).1.1.word c.2.1 ∧
      portWordAt ((routeDeco X p).words (respellState p)) x.2.2 = (respellState p).1.1.word c.2.2 := by
  obtain ⟨c, hc, hL, rfl⟩ := mem_tableNodesT_recipeC _ _ _ _ r hx
  obtain ⟨hs, ht⟩ := mem_recipeAddrs_of_triple hv hr hc
  exact ⟨c, hc, hL, rfl, words_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) hs,
    words_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) ht⟩

/-- **Every table node of an owner of the respelled terminal state of the route has an entry** (Lemma 14.37): the
premise `hent` of the links of the tables at the lifts. -/
theorem routeOwner_tableEntries {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) {v : MacroVertex}
    (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ x ∈ CExpr.tableNodesT (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r),
      ∃ e, (routeTableSide X).table x.1 (portWordAt ((routeDeco X p).words (respellState p)) x.2.1)
        (portWordAt ((routeDeco X p).words (respellState p)) x.2.2) = some e := by
  intro x hx
  obtain ⟨c, hc, hL, e1, e2, e3⟩ := routeOwner_tableNode X hv hr hx
  rw [e1, e2, e3]
  exact routeTableSide_entries_respell X hT hprobes typed v hv r hr c hc hL

/-- **A leaf of an owner of the respelled terminal state of the route reads no rail letter of the catalogue**
(Lemma 14.37: the leaves are words of old legs between the rails): the premise `hZ` of the links of the tables at the
lifts. -/
theorem routeOwner_leafOffRails {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) {v : MacroVertex}
    (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ x ∈ CExpr.tableNodesT (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r), ∀ sh,
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel x.1 = some (.dl sh) →
      ∀ y ∈ portWordAt ((routeDeco X p).words (respellState p)) x.2.2,
        canonLetter (routeKeyData X (routeTyping X)).names y ∉ (routeKeyData X (routeTyping X)).railLetters := by
  intro x hx sh hk y hy
  obtain ⟨c, hc, -, e1, -, e3⟩ := routeOwner_tableNode X hv hr hx
  rw [e1] at hk
  rw [e3] at hy
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  obtain ⟨hl, hkm⟩ := routeCoreOf_mem hk
  obtain ⟨s, hs⟩ := coreLabel_mem_islandLabels hkm
  have hsh := (typed'.2.2.2 v hv r hr c hc).2.2.2.1 s (hl ▸ hs)
  have hat := coreShapeAt_of_coreShapeOf (routeCoreNodup X (routeTyping X)) hk hsh
  obtain ⟨Z, hold, hZ⟩ := hat
  simp only [IslandShape.source, IslandShape.target, Prod.mk.injEq] at hZ
  rw [hZ.2] at hy
  have hyo := hold y hy
  have e : canonLetter (routeKeyData X (routeTyping X)).names y = y := by
    show (canonName (routeKeyData X (routeTyping X)).names y.1, y.2) = y
    rw [canonName_of_mem (routeNames_old X (routeTyping X) _ hyo)]
  rw [e, mem_routeRailLetters]
  rintro (h | h)
  · have h' : (routeTable X (routeTyping X)).L.strandL ∈ (routeTable X (routeTyping X)).oldLetters := h ▸ hyo
    exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) false h'
  · have h' : (routeTable X (routeTyping X)).L.strandR ∈ (routeTable X (routeTyping X)).oldLetters := h ▸ hyo
    exact ReplayTable.strand_not_old (routeTable X (routeTyping X)) true h'

/-- **A transport of an owner of the respelled terminal state of the route reads a current of the typing of the route
at the end of its input word** (Section 14): the premise `hcur` of the links of the tables at the lifts. -/
theorem routeOwner_transportCur {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) {v : MacroVertex}
    (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ x ∈ CExpr.tableNodesT (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r),
      x.1 = (routeTable X (routeTyping X)).transportLabel → ∀ (Y : Word) (N : ℕ),
      portWordAt ((routeDeco X p).words (respellState p)) x.2.1 = Y ++ [(N, false)] → (routeTyping X).cur N := by
  intro x hx htl Y N hw
  obtain ⟨c, hc, -, e1, e2, -⟩ := routeOwner_tableNode X hv hr hx
  rw [e1] at htl
  rw [e2] at hw
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  obtain ⟨Xw, M, -, hM, hs, -⟩ := (typed'.2.2.2 v hv r hr c hc).1 htl
  rw [hs] at hw
  have := (List.append_inj' hw rfl).2
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
  rw [← this]
  exact hM

end Route

end SymPlGH.Record.Direct
