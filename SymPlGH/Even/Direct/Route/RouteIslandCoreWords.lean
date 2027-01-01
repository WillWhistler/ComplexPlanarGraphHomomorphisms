module

public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.Core.CoreFactsTransport
public import SymPlGH.Even.Direct.Route.RouteDecoClosed
public import SymPlGH.Even.Direct.Route.RouteShapeIslands
public import SymPlGH.Even.Direct.IslandCapRails
public import SymPlGH.Even.Direct.TerminalNodeStarted
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.DerivedExprTables
public import SymPlGH.Even.Direct.Route.RouteCapsOff
public import SymPlGH.Even.Direct.Route.RouteReps
public import SymPlGH.Even.Direct.Replay.ReplayDecoDerived

/-!
# The island cores of the compressed expression with the outer words of their word subdivisions

Lemma 14.37 (the island cores and the enlarged recursion, ending at the root of the tree), Lemma 14.34 (the cuts and
the travelling positions).

Every composite passing the island test in the compressed expression of a state with the readers at the cuts lies in
the expression of an owner with the plain caps, so it is the translation of an island of the recipe of the owner; a
property of the islands of the owners whose translations have a property of compressed expressions gives that property
at the island cores of the compressed expression (`islandsC_compressReplayC`). An owner that is a bare coupon of a
label off list `1` compiles to an occurrence, no table (`cNotTable_couponExpr`). When the islands of the owners are
island cores reading one leg word with the outer words of their word subdivisions, and the words of the program are
read at the addresses of the recipes, the island cores of the compressed expression have independent leg addresses
and the outer words of their word subdivisions (`coreWords_compressReplayC`). These facts pass to an expression with
its ports moved to ports carrying their words (`coreWords_mapAddr`) and with its coupons mapped (`coreWords_mapSig`).

At the route the owners of a typed terminal state with the shapes of the route have such islands at the respelled
state: their island cores respell island cores (`routeIslandsR`, the decoders of the owners being decoders at their
words, `routeOwner_islandDecOK`), their word subdivisions keep their outer words, and their caps on the rails carry no
cut of a circle. So the compiled expression of the decorated replay of the route has its island cores with independent
leg addresses and the outer words of their word subdivisions (`routeDeco_coreWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Text

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

/-- **A coupon off list `1` compiles to no table**: it is an occurrence, read as a decoder or not, or the identity. -/
theorem cNotTable_couponExpr {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (hl : NT.listOne l = false) :
    CNotTable (couponExpr NT ws l s t) := by
  intro l' s' t' e
  unfold couponExpr at e
  rw [hl] at e
  simp only [Bool.false_eq_true, ↓reduceIte] at e
  split at e
  · split at e
    · simp [decoderExpr] at e
    · simp [occExpr] at e
  · cases e

/-- **The expression of a node with compiled caps is not a bare table** when the nodes of list `1` are identities, the
compiled caps are no tables and every owner that is a bare coupon has its label off list `1`. -/
theorem cNotTable_nodeExprC_of_listOne (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram)
    (addr ra : ℕ → ℕ) (capC : ℕ → CExpr S) (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hcap : ∀ w, CNotTable (capC w)) (v : MacroVertex)
    (hbare : ∀ r, v.1 = .inr r → ∀ l s t, r = .coupon l s t → NT.listOne l = false) :
    CNotTable (nodeExprC NT T ws₀ ws addr ra capC v) := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l => exact cNotTable_of_tableFree (cTableFree_nodeExpr_inl NT T ws₀ ws addr ra hNT l row)
  | inr r =>
      change CNotTable (translateRecipeCut ra (couponExpr NT ws) capC r)
      cases r with
      | coupon l s t => exact cNotTable_couponExpr (hbare _ rfl l s t rfl)
      | identity _ => exact fun _ _ _ e => by cases e
      | cup _ => exact fun _ _ _ e => by cases e
      | cap w => exact hcap w
      | comp _ _ => exact fun _ _ _ e => by cases e
      | tensor _ _ => exact fun _ _ _ e => by cases e

variable (closeL : ℕ → Bool)

/-- **A property of the island cores of the compressed expression of a state** (Lemmas 14.34 and 14.37): when every
island of every owner recipe has a property whose translations have a property `Q`, every composite passing the
island test in the compressed expression has `Q`; the nodes of list `1` are identities, the owners that are bare
coupons are off list `1`, the compiled caps hold no table and keep the plain cap at the cap words inside the island
cores, and the closure labels read no fresh output. -/
theorem islandsC_compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hcapT : ∀ w, CTableFree (capOf p w)) {Pc : ℕ → Prop}
    (hP : ∀ w, Pc w → capOf p w = .cap (raOf p w, false))
    (hbare : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ l s t, r = .coupon l s t → NT.listOne l = false)
    (hcut : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → IslandCapsUncut closeL Pc r)
    (hfresh : ∀ l, closeL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    {P : Recipe → Prop} (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → Expr.IslandsR closeL P r)
    {Q : CExpr S → Prop}
    (hcore : ∀ e, P e → isIslandR closeL e = true →
      Q (translateRecipeAt (raOf p) (couponExpr NT (compressWords progOf addrOf p)) e)) :
    ∀ J, COccurs J (compressReplayC X NT T progOf addrOf raOf capOf p) → isIslandC closeL J = true → Q J := by
  intro J hJ hi
  unfold compressReplayC at hJ
  have hnode : ∀ v ∈ p.1.2.2, CNotTable (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
      (capOf p) v) := fun v hv =>
    cNotTable_nodeExprC_of_listOne NT T _ _ _ _ _ hNT (fun w => cNotTable_of_tableFree (hcapT w)) v (hbare v hv)
  have hexpr : ∀ v ∈ p.1.2.2, CNotTable (nodeExprReadsC X NT T progOf addrOf raOf capOf p v) := fun v hv =>
    cNotTable_withReads _ _ _ _ _ _ (hnode v hv)
  obtain ⟨v, hv, hJv⟩ := island_compress _ _ _ p.1 _ hexpr J hi hJ
  have hJn := island_withReads _ _ _ _ _ _ _ (hnode v hv) J hJv hi
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      exact (false_of_island_tableFree hJn (cTableFree_nodeExpr_inl NT T p.1.1 (compressWords progOf addrOf p)
        (addrOf p) (raOf p) hNT l row) hi).elim
  | inr r =>
      have hJr := island_translateRecipeCut (cpC := couponExpr NT (compressWords progOf addrOf p))
        (cp := couponExpr NT (compressWords progOf addrOf p)) (fun _ _ _ => rfl)
        (fun _ _ _ _ _ _ e => couponExpr_table e) hcapT hP J hi r (hcut _ hv r rfl) hJn
      obtain ⟨e, he, hie, rfl⟩ := islandsR_translate NT _ _ hfresh (hown _ hv r rfl) hJr hi
      exact hcore e he hie

variable {closeL} {localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop}

/-- **The addresses of a recipe are those of its islands.** -/
theorem Expr.islandsR_addresses {A : ℕ → Prop} :
    ∀ {r : Recipe}, (∀ a ∈ r.addresses, A a) → Expr.IslandsR closeL (fun e => ∀ a ∈ e.addresses, A a) r
  | .comp _ _, h => ⟨fun _ => h, Expr.islandsR_addresses fun a ha => h a (List.mem_append_left _ ha),
      Expr.islandsR_addresses fun a ha => h a (List.mem_append_right _ ha)⟩
  | .tensor _ _, h => ⟨Expr.islandsR_addresses fun a ha => h a (List.mem_append_left _ ha),
      Expr.islandsR_addresses fun a ha => h a (List.mem_append_right _ ha)⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- An enlarged root reading one leg word admits its decoders at addresses of a set holding its addresses. -/
theorem enlargedRT_restrict {W : WordProgram} {A : ℕ → Prop} {U : Recipe}
    (h : EnlargedRT localL stripL leafL decOK W U) :
    (∀ a ∈ U.addresses, A a) → EnlargedRT localL stripL leafL (fun d s t => decOK d s t ∧ A s ∧ A t) W U := by
  induction h with
  | node hl _ ih => exact fun hA => .node hl (ih fun a ha => hA a (List.mem_append_right _ ha))
  | tensor _ _ ihf ihg =>
      exact fun hA => .tensor (ihf fun a ha => hA a (List.mem_append_left _ ha))
        (ihg fun a ha => hA a (List.mem_append_right _ ha))
  | strip hl _ ih => exact fun hA => .strip hl (ih fun a ha => hA a (by simp [Expr.addresses, ha]))
  | leaf hl => exact fun _ => .leaf hl
  | decLeaf hd hl hw =>
      exact fun hA => .decLeaf ⟨hd, hA _ (by simp [Expr.addresses]), hA _ (by simp [Expr.addresses])⟩ hl hw

/-- An island core reading one leg word admits its decoders at addresses of a set holding its addresses. -/
theorem islandCoreRT_restrict {W : WordProgram} {A : ℕ → Prop} {e : Recipe}
    (h : IslandCoreRT closeL localL stripL leafL decOK W e) (hA : ∀ a ∈ e.addresses, A a) :
    IslandCoreRT closeL localL stripL leafL (fun d s t => decOK d s t ∧ A s ∧ A t) W e :=
  match e, h with
  | .comp (.coupon _ _ _) _, ⟨hcl, hU⟩ => ⟨hcl, enlargedRT_restrict hU fun a ha => hA a (List.mem_append_right _ ha)⟩

variable {stripR : ℕ → Prop}

/-- **The island cores of the compressed expression of a state have independent leg addresses and the outer words of
their word subdivisions** (Lemmas 14.34 and 14.37): when every island of every owner recipe is an island core
reading one leg word of a program `W` with the outer words of its word subdivisions, at addresses of a set `A` where
the words of the compressed program are those of `W` at the addresses of the recipes, the closure, local, strip and
leaf coupons are of list `1` without fresh outputs, and every admitted decoder at addresses of `A` compiles to a
decoder. -/
theorem coreWords_compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (W : WordProgram) (A : ℕ → Prop)
    (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hcapT : ∀ w, CTableFree (capOf p w)) {Pc : ℕ → Prop}
    (hP : ∀ w, Pc w → capOf p w = .cap (raOf p w, false))
    (hbare : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ l s t, r = .coupon l s t → NT.listOne l = false)
    (hcut : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → IslandCapsUncut closeL Pc r)
    (hone : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
    (hfresh : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true →
      ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hsl : ∀ l, stripL l = true → stripR l)
    (hdec : ∀ d s t, decOK d s t → A s → A t →
      ∃ k r, couponExpr NT (compressWords progOf addrOf p) d (raOf p s) (raOf p t) = decoderExpr k r)
    (hra : ∀ a, A a → (compressWords progOf addrOf p).word (raOf p a) = W.word a)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      Expr.IslandsR closeL (fun e => IslandCoreRT closeL localL stripL leafL decOK W e ∧ e.StripWordsR stripR W ∧
        ∀ a ∈ e.addresses, A a) r) :
    ∀ J, COccurs J (compressReplayC X NT T progOf addrOf raOf capOf p) → isIslandC closeL J = true →
      IslandCoreCK closeL localL stripL leafL J ∧
        ProbeWords (compressWords progOf addrOf p) (isLocalC closeL localL) (isStripC stripL) J :=
  islandsC_compressReplayC closeL X NT T progOf addrOf raOf capOf p hNT hcapT hP hbare hcut
    (fun l hl => hfresh l (Or.inl hl)) hown fun e he _ =>
      coreFacts_translate NT (compressWords progOf addrOf p) W (raOf p) hone hfresh hdisj hsl
        (fun d s t h => hdec d s t h.1 h.2.1 h.2.2) (islandCoreRT_restrict he.1 he.2.2) he.2.1
        fun a ha => hra a (he.2.2 a ha)

end Text

/-! ## Ports moved and coupons mapped -/

section Transport

variable {n : ℕ} {S S' : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}

/-- **A subterm of an expression with its ports moved is a subterm of the expression with its ports moved.** -/
theorem cOccurs_mapAddr_inv (f : ℕ × Bool → ℕ × Bool) :
    ∀ (c : CExpr S) {J : CExpr S}, COccurs J (c.mapAddr f) → ∃ J₀, COccurs J₀ c ∧ J = J₀.mapAddr f
  | .comp a b, J, h => by
      change COccurs J (.comp (a.mapAddr f) (b.mapAddr f)) at h
      cases h with
      | refl => exact ⟨.comp a b, .refl, rfl⟩
      | compL h =>
          obtain ⟨J₀, h₀, rfl⟩ := cOccurs_mapAddr_inv f a h
          exact ⟨J₀, .compL h₀, rfl⟩
      | compR h =>
          obtain ⟨J₀, h₀, rfl⟩ := cOccurs_mapAddr_inv f b h
          exact ⟨J₀, .compR h₀, rfl⟩
  | .tensor a b, J, h => by
      change COccurs J (.tensor (a.mapAddr f) (b.mapAddr f)) at h
      cases h with
      | refl => exact ⟨.tensor a b, .refl, rfl⟩
      | tens_l h =>
          obtain ⟨J₀, h₀, rfl⟩ := cOccurs_mapAddr_inv f a h
          exact ⟨J₀, .tens_l h₀, rfl⟩
      | tens_r h =>
          obtain ⟨J₀, h₀, rfl⟩ := cOccurs_mapAddr_inv f b h
          exact ⟨J₀, .tens_r h₀, rfl⟩
  | .occ k, J, h => by cases h; exact ⟨.occ k, .refl, rfl⟩
  | .read a, J, h => by cases h; exact ⟨.read a, .refl, rfl⟩
  | .table l s t, J, h => by cases h; exact ⟨.table l s t, .refl, rfl⟩
  | .identity q, J, h => by cases h; exact ⟨.identity q, .refl, rfl⟩
  | .cup q, J, h => by cases h; exact ⟨.cup q, .refl, rfl⟩
  | .cap q, J, h => by cases h; exact ⟨.cap q, .refl, rfl⟩
  | .select ls, J, h => by cases h; exact ⟨.select ls, .refl, rfl⟩

/-- Moving the ports keeps the island test. -/
theorem isIslandC_mapAddr (f : ℕ × Bool → ℕ × Bool) : ∀ J : CExpr S, isIslandC closeL (J.mapAddr f) = isIslandC closeL J
  | .comp a _ => by cases a <;> rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .tensor _ _ => rfl

/-- Mapping the coupons keeps the island test. -/
theorem isIslandC_mapSig (emb : Fin S.coupons → Fin S'.coupons) :
    ∀ J : CExpr S, isIslandC closeL (CExpr.mapSig emb J) = isIslandC closeL J
  | .comp a _ => by cases a <;> rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .tensor _ _ => rfl

/-- The ports of an expression moved with their words are those of its subterms. -/
theorem CExpr.PortsMoved.of_occurs {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} {J c : CExpr S}
    (h : COccurs J c) : c.PortsMoved ws ws' f → J.PortsMoved ws ws' f := by
  induction h with
  | refl => exact id
  | compL _ ih => exact fun hm => ih hm.1
  | compR _ ih => exact fun hm => ih hm.2
  | tens_l _ ih => exact fun hm => ih hm.1
  | tens_r _ ih => exact fun hm => ih hm.2

/-- **The island cores of an expression keep their independent leg addresses and the outer words of their word
subdivisions with its ports moved** to ports of a second program carrying their words, the moves keeping the
orientations. -/
theorem coreWords_mapAddr {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} (hf : ∀ q : ℕ × Bool, (f q).2 = q.2)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) {c : CExpr S}
    (hc : ∀ J, COccurs J c → isIslandC closeL J = true →
      IslandCoreCK closeL localL stripL leafL J ∧ ProbeWords ws (isLocalC closeL localL) (isStripC stripL) J)
    (hm : c.PortsMoved ws ws' f) :
    ∀ J, COccurs J (c.mapAddr f) → isIslandC closeL J = true →
      IslandCoreCK closeL localL stripL leafL J ∧ ProbeWords ws' (isLocalC closeL localL) (isStripC stripL) J := by
  intro J hJ hi
  obtain ⟨J₀, h₀, rfl⟩ := cOccurs_mapAddr_inv f c hJ
  rw [isIslandC_mapAddr] at hi
  obtain ⟨h₁, h₂⟩ := hc J₀ h₀ hi
  exact coreFacts_mapAddr hf hdisj h₁ h₂ (hm.of_occurs h₀)

end Transport

/-! ## The island cores of the decorated replay of the route -/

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

/-- A label of a class of the island cores of the route has a kind of island core. -/
theorem routeIslandKinds_of_class {l : ℕ}
    (h : coreCloseL (routeIslandKinds X) l = true ∨ coreLocalL (routeIslandKinds X) l = true ∨
      coreStripL (routeIslandKinds X) l = true ∨ coreLeafL (routeIslandKinds X) l = true) :
    ∃ k, routeIslandKinds X l = some k := by
  cases e : routeIslandKinds X l with
  | some k => exact ⟨k, rfl⟩
  | none =>
      exfalso
      rcases h with h | h | h | h <;> simp [coreCloseL, coreLocalL, coreStripL, coreLeafL, e] at h

/-- **The coupons of the island cores of the route are of list `1` without fresh outputs** (Lemma 14.37). -/
theorem routeIslandClass_listOne {l : ℕ}
    (h : coreCloseL (routeIslandKinds X) l = true ∨ coreLocalL (routeIslandKinds X) l = true ∨
      coreStripL (routeIslandKinds X) l = true ∨ coreLeafL (routeIslandKinds X) l = true) :
    (routeTableSide X).NT.listOne l = true ∧ ∀ ns nt, ∀ b ∈ (routeTableSide X).NT.freshFlags l ns nt, b = false := by
  obtain ⟨k, hk⟩ := routeIslandKinds_of_class X h
  obtain ⟨hone, sh, rfl⟩ := routeCoreOf_some X hk
  obtain ⟨-, -, -, -, htr, -, hst⟩ := (routeTable X (routeTyping X)).islandLabel_apart sh
  exact ⟨hone, routeFreshFlags_apart (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
    (routeIslandKinds X) htr fun s => (hst s).2.2⟩

/-- **A strip label of the route is the label of a strip shape** (Lemma 14.37). -/
theorem routeIslandStrip {l : ℕ} (h : coreStripL (routeIslandKinds X) l = true) :
    (routeTable X (routeTyping X)).CoreStrip l := by
  obtain ⟨k, hk⟩ := routeIslandKinds_of_class X (Or.inr (Or.inr (Or.inl h)))
  have h' := h
  unfold coreStripL at h'
  rw [hk] at h'
  cases k with
  | sl s =>
      have e := (routeCoreOf_mem hk).1
      simp only [coreLabel] at e
      exact ⟨_, _, e.symm⟩
  | _ => cases h'

/-- **A closure label of the route is a closure label of the owners** (Lemma 14.37): a closure coupon of an island core,
of list `1`. -/
theorem routeIslandClose_owner {l : ℕ} (h : coreCloseL (routeIslandKinds X) l = true) :
    (routeTable X (routeTyping X)).ownerClose (routeTableSide X).NT.listOne l = true := by
  unfold ReplayTable.ownerClose
  rw [Bool.and_eq_true, (routeTable X (routeTyping X)).coreClose_eq_coreCloseL (routeCoreNodup X (routeTyping X))]
  exact ⟨h, (routeIslandLabelFacts X).one l h⟩

/-- An owner of the respelled state respells an owner of the state. -/
theorem exists_respellRel_owner {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) {v' : MacroVertex}
    (hv' : v' ∈ (respellState p).1.2.2) {r' : Recipe} (hr' : v'.1 = .inr r') :
    ∃ v ∈ p.1.2.2, ∃ r, v.1 = .inr r ∧ Expr.RespellRel p.1.1 (respellState p).1.1 r r' := by
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact ⟨v, hv, recipe, hr, hrel⟩

/-- **The decoders of the owners of a terminal state of the route are decoders at their words**
(Lemmas 14.13 and 14.37):
a decoder coupon of an owner reads an occurrence of the catalogue, at a typed state, at a target with a leg,
whose letter is the last output letter of the occurrence. -/
theorem routeOwner_islandDecOK {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ (routeTable X (routeTyping X)).decoders false ++ (routeTable X (routeTyping X)).decoders true →
        (routeCouponsAt X (routeTyping X)).IslandDecOK (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).transportLabel
          (routeTable X (routeTyping X)).islandLabel p.1.1 id c.1 c.2.1 c.2.2 := by
  intro v hv r hr c hc hd
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  obtain ⟨typedNT, labelsNT⟩ := H.routeCoreTyped_of_routeTyped f conj hT.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  obtain ⟨s, hds⟩ : ∃ s, c.1 ∈ Tb.decoders s := by
    rcases List.mem_append.mp hd with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have htr : ∀ s, Tb.transportLabel ∉ Tb.decoders s := fun s => (Tb.transportApart.2.2.2.2 s).2
  have hL : (H.routeCoreNodeTables f conj Tb.transportLabel Tb.islandLabel).listOne c.1 = false :=
    H.routeCoreNodeTables_listOne_decoder f conj Tb.transportLabel htr hds
  have hkey := mem_routeKeys_of_typed (routeKeyData X (routeTyping X)) typedNT labelsNT
    (mem_macroTypedCoupons_recipe hv hr hc) hL
  obtain ⟨k, hk, hout⟩ := H.routeCoreNodeTables_occOf_of_key f conj Tb.transportLabel Tb.islandLabel hkey
  have hdec : (routeTableSide X).NT.decoder c.1 = true :=
    (H.routeCoreNodeTables_decoder f conj Tb.transportLabel Tb.islandLabel c.1).trans (decide_eq_true hd)
  obtain ⟨a, b, y, hn, ha, hb, hy⟩ := (hs v hv r hr).2.2.2.1 c hc hdec
  have hw : p.1.1.word c.2.2 = p.1.1.word a ++ [y] := by
    rw [word_eq_read_getD p.1.1 c.2.2, hn]
    simp [WordNode.read, ha, hb, hy]
  refine ⟨hd, hL, k, a, b, (routeDatumAt X (routeTyping X)).lo y, hk, hn, ha, hb, by simp [hy], ?_⟩
  rw [hout, hw, List.map_append, List.map_singleton]
  exact List.getLast?_concat

/-- **The island cores of the decorated replay of the route have independent leg addresses and the outer words of
their word subdivisions** (Lemmas 14.34 and 14.37): at the respelled terminal state of a typed state
with the shapes of the route, every composite passing the island test in the compiled expression of the decorated
replay with the readers at the cuts is an island core of the enlarged form with independent leg addresses whose word
subdivisions have their outer words in the words of the decorated replay. -/
theorem routeDeco_coreWords {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    ∀ J, COccurs J (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) →
      isIslandC (coreCloseL (routeIslandKinds X)) J = true →
        IslandCoreCK (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X))
            (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) J ∧
          ProbeWords (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
            (isLocalC (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)))
            (isStripC (coreStripL (routeIslandKinds X))) J := by
  set p' := respellState p
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  have hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length := fun v hv r hr =>
    hT.wellFormed.recipes v hv r hr
  have hcap : IslandCapRailsAt (coreCloseL (routeIslandKinds X)) (routeRail X) p := fun v hv r hr =>
    (RouteOwnerShapes.capRails hs v hv r hr).mono_close fun l h => routeIslandClose_owner X h
  have hcap' := islandCapRailsAt_respell hcap hwf
  set decOK₀ := H.IslandDecOK f conj Tb.transportLabel Tb.islandLabel p.1.1 id
  refine coreWords_compressReplayC (decOK := RespellDecOK decOK₀ p.1.1 p'.1.1) (stripR := Tb.CoreStrip)
    (routeCompileX X) (routeTableSide X).NT Tb (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (decoCapOf (routeTableSide X).NT (routeDeco X p)) p' p'.1.1 (fun a => a ∈ recipeAddrs p')
    (routeTableSide_listOneNode X) (fun w => cTableFree_cutCap _ _ _)
    (Pc := fun w => (routeDeco X p).cutsAt p' w = []) (fun w hw => ?_) ?_ ?_
    (fun l hl => (routeIslandClass_listOne X hl).1) (fun l hl => (routeIslandClass_listOne X hl).2)
    (fun l h => coreStrip_disj _ l h) (fun l h => routeIslandStrip X h) ?_ ?_ ?_
  · -- a cap word without cuts compiles to the plain cap
    show cutCap _ _ (((routeDeco X p).cutsAt p' w).map Prod.snd) = _
    rw [hw]
    rfl
  · -- a bare coupon owner is an occurrence, off list `1`
    intro v' hv' r' hr' l s t e
    obtain ⟨v, hv, r, hr, hrel⟩ := exists_respellRel_owner hwf hv' hr'
    subst e
    cases r with
    | coupon l₀ s₀ t₀ =>
        obtain ⟨rfl, -, -⟩ := hrel
        exact (hs v hv _ hr).1.listOne_of_coupon rfl
    | _ => exact hrel.elim
  · -- no cut of the decorated replay falls on a cap word inside an island core
    intro v' hv' r' hr'
    refine islandCapsUncut_of_islandsR ((hcap' v' hv' r' hr').imp fun e he => allCaps_iff.mpr fun w hw => ?_)
    refine List.eq_nil_iff_forall_not_mem.mpr fun c hc => ?_
    exact not_mem_circleCuts_of_rails _ _ (routeRail X) (x := (w, c.1))
      ((allCaps_iff (P := fun w => ∀ a ∈ p'.1.1.word w, routeRail X a = true)).mp he w hw)
      (mem_circleCuts_of_cutsAt hc)
  · -- the admitted decoders compile to decoders
    rintro d s t ⟨s₀, t₀, h₀, cs, ct⟩ hs' ht'
    have h₁ := H.islandDecOK_copy f conj Tb.transportLabel Tb.islandLabel cs ct h₀
    have h₂ := H.islandDecOK_copy f conj Tb.transportLabel Tb.islandLabel
      (copyRel_derivedRa (fun _ => routeRecipeDatum X p) p' hs')
      (copyRel_derivedRa (fun _ => routeRecipeDatum X p) p' ht') h₁
    exact H.islandDec_routeCore f conj Tb.transportLabel Tb.islandLabel _ id d _ _ h₂
  · -- the words of the decorated replay at the recipe words
    exact fun a ha => words_derivedRa (fun _ => routeRecipeDatum X p) p' ha
  · -- the islands of the respelled owners
    intro v' hv' r' hr'
    obtain ⟨v, hv, r, hr, hrel⟩ := exists_respellRel_owner hwf hv' hr'
    have h₁ := Expr.islandsR_respell (routeIslandsR X hs (routeOwner_islandDecOK X hT typed hs) v hv r hr) hrel
    have h₂ := (RouteOwnerShapes.stripWords_respell hs hwf v' hv' r' hr').mono_close fun l h =>
      routeIslandClose_owner X h
    have h₃ : Expr.IslandsR (coreCloseL (routeIslandKinds X)) (fun e => ∀ a ∈ e.addresses, a ∈ recipeAddrs p') r' :=
      Expr.islandsR_addresses (TrackW.mem_recipeAddrs_of_vertex (p := p') hv' hr')
    exact ((h₁.and h₂).and h₃).imp fun e ⟨⟨⟨e₀, hc, hr₀⟩, hsw⟩, ha⟩ => ⟨islandCoreRT_of_respell hc hr₀, hsw, ha⟩

end Route

end SymPlGH.Record.Direct
