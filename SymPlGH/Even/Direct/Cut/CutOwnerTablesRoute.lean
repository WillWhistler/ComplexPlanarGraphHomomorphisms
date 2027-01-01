module

public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP
public import SymPlGH.Even.Direct.Route.RouteIslandLeaves
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShape
public import SymPlGH.Even.Direct.CatalogueTables

/-!
# The tables at the leaves of the owners of the route

Lemma 14.23 (the segments read at the word nodes of an owner), Lemma 14.22 (the enlarged recipe of
an island owner, its coupons at the types of their labels) and Lemma 14.22. At the respelled
terminal state of the route the leaves of the owners read finitely many tables:

* the leaves of the island cores read prefixes of the output words of the listed types of the decoders
  (`routeLeafWords_respell`, `leafWord_mem_route`), so their target words have at most `routeLeafBound` letters
  (`keySegLeaf_route`);
* a coupon of list `1` of an owner that is no transport, no strip and no leaf is, when no owner holds COPY, a coupon of
  an island core at the words of its kind: the unit and the split of the enlarged COPY at their words, the closure of
  a chart at a listed type of its label. These pairs of words are finitely many (`routeTableKeys`), with at most
  `routeTableBw` letters, and the table of the route at them is the finite table `routeTableXt`
  (`keySegTable_route`).

Together these are the facts of the tables at the leaves of the owners (`keySegFacts0_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Leaves, lookups and bounds -/

/-- A coupon among the leaves of a recipe is a triple of the recipe. -/
theorem triple_of_coupon_mem_leavesOf {l s t : ℕ} : ∀ {r : Recipe}, Expr.coupon l s t ∈ leavesOf r →
    (l, s, t) ∈ recipeTriples r
  | .coupon l' s' t', h => by
      simp only [leavesOf, List.mem_singleton, Expr.coupon.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact List.mem_singleton.mpr rfl
  | .identity _, h => by simp [leavesOf] at h
  | .cup _, h => by simp [leavesOf] at h
  | .cap _, h => by simp [leavesOf] at h
  | .comp f g, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (triple_of_coupon_mem_leavesOf h)
      · exact List.mem_append_right _ (triple_of_coupon_mem_leavesOf h)
  | .tensor f g, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (triple_of_coupon_mem_leavesOf h)
      · exact List.mem_append_right _ (triple_of_coupon_mem_leavesOf h)

/-- **The table of a function on a list of keys**: the lookup at every key of the list is the value. -/
theorem lookup_filterMap_keys {α β : Type} [BEq α] [LawfulBEq α] (g : α → Option β) :
    ∀ (ks : List α) (k : α), k ∈ ks → (ks.filterMap fun k' => (g k').map fun b => (k', b)).lookup k = g k := by
  have key : ∀ (ks : List α) (k : α),
      (ks.filterMap fun k' => (g k').map fun b => (k', b)).lookup k = if k ∈ ks then g k else none := by
    intro ks
    induction ks with
    | nil => intro k; rfl
    | cons k0 ks ih =>
        intro k
        rw [List.filterMap_cons]
        cases hg : g k0 with
        | none =>
            simp only [Option.map_none]
            rw [ih k]
            by_cases hk : k = k0
            · subst hk
              simp [hg]
            · simp [hk]
        | some b =>
            simp only [Option.map_some, List.lookup_cons]
            by_cases hk : k = k0
            · subst hk
              simp [hg]
            · rw [show (k == k0) = false from beq_eq_false_iff_ne.mpr hk]
              simp only [ih k, List.mem_cons, hk, false_or]
  intro ks k hk
  rw [key ks k]
  simp [hk]

/-! ## At the route -/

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
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TY" => routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
  (routeKeyData X (routeTyping X)).extraTypes

/-! ### The leaves of the island cores -/

/-- **The bound of the words of the leaves of the route**: the longest prefix of an output word of a listed type of a
decoder (Lemma 14.22: the tables of the decoders are fixed). -/
def routeLeafBound : ℕ := ((routeLeafWords X).map List.length).foldr max 0

/-- **The leaves of the island cores of the owners of the respelled terminal state read words of the decoders**
(Lemma 14.22): every leaf coupon of an owner reads a prefix of the output word of a listed type of a
decoder. -/
theorem routeLeafWords_respell {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, coreLeafL CO c.1 = true →
      (respellState p).1.1.word c.2.2 ∈ routeLeafWords X := by
  refine leafWords_respellState hT.wellFormed.recipes ?_
  refine leafWords_of_pattern (decL := fun l => decide (l ∈ (routeTable X (routeTyping X)).decoders false ++
    (routeTable X (routeTyping X)).decoders true)) typed.1 typed.2.2.1 (fun dec hdec => ⟨of_decide_eq_true hdec, ?_⟩)
    (fun v hv r hr => routeLeafPattern X (hs v hv r hr).1)
  obtain ⟨s, hs'⟩ : ∃ s, dec ∈ (routeTable X (routeTyping X)).decoders s := by
    rcases List.mem_append.mp (of_decide_eq_true hdec) with hd | hd
    · exact ⟨false, hd⟩
    · exact ⟨true, hd⟩
  exact routeTyping_listOne X (Or.inr (routeKeyData_decoders X s dec hs'))

/-- **The target word of every leaf of an island core of an owner of the respelled terminal state is a word of the
leaves of the route** (Lemma 14.22): a prefix of the output word of a listed type of a decoder. -/
theorem leafWord_mem_route {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ l s t, Expr.coupon l s t ∈ leavesOf r →
      coreKindCode (CO l) = 2 → (respellState p).1.1.word t ∈ routeLeafWords X := by
  intro v hv r hr l s t hc hkd
  have hleaf : coreLeafL CO l = true := by
    unfold coreLeafL
    revert hkd
    rcases CO l with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [coreKindCode]
  exact routeLeafWords_respell X hT typed hs v hv r hr (l, s, t) (triple_of_coupon_mem_leavesOf hc) hleaf

/-- **The target words of the leaves of the island cores of the owners have at most `routeLeafBound` letters**
(Lemma 14.22). -/
theorem keySegLeaf_route {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    (hs : routeShapes X p) {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) :
    ∀ l s t, Expr.coupon l s t ∈ leavesOf r → coreKindCode (CO l) = 2 →
      ((respellState p).1.1.word t).length ≤ routeLeafBound X := fun l s t hc hkd =>
  Catalogue.le_foldr_max (List.mem_map_of_mem (leafWord_mem_route X hT typed hs _
    (vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)) r hr l s t hc hkd))

/-! ### The other tables of list `1` -/

/-- **The pairs of words of a kind of island core read by a table** (Lemma 14.22): the words of the unit and of the
split of the enlarged COPY, the listed types of the label of the closure of a chart; none for a strip or a leaf. -/
def coreTypesAt : CoreKind → List (Word × Word)
  | .cu s => [((IslandShape.cu ((TT).L.strand s)).source, (IslandShape.cu ((TT).L.strand s)).target)]
  | .dp s => [((IslandShape.dp ((TT).L.strand s)).source, (IslandShape.dp ((TT).L.strand s)).target)]
  | .cl s ch => TY ((TT).islandLabel (.cl ((TT).L.strand s) 0 ch))
  | .sl _ => []
  | .dl _ => []

/-- A coupon of an island core at the words of its kind, neither a strip nor a leaf, sits at a pair of its kind. -/
theorem mem_coreTypesAt {k : CoreKind} {t : Word × Word} (h : coreShapeAt TT TY (TT).islandLabel k t)
    (hkd : coreKindCode (some k) = 0) : t ∈ coreTypesAt X k := by
  cases k with
  | cu s => exact List.mem_singleton.mpr h
  | dp s => exact List.mem_singleton.mpr h
  | cl s ch => exact h.2
  | sl s => exact absurd hkd (by simp [coreKindCode])
  | dl s => exact absurd hkd (by simp [coreKindCode])

/-- **The keys of the other tables of list `1` of the route**: every island core with a pair of words of its kind. -/
def routeTableKeys : List (ℕ × (Word × Word)) :=
  (coreList TT (TT).islandLabel).flatMap fun lk => (coreTypesAt X lk.2).map fun t => (lk.1, t)

/-- **The bound of the words of the other tables of list `1` of the route.** -/
def routeTableBw : ℕ := ((routeTableKeys X).map fun k => max k.2.1.length k.2.2.length).foldr max 0

/-- The segments of the table of the route at a key, its literal letters. -/
def routeTableSegs (hpos : ∀ a, 0 < (RD).readerCount a) (k : ℕ × (Word × Word)) : Option (List (ReadSeg (RD))) :=
  ((XE).table k.1 k.2.1 k.2.2).map fun e =>
    (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit

/-- **The finite table of the other tables of list `1` of the route**: their segments at their keys. -/
def routeTableXt (hpos : ∀ a, 0 < (RD).readerCount a) : List ((ℕ × (Word × Word)) × List (ReadSeg (RD))) :=
  (routeTableKeys X).filterMap fun k => (routeTableSegs X hpos k).map fun b => (k, b)

/-- **The other tables of list `1` of the owners of the route read the finite table** (Lemmas 14.22 and 14.23): at
the respelled terminal state, when its coupons of list `1` of the owners are transports, COPY or island cores at the
words of their kinds, and no owner holds COPY, every coupon of list `1` of an owner that is no transport, no strip and
no leaf sits at a key of the route: its words have at most `routeTableBw` letters and the finite table holds its
segments. -/
theorem keySegTable_route {p : MacroState} (hpos : ∀ a, 0 < (RD).readerCount a)
    (hcases : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ routeCoreListOne TT (TT).transportLabel (TT).islandLabel →
      c.1 = (TT).transportLabel ∨ (c.1 = (TT).L.copy ∧ (respellState p).1.1.word c.2.1 = [] ∧
        OnOneStrand TT (routeTyping X).rail ((respellState p).1.1.word c.2.2)) ∨
      ∃ k, CO c.1 = some k ∧
        coreShapeAt TT TY (TT).islandLabel k ((respellState p).1.1.word c.2.1, (respellState p).1.1.word c.2.2))
    (hnocopy : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ (TT).L.copy)
    {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) :
    ∀ l s t, Expr.coupon l s t ∈ leavesOf r → LO l = true → l ≠ TL → coreKindCode (CO l) = 0 →
      ((respellState p).1.1.word s).length ≤ routeTableBw X ∧ ((respellState p).1.1.word t).length ≤ routeTableBw X ∧
      (routeTableXt X hpos).lookup (l, ((respellState p).1.1.word s, (respellState p).1.1.word t)) =
        ((XE).table l ((respellState p).1.1.word s) ((respellState p).1.1.word t)).map fun e =>
          (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit := by
  intro l s t hc hlo htl hkd
  have hv := vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)
  have htr := triple_of_coupon_mem_leavesOf hc
  have hL : l ∈ routeCoreListOne TT (TT).transportLabel (TT).islandLabel := of_decide_eq_true hlo
  obtain ⟨k, hk, hsh⟩ : ∃ k, CO l = some k ∧
      coreShapeAt TT TY (TT).islandLabel k ((respellState p).1.1.word s, (respellState p).1.1.word t) := by
    rcases hcases _ hv r hr (l, s, t) htr hL with h | h | h
    · exact absurd h htl
    · exact absurd h.1 (hnocopy _ hv r hr (l, s, t) htr)
    · exact h
  rw [hk] at hkd
  have hkey : (l, ((respellState p).1.1.word s, (respellState p).1.1.word t)) ∈ routeTableKeys X :=
    List.mem_flatMap.mpr ⟨(l, k), coreKindAt_mem hk, List.mem_map.mpr ⟨_, mem_coreTypesAt X hsh hkd, rfl⟩⟩
  have hbw := Catalogue.le_foldr_max (List.mem_map_of_mem (f := fun k : ℕ × (Word × Word) =>
    max k.2.1.length k.2.2.length) hkey)
  exact ⟨(le_max_left _ _).trans hbw, (le_max_right _ _).trans hbw,
    lookup_filterMap_keys (routeTableSegs X hpos) _ _ hkey⟩

/-- **The facts of the tables at the leaves of the owners of the route** (Lemmas 14.22 and 14.23), at the
finite table `routeTableXt` with the bounds `routeTableBw` and `routeLeafBound`. -/
theorem keySegFacts0_route {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    (hs : routeShapes X p) (hpos : ∀ a, 0 < (RD).readerCount a)
    (hcases : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ routeCoreListOne TT (TT).transportLabel (TT).islandLabel →
      c.1 = (TT).transportLabel ∨ (c.1 = (TT).L.copy ∧ (respellState p).1.1.word c.2.1 = [] ∧
        OnOneStrand TT (routeTyping X).rail ((respellState p).1.1.word c.2.2)) ∨
      ∃ k, CO c.1 = some k ∧
        coreShapeAt TT TY (TT).islandLabel k ((respellState p).1.1.word c.2.1, (respellState p).1.1.word c.2.2))
    (hnocopy : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ (TT).L.copy) :
    ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts0 XE (routeTableSide X).NT hpos TL CO (respellState p) (routeTableXt X hpos) (routeTableBw X)
        (routeLeafBound X) r :=
  fun _ _ hr => ⟨keySegTable_route X hpos hcases hnocopy hr, keySegLeaf_route X hT typed hs hr⟩

end Route

end CutGraph

end SymPlGH.Record.Direct
