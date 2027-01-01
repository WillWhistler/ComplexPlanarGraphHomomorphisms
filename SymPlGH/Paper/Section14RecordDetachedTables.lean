module

public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Even.Direct.RayBridge

/-!
# The test of Lemma 14.22 by finite tables computed along the program

The lines of the Gram matrices of the trees of a side form an explicit finite table (`ReplayTable.RayFamily.list`), and
every step of the proof of Lemma 14.22 acts on it by a fixed map. A line is stored by its index in the table. So:

* the crossing of a leg by a string is a map of the table into itself (`Rep`), computed along the program one node at
  a time and remembered at each node (`nodeTabs`): a letter is a fixed table (`letterTabs`), a concatenation is the
  composition of the tables of its parts, a dual exchanges the tables of the string and of its dual;
* an equality tensor is a fixed table of two indices (`copySym`), a readout leaf a fixed index (`decSym`), the empty
  product a fixed index (`unitSym`);
* the line of a tree is computed on the tree from these tables (`evalT`, `evalT_spec`), and the answer of the test is a
  fixed table on the indices (`outSym`).

`tableTest` is the test computed in this way; it is the test of Lemma 14.22 (`tableTest_eq`). The number of operations
is linear in the size of the tree and of the program, each operation a lookup in a table of fixed size.

Lemma 14.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Open
open scoped BigOperators

namespace DetachedTables

section Generic

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] {T : ReplayTable K} {s : Bool}
  {Act : Set (GramMsg T.q K)} (F : T.RayFamily s Act)

/-- The line of an index (zero off the table). -/
def val (i : ℕ) : Option (GramMsg T.q K) := F.list.getD i none

/-- The number of lines of the table. -/
def n : ℕ := F.list.length

/-- The entry of a table of indices at an index. -/
def tabAt (tab : List ℕ) (i : ℕ) : ℕ := tab.getD i 0

/-- The identity table. -/
def idTab : List ℕ := List.range (n F)

/-- The composition of two tables: first `B`, then `A`. -/
def compTab (A B : List ℕ) : List ℕ := B.map (tabAt A)

/-- The table of the wrap by a string of wires. -/
def wrapTab (Y : Word) : List ℕ := (List.range (n F)).map fun i => F.symOf (T.wrapWordRay s Y (val F i))

/-- **A table represents the wrap by a string**: it has one entry for every line, the entry of a line is a line, and
its line is the wrap of the line. -/
def Rep (tab : List ℕ) (Y : Word) : Prop :=
  tab.length = n F ∧ ∀ i, i < n F → tabAt tab i < n F ∧ val F (tabAt tab i) = T.wrapWordRay s Y (val F i)

theorem val_mem {i : ℕ} (hi : i < n F) : val F i ∈ F.table := F.getD_mem_table hi

theorem tabAt_map {f : ℕ → ℕ} {i : ℕ} (hi : i < n F) : tabAt ((List.range (n F)).map f) i = f i := by
  simp [tabAt, List.getD_eq_getElem?_getD, hi]

theorem rep_wrapTab (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) : Rep F (wrapTab F Y) Y := by
  refine ⟨by simp [wrapTab, n], fun i hi => ?_⟩
  have mem := F.wrapWord_mem Y hY (val_mem F hi)
  rw [wrapTab, tabAt_map F hi]
  exact ⟨F.symOf_lt mem, F.getD_symOf mem⟩

theorem rep_id : Rep F (idTab F) [] := by
  refine ⟨by simp [idTab], fun i hi => ?_⟩
  rw [idTab, show List.range (n F) = (List.range (n F)).map id by simp, tabAt_map F hi]
  exact ⟨hi, rfl⟩

theorem rep_comp {A B : List ℕ} {U V : Word} (hA : Rep F A U) (hB : Rep F B V) : Rep F (compTab A B) (U ++ V) := by
  refine ⟨by simp [compTab, hB.1], fun i hi => ?_⟩
  obtain ⟨b, hb⟩ := hB.2 i hi
  have e : tabAt (compTab A B) i = tabAt A (tabAt B i) := by
    simp only [compTab, tabAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
      (show i < B.length by rw [hB.1]; exact hi), Option.map_some, Option.getD_some]
  rw [e]
  obtain ⟨a, ha⟩ := hA.2 _ b
  exact ⟨a, by rw [ha, hb, T.wrapWordRay_append]⟩

/-- The index of the empty product. -/
def unitSym : ℕ := F.symOf (GTree.unit.ray T s)

/-- The table of an equality tensor: the index of the product of two lines. -/
def copySym (i j : ℕ) : ℕ := F.symOf (copyRay (val F i) (val F j))

theorem unit_spec : unitSym F < n F ∧ val F (unitSym F) = GTree.unit.ray T s := by
  have mem := GTree.ray_mem F GTree.unit trivial
  exact ⟨F.symOf_lt mem, F.getD_symOf mem⟩

theorem copy_spec {a b : GTree} (ha : a.Good T s) (hb : b.Good T s) {i j : ℕ} (hi : val F i = a.ray T s)
    (hj : val F j = b.ray T s) : copySym F i j < n F ∧ val F (copySym F i j) = (GTree.prod a b).ray T s := by
  have mem := GTree.ray_mem F (GTree.prod a b) ⟨ha, hb⟩
  have e : copyRay (val F i) (val F j) = (GTree.prod a b).ray T s := by rw [hi, hj]; rfl
  unfold copySym
  rw [e]
  exact ⟨F.symOf_lt mem, F.getD_symOf mem⟩

/-! ### The tables of the program -/

section Program

variable (wl : ℕ → Word)

/-- The tables of the wrap by the expansion of the string of a node and of its dual. -/
abbrev Pair := List ℕ × List ℕ

/-- The tables of the identity, for a node off the program. -/
def idPair : Pair := (idTab F, idTab F)

/-- **One node of the program**: from the tables of the earlier nodes, the tables of the new node. -/
def nodeStep (acc : List Pair) : WordNode ℕ ℕ → Pair
  | .empty => idPair F
  | .letter a o => (wrapTab F (wholeWord wl (a, o)), wrapTab F (wholeWord wl (a, !o)))
  | .cat l r => (compTab (acc.getD l (idPair F)).1 (acc.getD r (idPair F)).1,
      compTab (acc.getD r (idPair F)).2 (acc.getD l (idPair F)).2)
  | .dual x => ((acc.getD x (idPair F)).2, (acc.getD x (idPair F)).1)

/-- The tables of all nodes, written after the tables of an earlier prefix. -/
def tabsFrom : List Pair → WordProgram → List Pair
  | acc, [] => acc
  | acc, nd :: rest => tabsFrom (acc ++ [nodeStep F wl acc nd]) rest

/-- **The tables of the program**, computed along it one node at a time. -/
def nodeTabs (ws : WordProgram) : List Pair := tabsFrom F wl [] ws

/-- A pair of tables represents a string: the wraps by its expansion and by the expansion of its dual. -/
def RepPair (pr : Pair) (W : Word) : Prop :=
  Rep F pr.1 (expandW wl W) ∧ Rep F pr.2 (expandW wl (WordNode.dualWord W))

variable {wl}

theorem repPair_id : RepPair F wl (idPair F) [] := ⟨rep_id F, rep_id F⟩

theorem repPair_getD (old : ∀ c, ∀ a ∈ wl c, a.1 ∈ T.oldLetters) {acc : List Pair} {words : List Word}
    (len : acc.length = words.length) (h : ∀ i, i < acc.length → RepPair F wl (acc.getD i (idPair F)) (words.getD i []))
    (i : ℕ) : RepPair F wl (acc.getD i (idPair F)) (words.getD i []) := by
  by_cases hi : i < acc.length
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    exact repPair_id F

theorem rep_wholeWord (old : ∀ c, ∀ a ∈ wl c, a.1 ∈ T.oldLetters) (a : Letter) :
    Rep F (wrapTab F (wholeWord wl a)) (expandW wl [a]) := by
  have e : expandW wl [a] = wholeWord wl a := by simp [expandW]
  rw [e]
  refine rep_wrapTab F _ fun x hx => ?_
  obtain ⟨c, o⟩ := a
  cases o
  · exact old c x hx
  · exact forall_dualWord_fst (old c) x hx

theorem repPair_step (old : ∀ c, ∀ a ∈ wl c, a.1 ∈ T.oldLetters) {acc : List Pair} {words : List Word}
    (len : acc.length = words.length) (h : ∀ i, i < acc.length → RepPair F wl (acc.getD i (idPair F)) (words.getD i []))
    (nd : WordNode ℕ ℕ) : RepPair F wl (nodeStep F wl acc nd) (nd.read fun i => words.getD i []) := by
  have g := repPair_getD F old len h
  cases nd with
  | empty => exact repPair_id F
  | letter a o =>
      refine ⟨rep_wholeWord F old (a, o), ?_⟩
      have e : WordNode.dualWord [(a, o)] = [(a, !o)] := by simp [WordNode.dualWord]
      show Rep F _ (expandW wl (WordNode.dualWord [(a, o)]))
      rw [e]
      exact rep_wholeWord F old (a, !o)
  | cat l r =>
      refine ⟨?_, ?_⟩
      · show Rep F _ (expandW wl (words.getD l [] ++ words.getD r []))
        rw [Section14RecordKit.expandW_append]
        exact rep_comp F (g l).1 (g r).1
      · show Rep F _ (expandW wl (WordNode.dualWord (words.getD l [] ++ words.getD r [])))
        rw [WordNode.dualWord_append, Section14RecordKit.expandW_append]
        exact rep_comp F (g r).2 (g l).2
  | dual x =>
      refine ⟨(g x).2, ?_⟩
      show Rep F _ (expandW wl (WordNode.dualWord (WordNode.dualWord (words.getD x []))))
      rw [dualWord_dualWord_eq]
      exact (g x).1

theorem repPair_tabsFrom (old : ∀ c, ∀ a ∈ wl c, a.1 ∈ T.oldLetters) :
    ∀ (ws : WordProgram) (acc : List Pair) (words : List Word), acc.length = words.length →
      (∀ i, i < acc.length → RepPair F wl (acc.getD i (idPair F)) (words.getD i [])) →
      (tabsFrom F wl acc ws).length = (WordProgram.readsFrom words ws).length ∧
      ∀ i, i < (tabsFrom F wl acc ws).length →
        RepPair F wl ((tabsFrom F wl acc ws).getD i (idPair F)) ((WordProgram.readsFrom words ws).getD i [])
  | [], acc, words, len, h => ⟨len, h⟩
  | nd :: rest, acc, words, len, h => by
      refine repPair_tabsFrom old rest _ _ (by simp [len]) fun i hi => ?_
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (len ▸ hi)]
        exact h i hi
      · subst hi
        rw [List.getD_append_right _ _ _ _ le_rfl, len, List.getD_append_right _ _ _ _ le_rfl]
        simp only [Nat.sub_self, List.getD_cons_zero]
        exact repPair_step F old len h nd

/-- **The tables of every node represent its string.** -/
theorem repPair_nodeTabs (old : ∀ c, ∀ a ∈ wl c, a.1 ∈ T.oldLetters) (ws : WordProgram) (i : ℕ) :
    RepPair F wl ((nodeTabs F wl ws).getD i (idPair F)) (ws.word i) := by
  obtain ⟨len, h⟩ := repPair_tabsFrom F old ws [] [] rfl (fun i hi => absurd hi (Nat.not_lt_zero i))
  exact repPair_getD F old len h i

end Program

end Generic

/-! ### The tree at the matrix of the datum -/

/-- The absorbed crossings of a readout leaf as nodes of the program (`peel`, with the nodes in place of their
strings). -/
def peelNodes (ws : WordProgram) : ℕ → ℕ → List ℕ × ℕ
  | p, 0 => ([], p)
  | p, d + 1 =>
    match nodeAt ws p with
    | .cat l x =>
      match nodeAt ws l with
      | .cat _ z => (x :: (peelNodes ws z d).1, (peelNodes ws z d).2)
      | _ => ([], p)
    | _ => ([], p)

theorem peelNodes_map (ws : WordProgram) : ∀ (p d : ℕ), (peelNodes ws p d).1.map ws.word = (peel ws p d).1
  | p, 0 => rfl
  | p, d + 1 => by
      simp only [peelNodes, peel]
      rcases h : nodeAt ws p with _ | ⟨a, o⟩ | ⟨l, x⟩ | y
      · rfl
      · rfl
      · simp only []
        rcases h' : nodeAt ws l with _ | ⟨a', o'⟩ | ⟨l', z⟩ | y'
        · rfl
        · rfl
        · simp only [List.map_cons, peelNodes_map ws z d]
        · rfl
      · rfl

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)

attribute [local instance] Classical.propDecidable

variable {s : Bool} {Act : Set (GramMsg (routeTable X (routeTyping X)).q (routeLetters X).K.K)}
  (F : (routeTable X (routeTyping X)).RayFamily s Act)
  (B : KitBlocks X) (ws : WordProgram)

/-- The index of a listed readout `k` of the side. -/
def decSym (k : ℕ) : ℕ := F.symOf ((𝕋).decoderRay s (B.label s k) (B.wl (B.block s k)))

/-- The table of a node: the wrap by its string, or by its dual. -/
def tabOfNode (p : ℕ) (dual : Bool) : List ℕ :=
  if dual then ((nodeTabs F B.wl ws).getD p (idPair F)).2 else ((nodeTabs F B.wl ws).getD p (idPair F)).1

mutual
/-- **The line of a tree of a record**, computed on the tree from the tables. -/
def evalT : RTree → ℕ
  | .equality cs => evalF cs (unitSym F)
  | .crossing _ p inv c => tabAt (tabOfNode F B ws p (!inv)) (evalT c)
  | .readout _ k p d => (peelNodes ws p d).1.foldr (fun x acc => tabAt (tabOfNode F B ws x true) acc) (decSym F B k)
  | .corner _ => unitSym F

/-- The line of the trees of a forest in front of a line. -/
def evalF : RForest → ℕ → ℕ
  | .nil, acc => acc
  | .cons t rest, acc => evalF rest (copySym F (evalT t) acc)
end

theorem cforestG_good_inv : ∀ (cs : CForest) (acc : GTree), (cforestG B s cs acc).Good (𝕋) s → acc.Good (𝕋) s
  | .nil, _, h => h
  | .cons _ rest, _, h => (cforestG_good_inv rest _ h).2

theorem readoutC_foldr (nm : Naming) (key k : ℕ) :
    ∀ (xs : List ℕ) (start len : ℕ), (ctreeG B s (readoutC nm key k (xs.map ws.word) start len)).Good (𝕋) s →
      xs.foldr (fun x acc => tabAt (tabOfNode F B ws x true) acc) (decSym F B k) < n F ∧
      val F (xs.foldr (fun x acc => tabAt (tabOfNode F B ws x true) acc) (decSym F B k)) =
        (ctreeG B s (readoutC nm key k (xs.map ws.word) start len)).ray (𝕋) s
  | [], start, len, good => by
      have mem := GTree.ray_mem F _ good
      exact ⟨F.symOf_lt mem, F.getD_symOf mem⟩
  | x :: xs, start, len, good => by
      simp only [List.map_cons, readoutC, ctreeG] at good ⊢
      obtain ⟨ih₁, ih₂⟩ := readoutC_foldr nm key k xs _ _ good.2.2
      obtain ⟨r₁, r₂⟩ := ((repPair_nodeTabs F B.old ws x).2.2 _ ih₁)
      have e : tabOfNode F B ws x true = ((nodeTabs F B.wl ws).getD x (idPair F)).2 := rfl
      simp only [List.foldr]
      rw [e]
      refine ⟨r₁, ?_⟩
      rw [r₂, ih₂, Section14RecordKit.expandW_dualWord]
      rfl

mutual
theorem evalT_spec : ∀ t : RTree, (ctreeG B s (t.toCTree ws nm0)).Good (𝕋) s →
    evalT F B ws t < n F ∧ val F (evalT F B ws t) = (ctreeG B s (t.toCTree ws nm0)).ray (𝕋) s
  | .equality cs, good => by
      simp only [RTree.toCTree, ctreeG] at good ⊢
      exact evalF_spec cs _ _ (unit_spec F).1 (unit_spec F).2 trivial good
  | .crossing _ p inv c, good => by
      simp only [RTree.toCTree, ctreeG] at good ⊢
      obtain ⟨ih₁, ih₂⟩ := evalT_spec c good.2.2
      have rp := repPair_nodeTabs F B.old ws p
      cases inv
      · obtain ⟨r₁, r₂⟩ := rp.2.2 _ ih₁
        refine ⟨by simpa [evalT, tabOfNode] using r₁, ?_⟩
        simp only [evalT, tabOfNode, Bool.not_false, if_true]
        rw [r₂, ih₂, crossWord, if_neg Bool.false_ne_true, ← Section14RecordKit.expandW_dualWord]
        rfl
      · obtain ⟨r₁, r₂⟩ := rp.1.2 _ ih₁
        refine ⟨by simpa [evalT, tabOfNode] using r₁, ?_⟩
        simp only [evalT, tabOfNode, Bool.not_true, Bool.false_eq_true, if_false]
        rw [r₂, ih₂, crossWord, if_pos rfl, Section14RecordKit.expandW_dualWord, dualWord_dualWord_eq]
        rfl
  | .readout key k p d, good => by
      simp only [RTree.toCTree] at good ⊢
      rw [← peelNodes_map] at good ⊢
      exact readoutC_foldr F B ws nm0 key k _ _ _ good
  | .corner _, _ => unit_spec F

theorem evalF_spec : ∀ (cs : RForest) (i : ℕ) (acc : GTree), i < n F → val F i = acc.ray (𝕋) s →
    acc.Good (𝕋) s → (cforestG B s (cs.toCForest ws nm0) acc).Good (𝕋) s →
    evalF F B ws cs i < n F ∧ val F (evalF F B ws cs i) = (cforestG B s (cs.toCForest ws nm0) acc).ray (𝕋) s
  | .nil, i, acc, hi, hv, _, _ => ⟨hi, hv⟩
  | .cons t rest, i, acc, hi, hv, hacc, good => by
      simp only [RForest.toCForest, cforestG] at good ⊢
      have gp : (GTree.prod (ctreeG B s (t.toCTree ws nm0)) acc).Good (𝕋) s := cforestG_good_inv B _ _ good
      obtain ⟨t₁, t₂⟩ := evalT_spec t gp.1
      obtain ⟨c₁, c₂⟩ := copy_spec F gp.1 hacc t₂ hv
      exact evalF_spec rest _ _ c₁ c₂ gp good
end

/-- **The answer of the test at a line**: `none` for a zero line of `A_ψ A_ψ^*`, and otherwise the wire type of the
first base vector of the side whose projection fixes it. -/
def outSym (i : ℕ) : Option ℕ :=
  (match counitRay (val F i) with
    | none => none
    | some G => ((routeTable X (routeTyping X)).vacua s).find? fun ω =>
        rangeRay (IslandGram.readChart (routeTable X (routeTyping X)) (routeExtraction X) s (routeIslands X s).chart ω)
          (some G)).map (bankBlock s)

end Route

section RouteTest

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

attribute [local instance] Classical.propDecidable

/-- **The test of Lemma 14.22 computed by the tables**: the tables of the program, the line of the tree from them, and
the answer at that line. -/
def tableTest (W : RouteWireSystem X) (x : Bool × RTree × WordProgram) : Option ℕ :=
  outSym (W.rayFamily x.1) (evalT (W.rayFamily x.1) (routeBlocks X) x.2.2 x.2.1)

/-- **The tables compute the test** of Lemma 14.22, for every tree whose reading on the wires is good. -/
theorem tableTest_eq (W : RouteWireSystem X) (s : Bool) (t : RTree) (ws : WordProgram)
    (good : (detachedG X s t ws).Good (routeTable X (routeTyping X)) s) :
    tableTest W (s, t, ws) = detachedTest X (s, t, ws) := by
  unfold tableTest outSym detachedTest GTree.chooseWire GTree.rootRay
  rw [(evalT_spec (W.rayFamily s) (routeBlocks X) ws t good).2]
  simp only [detachedG]
  rcases counitRay (GTree.ray (routeTable X (routeTyping X)) s
    (ctreeG (routeBlocks X) s (RTree.toCTree ws nm0 t))) with _ | G <;> rfl

end RouteTest

end DetachedTables

end SymPlGH.Paper.Section14Record
