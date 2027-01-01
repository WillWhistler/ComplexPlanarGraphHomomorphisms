module

public import SymPlGH.Paper.Section14RecordNormMerged
public import SymPlGH.Paper.Section14RecordNormItems
public import SymPlGH.Paper.Section14RecordMoveM2InvKeys

/-!
# The contour of a tree in blocks (proof of Lemma 14.23, `Trees`)

The contour of a tree of a record, its corner leaves included, is a list of items and corners (`RTree.citems`);
the contour of its tree of the diagram is that list with every item spelt out by its legs (`cexp`,
`RTree.items_toCTree`). The steps of the normal form act on items one at a time (`liftSteps`). A list of items and
corners is a coarsening of another (`Coarse`) when it is cut into blocks, each block made into one item or corner of
the other by the steps, with the same legs, a corner alone in its block. Coarsenings join (`Coarse.append`) and
compose (`Coarse.trans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The contour with its corners -/

mutual
/-- **The contour of a tree with its corner leaves**: the near side of a crossing, the contour below it, its far
side; a readout leaf; a corner leaf. -/
def RTree.citems : RTree → List (RItem ⊕ ℕ)
  | .equality cs => cs.citems
  | .crossing key p _ c => .inl ⟨key, some false, p⟩ :: (c.citems ++ [.inl ⟨key, some true, p⟩])
  | .readout key _ p _ => [.inl ⟨key, none, p⟩]
  | .corner c => [.inr c]

/-- The contour of a forest with its corner leaves. -/
def RForest.citems : RForest → List (RItem ⊕ ℕ)
  | .nil => []
  | .cons t rest => t.citems ++ rest.citems
end

/-- **The legs of an item, or a corner**, as a piece of the contour of a tree of the diagram. -/
def cexp (ws : WordProgram) (nm : Naming) : RItem ⊕ ℕ → List (ℕ ⊕ ℕ)
  | .inl it => (it.legs ws nm).map Sum.inl
  | .inr c => [Sum.inr c]

mutual
theorem RTree.ritems_eq : ∀ t : RTree, t.ritems = t.citems.filterMap Sum.getLeft?
  | .equality cs => RForest.ritems_eq cs
  | .crossing key p _ c => by
    simp only [RTree.ritems, RTree.citems, List.filterMap_cons, List.filterMap_append, RTree.ritems_eq c]
    rfl
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.ritems_eq : ∀ cs : RForest, cs.ritems = cs.citems.filterMap Sum.getLeft?
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.ritems, RForest.citems, List.filterMap_append, RTree.ritems_eq t, RForest.ritems_eq rest]
end

theorem RForest.citems_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).citems = ts.flatMap RTree.citems
  | [] => rfl
  | t :: ts => by simp only [RForest.ofTrees, RForest.citems, RForest.citems_ofTrees ts, List.flatMap_cons]

theorem RForest.citems_trees : ∀ cs : RForest, cs.trees.flatMap RTree.citems = cs.citems
  | .nil => rfl
  | .cons t rest => by simp only [RForest.trees, List.flatMap_cons, RForest.citems, RForest.citems_trees rest]

theorem RTree.citems_spliceOne (t : RTree) : t.spliceOne.flatMap RTree.citems = t.citems := by
  cases t with
  | equality cs => simp only [RTree.spliceOne, RTree.citems, RForest.citems_trees]
  | _ => simp [RTree.spliceOne]

theorem RTree.citems_collapse (ts : List RTree) : (RTree.collapse ts).citems = ts.flatMap RTree.citems := by
  match ts with
  | [] => rfl
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => simp only [RTree.collapse, RTree.citems, RForest.citems_ofTrees]

mutual
/-- **The items of a tree name its keys and lie on the program below `b`.** -/
theorem RTree.citems_facts {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ it, Sum.inl it ∈ t.citems →
    it.key ∈ t.keys ∧ it.node < b
  | .equality cs, h, it, hi => RForest.citems_facts cs h it hi
  | .crossing key p _ c, h, it, hi => by
    have hi' : it = ⟨key, some false, p⟩ ∨ Sum.inl it ∈ c.citems ∨ it = ⟨key, some true, p⟩ := by
      simpa [RTree.citems, or_assoc] using hi
    rcases hi' with rfl | hi | rfl
    · exact ⟨by simp [RTree.keys], h.1⟩
    · obtain ⟨h₁, h₂⟩ := RTree.citems_facts c h.2 it hi
      exact ⟨by simp [RTree.keys, h₁], h₂⟩
    · exact ⟨by simp [RTree.keys], h.1⟩
  | .readout key _ p _, h, it, hi => by
    simp only [RTree.citems, List.mem_singleton] at hi
    cases hi; exact ⟨by simp [RTree.keys], h⟩
  | .corner _, _, it, hi => by simp [RTree.citems] at hi

theorem RForest.citems_facts {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ it, Sum.inl it ∈ cs.citems →
    it.key ∈ cs.keys ∧ it.node < b
  | .nil, _, it, hi => by simp [RForest.citems] at hi
  | .cons t rest, h, it, hi => by
    simp only [RForest.citems, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨h₁, h₂⟩ := RTree.citems_facts t h.1 it hi
      exact ⟨by simp [RForest.keys, h₁], h₂⟩
    · obtain ⟨h₁, h₂⟩ := RForest.citems_facts rest h.2 it hi
      exact ⟨by simp [RForest.keys, h₁], h₂⟩
end

/-! ## The contour of the tree of the diagram -/

theorem names_add (nm : Naming) (key side start a b : ℕ) :
    names nm key side start (a + b) = names nm key side start a ++ names nm key side (start + a) b := by
  simp only [names, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Function.comp_def, Nat.add_assoc]

theorem readoutC_items (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), Fits Xs len →
      (readoutC nm key k Xs start len).items = (names nm key readSide start len).map Sum.inl
  | [], start, len, _ => by simp [readoutC, CTree.items]
  | X :: Xs, start, len, hf => by
    obtain ⟨h₁, h₂⟩ := hf
    simp only [readoutC, CTree.items, readoutC_items nm key k Xs (start + X.length) _ h₂]
    have e : len = X.length + (len - 2 * X.length) + X.length := by omega
    conv_rhs => rw [e, names_add, names_add]
    have e' : start + (X.length + (len - 2 * X.length)) = start + (len - X.length) := by omega
    rw [e']
    simp [List.map_append]

mutual
/-- **The contour of the tree of the diagram** is the contour of the tree, every item spelt out by its legs. -/
theorem RTree.items_toCTree (ws : WordProgram) (nm : Naming) : ∀ t : RTree, t.ReadoutsFit ws →
    (t.toCTree ws nm).items = t.citems.flatMap (cexp ws nm)
  | .equality cs, h => by
    simp only [RTree.toCTree, CTree.items, RTree.citems]
    exact RForest.items_toCForest ws nm cs h
  | .crossing key p inv c, h => by
    simp only [RTree.toCTree, CTree.items, RTree.citems, List.flatMap_cons, List.flatMap_append,
      RTree.items_toCTree ws nm c h, length_crossWord]
    simp [cexp, RItem.legs, RItem.sideCode]
  | .readout key k p d, h => by
    simp only [RTree.toCTree, RTree.citems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [readoutC_items nm key k _ 0 _ h]
    rfl
  | .corner c, _ => rfl

theorem RForest.items_toCForest (ws : WordProgram) (nm : Naming) : ∀ cs : RForest,
    RTree.ReadoutsFit ws (.equality cs) → (cs.toCForest ws nm).items = cs.citems.flatMap (cexp ws nm)
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.toCForest, CForest.items, RForest.citems, List.flatMap_append,
      RTree.items_toCTree ws nm t h.1, RForest.items_toCForest ws nm rest h.2]
end

/-! ## The steps item by item -/

theorem NormStep.applyAll_nil (l : List RItem) : NormStep.applyAll [] l = l := rfl

theorem NormStep.applyAll_append (s₁ s₂ : List NormStep) (l : List RItem) :
    NormStep.applyAll (s₁ ++ s₂) l = NormStep.applyAll s₂ (NormStep.applyAll s₁ l) := by
  simp [NormStep.applyAll, List.foldl_append]

theorem NormStep.applyAll_append_items : ∀ (s : List NormStep) (a b : List RItem),
    NormStep.applyAll s (a ++ b) = NormStep.applyAll s a ++ NormStep.applyAll s b
  | [], _, _ => rfl
  | x :: s, a, b => by
    show NormStep.applyAll s (x.applyItems (a ++ b)) = NormStep.applyAll s (x.applyItems a) ++
      NormStep.applyAll s (x.applyItems b)
    rw [NormStep.applyItems_append, NormStep.applyAll_append_items s]

theorem NormStep.applyAll_eq_flatMap (s : List NormStep) :
    ∀ l : List RItem, NormStep.applyAll s l = l.flatMap fun it => NormStep.applyAll s [it]
  | [] => by
    induction s with
    | nil => rfl
    | cons x s ih =>
      show NormStep.applyAll s (x.applyItems []) = _
      cases x <;> exact ih
  | it :: l => by
    rw [show it :: l = [it] ++ l from rfl, NormStep.applyAll_append_items, NormStep.applyAll_eq_flatMap s l]
    simp

theorem NormStep.applyAll_free : ∀ (s : List NormStep) (it : RItem), (∀ x ∈ s, ¬ x.Touches it) →
    NormStep.applyAll s [it] = [it]
  | [], _, _ => rfl
  | x :: s, it, h => by
    show NormStep.applyAll s (x.applyItems [it]) = [it]
    rw [NormStep.applyItems_free x [it] (by simpa using h x List.mem_cons_self)]
    exact NormStep.applyAll_free s it fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **The keys whose items a step reads.** -/
def NormStep.reads : NormStep → List ℕ
  | .stub key _ _ => [key]
  | .merge _ k₁ k₂ _ _ _ => [k₁, k₂]
  | .absorb _ kc kr _ _ _ => [kc, kr]

theorem NormStep.not_touches {x : NormStep} {it : RItem} (h : it.key ∉ x.reads) : ¬ x.Touches it := by
  cases x <;> simp_all [NormStep.reads, NormStep.Touches]

/-- **The steps on one item or corner**: an item becomes the items the steps make of it, a corner stays. -/
def liftSteps (steps : List NormStep) : RItem ⊕ ℕ → List (RItem ⊕ ℕ)
  | .inl it => (NormStep.applyAll steps [it]).map Sum.inl
  | .inr c => [.inr c]

theorem liftSteps_append (s₁ s₂ : List NormStep) (x : RItem ⊕ ℕ) :
    liftSteps (s₁ ++ s₂) x = (liftSteps s₁ x).flatMap (liftSteps s₂) := by
  cases x with
  | inl it =>
    simp only [liftSteps, NormStep.applyAll_append]
    rw [NormStep.applyAll_eq_flatMap s₂]
    simp [List.flatMap_map, List.map_flatMap]
    rfl
  | inr c => simp [liftSteps]

theorem liftSteps_nil (x : RItem ⊕ ℕ) : liftSteps [] x = [x] := by
  cases x <;> rfl

theorem liftSteps_free {s : List NormStep} {it : RItem} (h : ∀ x ∈ s, it.key ∉ x.reads) :
    liftSteps s (.inl it) = [.inl it] := by
  simp only [liftSteps, NormStep.applyAll_free s it fun x hx => NormStep.not_touches (h x hx)]
  rfl

theorem cexp_keep {ws ws' : WordProgram} {nm nm' : Naming} {it : RItem} (hw : ∃ more, ws' = ws ++ more)
    (hn : it.node < ws.length) (hk : ∀ side i, nm' it.key side i = nm it.key side i) :
    cexp ws' nm' (.inl it) = cexp ws nm (.inl it) := by
  obtain ⟨more, rfl⟩ := hw
  simp only [cexp, RItem.legs, WordProgram.word_append ws more hn, names_congr nm nm' _ _ _ _ (hk _)]

/-! ## Coarsenings -/

/-- **A block made into one item or corner**: the steps make the block into it, the block has its legs, and a
corner is alone in its block while an item is made of items only. -/
structure NBlock (steps : List NormStep) (ws : WordProgram) (nm : Naming) (ws' : WordProgram) (nm' : Naming)
    (B : List (RItem ⊕ ℕ)) (x : RItem ⊕ ℕ) : Prop where
  map : B.flatMap (liftSteps steps) = [x]
  legs : B.flatMap (cexp ws nm) = cexp ws' nm' x
  shape : (∃ c, B = [.inr c] ∧ x = .inr c) ∨ ((∃ it, x = .inl it) ∧ ∀ y ∈ B, ∃ it, y = .inl it)

/-- **A coarsening**: the first list is cut into blocks, each made into the item or corner of the second at its
place. -/
def Coarse (steps : List NormStep) (ws : WordProgram) (nm : Naming) (ws' : WordProgram) (nm' : Naming)
    (L L' : List (RItem ⊕ ℕ)) : Prop :=
  ∃ bs : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ)), L = (bs.map Prod.fst).flatten ∧ L' = bs.map Prod.snd ∧
    ∀ b ∈ bs, NBlock steps ws nm ws' nm' b.1 b.2

section Coarse

variable {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming}

theorem Coarse.nil : Coarse steps ws nm ws' nm' [] [] := ⟨[], rfl, rfl, by simp⟩

theorem Coarse.append {L₁ L₁' L₂ L₂' : List (RItem ⊕ ℕ)} (h₁ : Coarse steps ws nm ws' nm' L₁ L₁')
    (h₂ : Coarse steps ws nm ws' nm' L₂ L₂') : Coarse steps ws nm ws' nm' (L₁ ++ L₂) (L₁' ++ L₂') := by
  obtain ⟨b₁, rfl, rfl, k₁⟩ := h₁
  obtain ⟨b₂, rfl, rfl, k₂⟩ := h₂
  refine ⟨b₁ ++ b₂, by simp, by simp, fun b hb => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact k₁ b hb
  · exact k₂ b hb

theorem Coarse.single {B : List (RItem ⊕ ℕ)} {x : RItem ⊕ ℕ} (h : NBlock steps ws nm ws' nm' B x) :
    Coarse steps ws nm ws' nm' B [x] :=
  ⟨[(B, x)], by simp, rfl, by simpa using h⟩

theorem Coarse.cons {B L L' : List (RItem ⊕ ℕ)} {x : RItem ⊕ ℕ} (h : NBlock steps ws nm ws' nm' B x)
    (hL : Coarse steps ws nm ws' nm' L L') : Coarse steps ws nm ws' nm' (B ++ L) (x :: L') :=
  Coarse.append (L₁' := [x]) (Coarse.single h) hL

/-- **Items and corners that the steps leave alone, with their legs, are their own coarsening.** -/
theorem Coarse.id {L : List (RItem ⊕ ℕ)}
    (h : ∀ y ∈ L, liftSteps steps y = [y] ∧ cexp ws nm y = cexp ws' nm' y) : Coarse steps ws nm ws' nm' L L := by
  refine ⟨L.map fun y => ([y], y), ?_, ?_, fun b hb => ?_⟩
  · clear h; induction L with
    | nil => rfl
    | cons y L ih => simp only [List.map_cons, List.flatten_cons]; exact congrArg _ ih
  · clear h; induction L with
    | nil => rfl
    | cons y L ih => simp only [List.map_cons]; exact congrArg _ ih
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  obtain ⟨h₁, h₂⟩ := h y hy
  refine ⟨by simpa using h₁, by simpa using h₂, ?_⟩
  cases y with
  | inl it => exact .inr ⟨⟨it, rfl⟩, by simp⟩
  | inr c => exact .inl ⟨c, rfl, rfl⟩

theorem group_of_map {α β γ : Type} (f : α → β) :
    ∀ (cs : List (List β × γ)) (bs : List α), bs.map f = (cs.map Prod.fst).flatten →
      ∃ gs : List (List α), bs = gs.flatten ∧ List.Forall₂ (fun g c => g.map f = c.1) gs cs
  | [], bs, h => ⟨[], by simpa using h, .nil⟩
  | c :: cs, bs, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨l₁, l₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp h
    obtain ⟨gs, rfl, hg⟩ := group_of_map f cs l₂ e₂
    exact ⟨l₁ :: gs, by simp, .cons e₁ hg⟩

theorem flatten_map_single {α β : Type} (f : α → β) : ∀ g : List α, (g.map fun b => [f b]).flatten = g.map f
  | [] => rfl
  | b :: g => by simp [flatten_map_single f g]

theorem flatten_map_comp {α β γ : Type} (f : α → β) (h : β → List γ) :
    ∀ g : List α, (g.map fun b => h (f b)).flatten = (g.map f).flatMap h
  | [] => rfl
  | b :: g => by simp [flatten_map_comp f h g]

theorem flatMap_flatten_fst {α β : Type} (f : α → List β) :
    ∀ g : List (List α × α), ((g.map Prod.fst).flatten).flatMap f = (g.map fun b => b.1.flatMap f).flatten
  | [] => rfl
  | b :: g => by simp [List.flatMap_append, flatMap_flatten_fst f g]

theorem NBlock.trans {s₁ s₂ : List NormStep} {ws'' : WordProgram} {nm'' : Naming}
    {g : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ))} {c : List (RItem ⊕ ℕ) × (RItem ⊕ ℕ)}
    (hg : ∀ b ∈ g, NBlock s₁ ws nm ws' nm' b.1 b.2) (he : g.map Prod.snd = c.1)
    (hc : NBlock s₂ ws' nm' ws'' nm'' c.1 c.2) :
    NBlock (s₁ ++ s₂) ws nm ws'' nm'' (g.map Prod.fst).flatten c.2 := by
  have e₁ : (g.map fun b => b.1.flatMap (liftSteps s₁)) = g.map fun b => [b.2] :=
    List.map_congr_left fun b hb => (hg b hb).map
  have e₂ : (g.map fun b => b.1.flatMap (cexp ws nm)) = g.map fun b => cexp ws' nm' b.2 :=
    List.map_congr_left fun b hb => (hg b hb).legs
  refine ⟨?_, ?_, ?_⟩
  · have : ((g.map Prod.fst).flatten).flatMap (liftSteps (s₁ ++ s₂)) =
        (((g.map Prod.fst).flatten).flatMap (liftSteps s₁)).flatMap (liftSteps s₂) := by
      rw [List.flatMap_assoc]
      congr 1
      funext y
      exact liftSteps_append s₁ s₂ y
    rw [this, flatMap_flatten_fst, e₁, flatten_map_single Prod.snd, he]
    exact hc.map
  · rw [flatMap_flatten_fst, e₂, ← hc.legs, ← he]
    exact flatten_map_comp Prod.snd (cexp ws' nm') g
  · rcases hc.shape with ⟨k, hk, hx⟩ | ⟨hx, hall⟩
    · rw [hk] at he
      match g, he, hg with
      | [], he, _ => simp at he
      | [b], he, hg =>
        have he' : b.2 = .inr k := by simpa using he
        have hb := (hg b (by simp)).shape
        rcases hb with ⟨k', hk', hx'⟩ | ⟨⟨it, hit⟩, _⟩
        · rw [he'] at hx'
          cases hx'
          exact .inl ⟨k, by simp [hk'], hx⟩
        · rw [he'] at hit; cases hit
      | _ :: _ :: _, he, _ => simp at he
    · refine .inr ⟨hx, fun y hy => ?_⟩
      obtain ⟨B, hB, hyB⟩ := List.mem_flatten.mp hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
      have hb2 : b.2 ∈ c.1 := by rw [← he]; exact List.mem_map_of_mem hb
      rcases (hg b hb).shape with ⟨k', hk', hx'⟩ | ⟨_, hall'⟩
      · obtain ⟨it, hit⟩ := hall b.2 hb2
        rw [hx'] at hit; cases hit
      · exact hall' y hyB

theorem Coarse.trans_aux {s₁ s₂ : List NormStep} {ws'' : WordProgram} {nm'' : Naming} :
    ∀ (gs : List (List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ)))) (cs : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ))),
      List.Forall₂ (fun g c => g.map Prod.snd = c.1) gs cs →
      (∀ b ∈ gs.flatten, NBlock s₁ ws nm ws' nm' b.1 b.2) → (∀ c ∈ cs, NBlock s₂ ws' nm' ws'' nm'' c.1 c.2) →
      Coarse (s₁ ++ s₂) ws nm ws'' nm'' ((gs.flatten.map Prod.fst).flatten) (cs.map Prod.snd)
  | [], [], .nil, _, _ => Coarse.nil
  | g :: gs, c :: cs, .cons he hrest, hb, hc => by
    have h₁ := NBlock.trans (fun b h => hb b (by simp [h])) he (hc c (by simp))
    have h₂ := Coarse.trans_aux gs cs hrest (fun b h => hb b (by simp at h ⊢; exact Or.inr h))
      (fun c' h => hc c' (by simp [h]))
    have := Coarse.cons h₁ h₂
    simpa [List.map_append, List.flatten_append] using this

/-- **Coarsenings compose.** -/
theorem Coarse.trans {s₁ s₂ : List NormStep} {ws'' : WordProgram} {nm'' : Naming} {L L' L'' : List (RItem ⊕ ℕ)}
    (h₁ : Coarse s₁ ws nm ws' nm' L L') (h₂ : Coarse s₂ ws' nm' ws'' nm'' L' L'') :
    Coarse (s₁ ++ s₂) ws nm ws'' nm'' L L'' := by
  obtain ⟨bs, rfl, rfl, k₁⟩ := h₁
  obtain ⟨cs, he, rfl, k₂⟩ := h₂
  obtain ⟨gs, rfl, hg⟩ := group_of_map Prod.snd cs bs he
  exact Coarse.trans_aux gs cs hg k₁ k₂

/-- What a coarsening keeps: the items the steps make, and the legs. -/
theorem Coarse.map_eq {L L' : List (RItem ⊕ ℕ)} (h : Coarse steps ws nm ws' nm' L L') :
    L.flatMap (liftSteps steps) = L' ∧ L.flatMap (cexp ws nm) = L'.flatMap (cexp ws' nm') := by
  obtain ⟨bs, rfl, rfl, k⟩ := h
  refine ⟨?_, ?_⟩
  · rw [flatMap_flatten_fst, List.map_congr_left fun b hb => (k b hb).map]
    exact flatten_map_single Prod.snd bs
  · rw [flatMap_flatten_fst, List.map_congr_left fun b hb => (k b hb).legs]
    exact flatten_map_comp Prod.snd (cexp ws' nm') bs

end Coarse

end SymPlGH.Paper.Section14Record
