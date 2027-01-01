module

public import SymPlGH.Paper.Section14RecordNorm

/-!
# The normal form of a tree of a record keeps its diagram (proof of Lemma 14.23, `Trees`)

* `RTree.norm_spec`: the program grows by appended nodes and refers backwards, the keys of the new crossings and
  readout leaves are fresh, the naming changes only at them, the result refers to the program, its readout leaves fit
  their strings, and its tree of the diagram agrees with that of the tree with its crossings on legs that end nowhere
  removed.
* `RTree.norm_normal`: the result is in normal form when the tree has a leaf.
* `RTree.norm_counts`: at most three program nodes and at most one key for each crossing removed, no new tree node,
  the same corner and readout leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open


/-! ## Programs and trees under appended nodes -/

theorem Backward.snoc' {ws : WordProgram} (hB : Backward ws) {n : WordNode ℕ ℕ}
    (hc : ∀ x y, n = .cat x y → x < ws.length ∧ y < ws.length) (hd : ∀ x, n = .dual x → x < ws.length) :
    Backward (ws ++ [n]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases h : i < ws.length
  · rw [List.getElem_append_left h]
    have := hB i h
    split at this <;> simp_all
  · obtain rfl : i = ws.length := by omega
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rcases n with _ | _ | ⟨x, y⟩ | x
    · trivial
    · trivial
    · exact hc x y rfl
    · exact hd x rfl

theorem Backward.snoc_cat' {ws : WordProgram} (hB : Backward ws) {x y : ℕ} (hx : x < ws.length)
    (hy : y < ws.length) : Backward (ws ++ [.cat x y]) :=
  hB.snoc' (fun _ _ h => by cases h; exact ⟨hx, hy⟩) (fun _ h => by cases h)

theorem Backward.snoc_dual' {ws : WordProgram} (hB : Backward ws) {x : ℕ} (hx : x < ws.length) :
    Backward (ws ++ [.dual x]) :=
  hB.snoc' (fun _ _ h => by cases h) (fun _ h => by cases h; exact hx)

theorem Backward.absorbNodes' {ws : WordProgram} (hB : Backward ws) {p z : ℕ} (hp : p < ws.length)
    (hz : z < ws.length) (inv : Bool) : Backward (ws ++ absorbNodes ws p z inv) := by
  have h₁ := hB.snoc_dual' hp
  cases inv
  · have h₂ := h₁.snoc_cat' (x := ws.length) (y := z) (by simp) (by simp; omega)
    have h₃ := h₂.snoc_cat' (x := ws.length + 1) (y := p) (by simp) (by simp; omega)
    simpa [absorbNodes] using h₃
  · have h₂ := h₁.snoc_cat' (x := p) (y := z) (by simp; omega) (by simp; omega)
    have h₃ := h₂.snoc_cat' (x := ws.length + 1) (y := ws.length) (by simp) (by simp)
    simpa [absorbNodes] using h₃

mutual
theorem RTree.nodesBelow_le {b b' : ℕ} (hb : b ≤ b') : ∀ t : RTree, t.NodesBelow b → t.NodesBelow b'
  | .equality cs, h => RForest.nodesBelow_le hb cs h
  | .crossing _ _ _ c, h => ⟨by have := h.1; omega, RTree.nodesBelow_le hb c h.2⟩
  | .readout _ _ _ _, h => by simp only [RTree.NodesBelow] at h ⊢; omega
  | .corner _, _ => trivial

theorem RForest.nodesBelow_le {b b' : ℕ} (hb : b ≤ b') : ∀ cs : RForest, cs.NodesBelow b → cs.NodesBelow b'
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.nodesBelow_le hb t h.1, RForest.nodesBelow_le hb rest h.2⟩
end

mutual
theorem RTree.readoutsFit_of_append (ws more : WordProgram) (hB : Backward ws) :
    ∀ t : RTree, t.NodesBelow ws.length → t.ReadoutsFit ws → t.ReadoutsFit (ws ++ more)
  | .equality cs, hn, hf => RForest.readoutsFit_of_append ws more hB cs hn hf
  | .crossing _ _ _ c, hn, hf => RTree.readoutsFit_of_append ws more hB c hn.2 hf
  | .readout _ _ p d, hn, hf => by
    simp only [RTree.ReadoutsFit, RTree.NodesBelow] at hn hf ⊢
    rw [peel_append ws more hB d p hn, WordProgram.word_append ws more hn]
    exact hf
  | .corner _, _, _ => trivial

theorem RForest.readoutsFit_of_append (ws more : WordProgram) (hB : Backward ws) :
    ∀ cs : RForest, cs.NodesBelow ws.length → RTree.ReadoutsFit ws (.equality cs) →
      RTree.ReadoutsFit (ws ++ more) (.equality cs)
  | .nil, _, _ => trivial
  | .cons t rest, hn, hf => ⟨RTree.readoutsFit_of_append ws more hB t hn.1 hf.1,
      RForest.readoutsFit_of_append ws more hB rest hn.2 hf.2⟩
end

/-- Agreeing trees stay agreeing below a strip. -/
theorem CTree.Agrees.under_strip {Kt : OpenKit} {sd : Bool} {t t' : CTree} (h : CTree.Agrees Kt sd t t') (W : Word)
    (a b : List ℕ) : CTree.Agrees Kt sd (.strip W a b t) (.strip W a b t') := by
  refine ⟨?_, ?_, fun p _ κ ℓ => ?_⟩
  · simp only [CTree.items, h.1]
  · simp only [CTree.word, h.2.1]
  · simp only [CTree.val]
    exact Finset.sum_congr rfl fun i _ => by rw [h.2.2 i.val i.isLt]

theorem CTree.Agrees.flip {Kt : OpenKit} {sd : Bool} {t t' : CTree} (h : CTree.Agrees Kt sd t t') :
    CTree.Agrees Kt sd t' t :=
  ⟨h.1.symm, h.2.1.symm, fun p hp κ ℓ => (h.2.2 p hp κ ℓ).symm⟩

/-- Two strips on a leg agree with one strip through the concatenated word, inner word first. -/
theorem agrees_two_strips (Kt : OpenKit) (sd : Bool) (W₁ W₂ : Word) (a₁ b₁ a₂ b₂ : List ℕ) (c : CTree)
    (la₂ : a₂.length = W₂.length) (lb₂ : b₂.length = W₂.length) :
    CTree.Agrees Kt sd (.strip W₁ a₁ b₁ (.strip W₂ a₂ b₂ c)) (.strip (W₂ ++ W₁) (a₁ ++ a₂) (b₂ ++ b₁) c) := by
  refine ⟨?_, ?_, fun p _ κ ℓ => strip_strip_val _ W₁ W₂ a₁ b₁ a₂ b₂ c p κ ℓ la₂ lb₂⟩
  · simp [CTree.items, List.append_assoc]
  · simp [CTree.word, List.append_assoc]

/-! ## Namings -/

theorem normNaming_append (l₁ l₂ : List NormStep) (nm : Naming) :
    normNaming (l₁ ++ l₂) nm = normNaming l₂ (normNaming l₁ nm) := by
  simp [normNaming, List.foldl_append]

theorem normNaming_single (x : NormStep) (nm : Naming) : normNaming [x] nm = x.naming nm := rfl

theorem mergeNaming_ne (nm : Naming) {key κ : ℕ} (k₁ k₂ n₁ n₂ : ℕ) (h : κ ≠ key) :
    mergeNaming nm key k₁ k₂ n₁ n₂ κ = nm κ := by
  funext s i
  simp [mergeNaming, h]

theorem absorbNaming_ne (nm : Naming) {key κ : ℕ} (kc kr n m : ℕ) (h : κ ≠ key) :
    absorbNaming nm key kc kr n m κ = nm κ := by
  funext s i
  simp [absorbNaming, h]

theorem NormOK.refl {s : (WordProgram × ℕ)} (hB : Backward s.1) : NormOK s s [] :=
  ⟨⟨[], by simp⟩, hB, le_refl _, fun _ _ _ => rfl⟩

theorem NormOK.trans {s₁ s₂ s₃ : (WordProgram × ℕ)} {l₁ l₂ : List NormStep} (h₁ : NormOK s₁ s₂ l₁) (h₂ : NormOK s₂ s₃ l₂) :
    NormOK s₁ s₃ (l₁ ++ l₂) := by
  obtain ⟨⟨m₁, e₁⟩, _, k₁, n₁⟩ := h₁
  obtain ⟨⟨m₂, e₂⟩, b₂, k₂, n₂⟩ := h₂
  refine ⟨⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩, b₂, le_trans k₁ k₂, fun nm κ hκ => ?_⟩
  rw [normNaming_append, n₂ _ κ (by omega), n₁ _ κ (by omega)]

/-! ## The node of two merged crossings -/

theorem word_dual_cat (ws : WordProgram) (x l r : ℕ) :
    (ws ++ [WordNode.dual x, WordNode.cat l r]).word (ws.length + 1) =
      (ws ++ [WordNode.dual x]).word l ++ (ws ++ [WordNode.dual x]).word r := by
  have e : ws ++ [WordNode.dual x, WordNode.cat l r] = (ws ++ [.dual x]) ++ [.cat l r] := by simp
  have l₁ : (ws ++ [WordNode.dual x]).length = ws.length + 1 := by simp
  rw [e, ← l₁, word_snoc]
  rfl

theorem word_dual_self (ws : WordProgram) (x : ℕ) :
    (ws ++ [WordNode.dual x]).word ws.length = WordNode.dualWord (ws.word x) := by
  rw [word_snoc]
  rfl

theorem mergeNodes_spec {ws : WordProgram} (hB : Backward ws) {p₁ p₂ : ℕ} (inv₁ inv₂ : Bool)
    (h₁ : p₁ < ws.length) (h₂ : p₂ < ws.length) :
    (∃ more, (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 = ws ++ more) ∧ Backward (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 ∧
      (mergeNodes ws p₁ inv₁ p₂ inv₂).1 < (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length ∧
      crossWord (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 (mergeNodes ws p₁ inv₁ p₂ inv₂).1
        (mergeNodes ws p₁ inv₁ p₂ inv₂).2.1 = crossWord ws p₂ inv₂ ++ crossWord ws p₁ inv₁ ∧
      (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length ≤ ws.length + 2 := by
  cases inv₁ <;> cases inv₂
  · simp only [mergeNodes, if_true]
    refine ⟨⟨_, rfl⟩, ?_, by simp, crossWord_mergeNode ws p₁ p₂ false h₁ h₂, by simp⟩
    exact hB.snoc_cat' h₂ h₁
  · simp only [mergeNodes, Bool.false_eq_true, if_false]
    have hd := hB.snoc_dual' h₂
    have hc := hd.snoc_cat' (x := ws.length) (y := p₁) (by simp) (by simp; omega)
    refine ⟨⟨_, rfl⟩, by simpa using hc, by simp, ?_, by simp⟩
    simp only [crossWord, Bool.false_eq_true, if_false, if_true]
    rw [word_dual_cat, word_dual_self, WordProgram.word_append ws _ h₁]
  · simp only [mergeNodes, Bool.true_eq_false, if_false, if_true]
    have hd := hB.snoc_dual' h₁
    have hc := hd.snoc_cat' (x := p₂) (y := ws.length) (by simp; omega) (by simp)
    refine ⟨⟨_, rfl⟩, by simpa using hc, by simp, ?_, by simp⟩
    simp only [crossWord, Bool.false_eq_true, if_false, if_true]
    rw [word_dual_cat, word_dual_self, WordProgram.word_append ws _ h₂]
  · simp only [mergeNodes, if_true]
    refine ⟨⟨_, rfl⟩, ?_, by simp, crossWord_mergeNode ws p₁ p₂ true h₁ h₂, by simp⟩
    exact hB.snoc_cat' h₁ h₂

theorem mergeNodes_length (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length ≤ ws.length + 2 := by
  unfold mergeNodes
  split
  · simp
  · split <;> simp

/-! ## Trees and forests from lists -/

theorem RForest.ofTrees_trees : ∀ cs : RForest, RForest.ofTrees cs.trees = cs
  | .nil => rfl
  | .cons t rest => by simp only [RForest.trees, RForest.ofTrees, RForest.ofTrees_trees rest]

theorem RForest.length_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [RForest.ofTrees, RForest.length, RForest.length_ofTrees ts]

theorem RForest.leaves_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).leaves = (ts.map RTree.leaves).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.leaves, RForest.leaves_ofTrees ts]

theorem RForest.nodes_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).nodes = (ts.map RTree.nodes).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.nodes, RForest.nodes_ofTrees ts]

theorem RForest.corners_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).corners = (ts.map RTree.corners).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.corners, RForest.corners_ofTrees ts]

theorem RForest.crossingKeys_ofTrees : ∀ ts : List RTree,
    (RForest.ofTrees ts).crossingKeys.length = (ts.map fun t => t.crossingKeys.length).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.crossingKeys, RForest.crossingKeys_ofTrees ts]

theorem RForest.readoutKeys_ofTrees : ∀ ts : List RTree,
    (RForest.ofTrees ts).readoutKeys.length = (ts.map fun t => t.readoutKeys.length).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.readoutKeys, RForest.readoutKeys_ofTrees ts]

theorem RForest.keys_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).keys = ts.flatMap RTree.keys
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.keys, RForest.keys_ofTrees ts]

theorem RForest.nodesBelow_ofTrees {b : ℕ} : ∀ ts : List RTree, (∀ u ∈ ts, u.NodesBelow b) →
    (RForest.ofTrees ts).NodesBelow b
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.nodesBelow_ofTrees ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.fit_ofTrees {ws : WordProgram} : ∀ ts : List RTree, (∀ u ∈ ts, u.ReadoutsFit ws) →
    RTree.ReadoutsFit ws (.equality (RForest.ofTrees ts))
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.fit_ofTrees ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem RForest.normal_ofTrees : ∀ ts : List RTree, (∀ u ∈ ts, u.NotEquality ∧ u.Normal) →
    (RForest.ofTrees ts).NoEquality ∧ (RForest.ofTrees ts).Normal
  | [], _ => ⟨trivial, trivial⟩
  | t :: ts, h => by
    have ih := RForest.normal_ofTrees ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨⟨(h t List.mem_cons_self).1, ih.1⟩, ⟨(h t List.mem_cons_self).2, ih.2⟩⟩

/-- The trees of a forest inherit what it says of each of them. -/
theorem RForest.mem_trees {u : RTree} : ∀ {cs : RForest}, u ∈ cs.trees →
    (∀ b, cs.NodesBelow b → u.NodesBelow b) ∧ (∀ κ ∈ u.keys, κ ∈ cs.keys) ∧
      (∀ ws, RTree.ReadoutsFit ws (.equality cs) → u.ReadoutsFit ws) ∧
      (cs.NoEquality → cs.Normal → u.NotEquality ∧ u.Normal)
  | .nil, h => by simp [RForest.trees] at h
  | .cons t rest, h => by
    simp only [RForest.trees, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨fun _ hb => hb.1, fun κ hκ => by simp [RForest.keys, hκ], fun _ hf => hf.1,
        fun he hn => ⟨he.1, hn.1⟩⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := RForest.mem_trees h
      exact ⟨fun b hb => h₁ b hb.2, fun κ hκ => by simp [RForest.keys, h₂ κ hκ],
        fun ws hf => h₃ ws hf.2, fun he hn => h₄ he.2 hn.2⟩

theorem RForest.sum_trees_leaves : ∀ cs : RForest, (cs.trees.map RTree.leaves).sum = cs.leaves
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.leaves, RForest.sum_trees_leaves rest]

theorem RForest.sum_trees_nodes : ∀ cs : RForest, (cs.trees.map RTree.nodes).sum = cs.nodes
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.nodes, RForest.sum_trees_nodes rest]

theorem RForest.sum_trees_corners : ∀ cs : RForest, (cs.trees.map RTree.corners).sum = cs.corners
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.corners, RForest.sum_trees_corners rest]

theorem RForest.sum_trees_crossingKeys : ∀ cs : RForest,
    (cs.trees.map fun t => t.crossingKeys.length).sum = cs.crossingKeys.length
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.crossingKeys, RForest.sum_trees_crossingKeys rest]

theorem RForest.sum_trees_readoutKeys : ∀ cs : RForest,
    (cs.trees.map fun t => t.readoutKeys.length).sum = cs.readoutKeys.length
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.readoutKeys, RForest.sum_trees_readoutKeys rest]

/-! ## Splicing and collapsing -/

theorem RTree.spliceOne_facts {t : RTree} {u : RTree} (hu : u ∈ t.spliceOne) :
    (∀ b, t.NodesBelow b → u.NodesBelow b) ∧ (∀ κ ∈ u.keys, κ ∈ t.keys) ∧
      (∀ ws, t.ReadoutsFit ws → u.ReadoutsFit ws) ∧
      (t = .equality .nil ∨ t.Normal → u.NotEquality ∧ u.Normal) := by
  cases t with
  | equality cs =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := RForest.mem_trees (cs := cs) hu
    refine ⟨h₁, fun κ hκ => by simpa [RTree.keys] using h₂ κ hκ, h₃, fun hn => ?_⟩
    rcases hn with hn | hn
    · cases hn
      simp [RTree.spliceOne, RForest.trees] at hu
    · exact h₄ hn.2.1 hn.2.2
  | crossing key p inv c =>
    simp only [RTree.spliceOne, List.mem_singleton] at hu
    subst hu
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun hn => ⟨trivial, hn.resolve_left (by simp)⟩⟩
  | readout key k p d =>
    simp only [RTree.spliceOne, List.mem_singleton] at hu
    subst hu
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ => ⟨trivial, trivial⟩⟩
  | corner c =>
    simp only [RTree.spliceOne, List.mem_singleton] at hu
    subst hu
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ => ⟨trivial, trivial⟩⟩

theorem RTree.spliceOne_sum (f : RTree → ℕ) (hf : ∀ cs : RForest, (cs.trees.map f).sum + 1 ≤ 1 + f (.equality cs))
    (t : RTree) : (t.spliceOne.map f).sum ≤ f t := by
  cases t with
  | equality cs => have := hf cs; simp only [RTree.spliceOne]; omega
  | _ => simp [RTree.spliceOne]

theorem RTree.spliceOne_sum_eq (f : RTree → ℕ) (hf : ∀ cs : RForest, (cs.trees.map f).sum = f (.equality cs))
    (t : RTree) : (t.spliceOne.map f).sum = f t := by
  cases t with
  | equality cs => simp only [RTree.spliceOne]; exact hf cs
  | _ => simp [RTree.spliceOne]

theorem RTree.collapse_facts {ts : List RTree} {b : ℕ} {ws : WordProgram} {B : ℕ}
    (hb : ∀ u ∈ ts, u.NodesBelow b) (hk : ∀ u ∈ ts, ∀ κ ∈ u.keys, κ < B) (hf : ∀ u ∈ ts, u.ReadoutsFit ws) :
    (RTree.collapse ts).NodesBelow b ∧ (∀ κ ∈ (RTree.collapse ts).keys, κ < B) ∧
      (RTree.collapse ts).ReadoutsFit ws := by
  match ts with
  | [] => exact ⟨trivial, fun κ h => by simp [RTree.collapse, RTree.keys, RForest.keys] at h, trivial⟩
  | [t] => exact ⟨hb t (by simp), hk t (by simp), hf t (by simp)⟩
  | t :: u :: ts =>
    refine ⟨RForest.nodesBelow_ofTrees _ hb, fun κ h => ?_, RForest.fit_ofTrees _ hf⟩
    simp only [RTree.collapse, RTree.keys, RForest.keys_ofTrees, List.mem_flatMap] at h
    obtain ⟨v, hv, hκ⟩ := h
    exact hk v hv κ hκ

theorem RTree.collapse_normal {ts : List RTree} (h : ∀ u ∈ ts, u.NotEquality ∧ u.Normal) :
    RTree.collapse ts = .equality .nil ∨ (RTree.collapse ts).Normal := by
  match ts with
  | [] => exact .inl rfl
  | [t] => exact .inr (h t (by simp)).2
  | t :: u :: ts =>
    right
    obtain ⟨h₁, h₂⟩ := RForest.normal_ofTrees _ h
    exact ⟨by rw [RForest.length_ofTrees]; simp, h₁, h₂⟩

theorem RTree.collapse_sum (f : RTree → ℕ) (ts : List RTree) (hf : ∀ ts : List RTree, 2 ≤ ts.length →
    f (.equality (RForest.ofTrees ts)) ≤ 1 + (ts.map f).sum) (h0 : f (.equality .nil) ≤ 1) :
    f (RTree.collapse ts) ≤ 1 + (ts.map f).sum := by
  match ts with
  | [] => simpa [RTree.collapse] using h0
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => exact hf _ (by simp)

theorem RTree.collapse_sum_eq (f : RTree → ℕ) (ts : List RTree)
    (hf : ∀ ts : List RTree, f (.equality (RForest.ofTrees ts)) = (ts.map f).sum) :
    f (RTree.collapse ts) = (ts.map f).sum := by
  match ts with
  | [] => exact hf []
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => exact hf _

/-! ## Contours of forests from lists -/

theorem CForest.items_ofList_append : ∀ X Y : List CTree,
    (CForest.ofList (X ++ Y)).items = (CForest.ofList X).items ++ (CForest.ofList Y).items
  | [], _ => rfl
  | x :: X, Y => by simp [CForest.ofList, CForest.items, CForest.items_ofList_append X Y]

theorem CForest.word_ofList_append (K : StrandKit) : ∀ X Y : List CTree,
    (CForest.ofList (X ++ Y)).word K = (CForest.ofList X).word K ++ (CForest.ofList Y).word K
  | [], _ => rfl
  | x :: X, Y => by simp [CForest.ofList, CForest.word, CForest.word_ofList_append K X Y]

theorem CForest.val_ofList_append (K : StrandKit) (p : ℕ) (κ ℓ : ℕ → ℕ) : ∀ X Y : List CTree,
    (CForest.ofList (X ++ Y)).val K p κ ℓ = (CForest.ofList X).val K p κ ℓ * (CForest.ofList Y).val K p κ ℓ
  | [], _ => by simp [CForest.ofList, CForest.val]
  | x :: X, Y => by
    simp only [List.cons_append, CForest.ofList, CForest.val, CForest.val_ofList_append K p κ ℓ X Y]
    ring

theorem agrees_copy_append {Kt : OpenKit} {sd : Bool} {X Y : List CTree} {a : CTree} {R : CForest}
    (h₁ : CTree.Agrees Kt sd (.copy (CForest.ofList X)) a) (h₂ : CTree.Agrees Kt sd (.copy (CForest.ofList Y)) (.copy R)) :
    CTree.Agrees Kt sd (.copy (CForest.ofList (X ++ Y))) (.copy (.cons a R)) := by
  obtain ⟨i₁, w₁, v₁⟩ := h₁
  obtain ⟨i₂, w₂, v₂⟩ := h₂
  simp only [CTree.items, CTree.word, CTree.val] at i₁ w₁ v₁ i₂ w₂ v₂
  refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
  · simp only [CTree.items, CForest.items, CForest.items_ofList_append, i₁, i₂]
  · simp only [CTree.word, CForest.word, CForest.word_ofList_append, w₁, w₂]
  · simp only [CTree.val, CForest.val, CForest.val_ofList_append, v₁ p hp κ ℓ, v₂ p hp κ ℓ]

theorem agrees_copy_single (Kt : OpenKit) (sd : Bool) (a : CTree) : CTree.Agrees Kt sd (.copy (.cons a .nil)) a := by
  refine ⟨?_, ?_, fun p _ κ ℓ => ?_⟩
  · simp [CTree.items, CForest.items]
  · simp [CTree.word, CForest.word]
  · simp [CTree.val, CForest.val]

theorem agrees_spliceOne (Kt : OpenKit) (sd : Bool) (ws : WordProgram) (nm : Naming) (t : RTree) :
    CTree.Agrees Kt sd (.copy (CForest.ofList (t.spliceOne.map fun u => u.toCTree ws nm))) (t.toCTree ws nm) := by
  cases t with
  | equality cs =>
    simp only [RTree.spliceOne, RTree.toCTree]
    rw [← RForest.toCForest_ofTrees, RForest.ofTrees_trees]
    exact CTree.Agrees.refl Kt sd _
  | _ => exact agrees_copy_single Kt sd _

theorem agrees_collapse (Kt : OpenKit) (sd : Bool) (ws : WordProgram) (nm : Naming) (ts : List RTree) :
    CTree.Agrees Kt sd ((RTree.collapse ts).toCTree ws nm) (.copy (CForest.ofList (ts.map fun u => u.toCTree ws nm))) := by
  match ts with
  | [] => exact CTree.Agrees.refl Kt sd _
  | [t] => exact (agrees_copy_single Kt sd _).flip
  | t :: u :: ts =>
    simp only [RTree.collapse, RTree.toCTree]
    rw [RForest.toCForest_ofTrees]
    exact CTree.Agrees.refl Kt sd _

/-! ## The tree with its stubs removed -/

mutual
theorem RTree.leaves_clearStubs : ∀ t : RTree, t.clearStubs.leaves = t.leaves
  | .equality cs => by simp only [RTree.clearStubs, RTree.leaves, RForest.leaves_clearStubs cs]
  | .crossing key p inv c => by
    simp only [RTree.clearStubs]
    split
    · next h => simp [RTree.leaves, RForest.leaves, h]
    · simp only [RTree.leaves, RTree.leaves_clearStubs c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.leaves_clearStubs : ∀ cs : RForest, cs.clearStubs.leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.clearStubs, RForest.leaves, RTree.leaves_clearStubs t, RForest.leaves_clearStubs rest]
end

mutual
theorem RTree.nodesBelow_clearStubs {b : ℕ} : ∀ t : RTree, t.NodesBelow b → t.clearStubs.NodesBelow b
  | .equality cs, h => RForest.nodesBelow_clearStubs cs h
  | .crossing key p inv c, h => by
    simp only [RTree.clearStubs]
    split
    · trivial
    · exact ⟨h.1, RTree.nodesBelow_clearStubs c h.2⟩
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.nodesBelow_clearStubs {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → cs.clearStubs.NodesBelow b
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.nodesBelow_clearStubs t h.1, RForest.nodesBelow_clearStubs rest h.2⟩
end

mutual
theorem RTree.keys_clearStubs {κ : ℕ} : ∀ t : RTree, κ ∈ t.clearStubs.keys → κ ∈ t.keys
  | .equality cs, h => RForest.keys_clearStubs cs h
  | .crossing key p inv c, h => by
    simp only [RTree.clearStubs] at h
    split at h
    · simp [RTree.keys, RForest.keys] at h
    · simp only [RTree.keys, List.mem_cons] at h ⊢
      exact h.imp id (RTree.keys_clearStubs c)
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.keys_clearStubs {κ : ℕ} : ∀ cs : RForest, κ ∈ cs.clearStubs.keys → κ ∈ cs.keys
  | .nil, h => h
  | .cons t rest, h => by
    simp only [RForest.clearStubs, RForest.keys, List.mem_append] at h ⊢
    exact h.imp (RTree.keys_clearStubs t) (RForest.keys_clearStubs rest)
end

/-! ## Moving trees to a later program and naming -/

theorem NormOK.toCTree {s s' : (WordProgram × ℕ)} {steps : List NormStep} (h : NormOK s s' steps) (hB : Backward s.1)
    {t : RTree} (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2) (nm : Naming) :
    t.toCTree s'.1 (normNaming steps nm) = t.toCTree s.1 nm := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  exact RTree.toCTree_append _ _ hB nm _ t hb fun κ hκ _ _ => by rw [h.naming nm κ (Or.inl (hk κ hκ))]

theorem NormOK.toCForest {s s' : (WordProgram × ℕ)} {steps : List NormStep} (h : NormOK s s' steps) (hB : Backward s.1)
    {cs : RForest} (hb : cs.NodesBelow s.1.length) (hk : ∀ κ ∈ cs.keys, κ < s.2) (nm : Naming) :
    cs.toCForest s'.1 (normNaming steps nm) = cs.toCForest s.1 nm := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  exact RForest.toCForest_append _ _ hB nm _ cs hb fun κ hκ _ _ => by rw [h.naming nm κ (Or.inl (hk κ hκ))]

theorem NormOK.fit {s s' : (WordProgram × ℕ)} {steps : List NormStep} (h : NormOK s s' steps) (hB : Backward s.1)
    {t : RTree} (hb : t.NodesBelow s.1.length) (hf : t.ReadoutsFit s.1) : t.ReadoutsFit s'.1 := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  exact RTree.readoutsFit_of_append _ _ hB t hb hf

theorem NormOK.fitF {s s' : (WordProgram × ℕ)} {steps : List NormStep} (h : NormOK s s' steps) (hB : Backward s.1)
    {cs : RForest} (hb : cs.NodesBelow s.1.length) (hf : RTree.ReadoutsFit s.1 (.equality cs)) :
    RTree.ReadoutsFit s'.1 (.equality cs) := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  exact RForest.readoutsFit_of_append _ _ hB cs hb hf

theorem NormOK.length_le {s s' : (WordProgram × ℕ)} {steps : List NormStep} (h : NormOK s s' steps) :
    s.1.length ≤ s'.1.length := by
  obtain ⟨more, e⟩ := h.grow
  rw [e]
  simp

theorem crossWord_append' {ws more : WordProgram} {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    crossWord (ws ++ more) p inv = crossWord ws p inv := by
  simp [crossWord, WordProgram.word_append ws more hp]

theorem agrees_crossing {Kt : OpenKit} {sd : Bool} {ws ws' : WordProgram} {nm nm' : Naming} {key p : ℕ} {inv : Bool}
    {c c' : RTree} (hw : crossWord ws' p inv = crossWord ws p inv) (hn : ∀ s i, nm' key s i = nm key s i)
    (h : CTree.Agrees Kt sd (c'.toCTree ws' nm') (c.toCTree ws nm)) :
    CTree.Agrees Kt sd ((RTree.crossing key p inv c').toCTree ws' nm') ((RTree.crossing key p inv c).toCTree ws nm) := by
  simp only [RTree.toCTree, hw, names_congr nm nm' key nearSide 0 _ (hn _), names_congr nm nm' key farSide 0 _ (hn _)]
  exact h.under_strip _ _ _

/-! ## A crossing over a tree in normal form -/

/-- **Two merged crossings**: the merged crossing is the strip through the concatenated string. -/
theorem toCTree_merge (ws : WordProgram) (hB : Backward ws) (nm : Naming) (b key k₂ p p₂ : ℕ) (inv inv₂ : Bool)
    (c₂ : RTree) (hp : p < ws.length) (hp₂ : p₂ < ws.length) (hc : c₂.NodesBelow ws.length) (hbk : b ∉ c₂.keys) :
    (RTree.crossing b (mergeNodes ws p inv p₂ inv₂).1 (mergeNodes ws p inv p₂ inv₂).2.1 c₂).toCTree
        (mergeNodes ws p inv p₂ inv₂).2.2
        (mergeNaming nm b key k₂ (crossWord ws p inv).length (crossWord ws p₂ inv₂).length) =
      .strip (crossWord ws p₂ inv₂ ++ crossWord ws p inv)
        (names nm key nearSide 0 (crossWord ws p inv).length ++ names nm k₂ nearSide 0 (crossWord ws p₂ inv₂).length)
        (names nm k₂ farSide 0 (crossWord ws p₂ inv₂).length ++ names nm key farSide 0 (crossWord ws p inv).length)
        (c₂.toCTree ws nm) := by
  obtain ⟨⟨more, e⟩, _, _, hcw, _⟩ := mergeNodes_spec hB inv inv₂ hp hp₂
  have hc' : c₂.toCTree (mergeNodes ws p inv p₂ inv₂).2.2
      (mergeNaming nm b key k₂ (crossWord ws p inv).length (crossWord ws p₂ inv₂).length) = c₂.toCTree ws nm := by
    rw [e]
    exact RTree.toCTree_append ws _ hB nm _ c₂ hc fun κ hκ s i => by
      have : κ ≠ b := fun h => hbk (h ▸ hκ)
      simp [mergeNaming, this]
  simp only [RTree.toCTree, hcw, hc']
  have ea : names (mergeNaming nm b key k₂ (crossWord ws p inv).length (crossWord ws p₂ inv₂).length) b nearSide 0
      (crossWord ws p₂ inv₂ ++ crossWord ws p inv).length =
      names nm key nearSide 0 (crossWord ws p inv).length ++ names nm k₂ nearSide 0 (crossWord ws p₂ inv₂).length := by
    rw [List.length_append, Nat.add_comm]
    exact names_split _ _ _ _ _ _ _ _ fun i => by simp [mergeNaming]
  have eb : names (mergeNaming nm b key k₂ (crossWord ws p inv).length (crossWord ws p₂ inv₂).length) b farSide 0
      (crossWord ws p₂ inv₂ ++ crossWord ws p inv).length =
      names nm k₂ farSide 0 (crossWord ws p₂ inv₂).length ++ names nm key farSide 0 (crossWord ws p inv).length := by
    rw [List.length_append]
    exact names_split _ _ _ _ _ _ _ _ fun i => by simp [mergeNaming, farSide, nearSide]
  rw [ea, eb]

theorem RTree.crossOn_spec (Kt : OpenKit) (sd : Bool) (key p : ℕ) (inv : Bool) (c' : RTree) (s : (WordProgram × ℕ))
    (hB : Backward s.1) (hp : p < s.1.length) (hkey : key < s.2) (hb : c'.NodesBelow s.1.length)
    (hk : ∀ κ ∈ c'.keys, κ < s.2) (hf : c'.ReadoutsFit s.1) :
    ∀ r, RTree.crossOn key p inv c' s = r →
      NormOK s r.2.1 r.2.2 ∧ r.1.NodesBelow r.2.1.1.length ∧ (∀ κ ∈ r.1.keys, κ < r.2.1.2) ∧
        r.1.ReadoutsFit r.2.1.1 ∧
        (c' ≠ .equality .nil → ∀ nm, CTree.Agrees Kt sd (r.1.toCTree r.2.1.1 (normNaming r.2.2 nm))
          ((RTree.crossing key p inv c').toCTree s.1 nm)) ∧
        (c' = .equality .nil → r.1 = .equality .nil) := by
  intro r hr
  subst hr
  have keep : ∀ c'' : RTree, c''.NodesBelow s.1.length → (∀ κ ∈ c''.keys, κ < s.2) → c''.ReadoutsFit s.1 →
      NormOK s s [] ∧ (RTree.crossing key p inv c'').NodesBelow s.1.length ∧
        (∀ κ ∈ (RTree.crossing key p inv c'').keys, κ < s.2) ∧ (RTree.crossing key p inv c'').ReadoutsFit s.1 ∧
        ∀ nm, CTree.Agrees Kt sd ((RTree.crossing key p inv c'').toCTree s.1 (normNaming [] nm))
          ((RTree.crossing key p inv c'').toCTree s.1 nm) := by
    intro c'' h₁ h₂ h₃
    refine ⟨NormOK.refl hB, ⟨hp, h₁⟩, fun κ h => ?_, h₃, fun nm => CTree.Agrees.refl Kt sd _⟩
    simp only [RTree.keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact hkey
    · exact h₂ κ h
  cases c' with
  | equality cs =>
    cases cs with
    | nil =>
      simp only [RTree.crossOn]
      refine ⟨⟨⟨[], by simp⟩, hB, le_refl _, fun _ _ _ => rfl⟩, trivial, fun κ h => by
        simp [RTree.keys, RForest.keys] at h, trivial, fun h => by simp at h, fun _ => trivial⟩
    | cons t rest =>
      simp only [RTree.crossOn]
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := keep _ hb hk hf
      exact ⟨a₁, a₂, a₃, a₄, fun _ => a₅, fun h => by cases h⟩
  | corner c =>
    simp only [RTree.crossOn]
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := keep _ hb hk hf
    exact ⟨a₁, a₂, a₃, a₄, fun _ => a₅, fun h => by cases h⟩
  | crossing k₂ p₂ inv₂ c₂ =>
    simp only [RTree.crossOn]
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨⟨more, e⟩, hB', hP, _, hlen⟩ := mergeNodes_spec hB inv inv₂ hp hb.1
    refine ⟨⟨⟨more, e⟩, hB', by simp, fun nm κ hκ => ?_⟩, ⟨hP, RTree.nodesBelow_le (by rw [e]; simp) c₂ hb.2⟩,
      fun κ h => ?_, ?_, fun _ nm => ?_, fun h => by cases h⟩
    · simp only [normNaming_single, NormStep.naming]
      exact mergeNaming_ne nm _ _ _ _ (by simp at hκ ⊢; omega)
    · simp only [RTree.keys, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := hk.2 κ h; simp; omega
    · rw [e]; exact RTree.readoutsFit_of_append _ _ hB c₂ hb.2 hf
    · simp only [normNaming_single, NormStep.naming]
      rw [toCTree_merge s.1 hB nm s.2 key k₂ p p₂ inv inv₂ c₂ hp hb.1 hb.2 fun h => by
        have := hk.2 _ h; omega]
      refine (agrees_two_strips Kt sd _ _ _ _ _ _ _ (length_names _ _ _ _ _) (length_names _ _ _ _ _)).flip.trans ?_
      exact CTree.Agrees.refl Kt sd _
  | readout kr k z d =>
    simp only [RTree.crossOn]
    simp only [RTree.NodesBelow, RTree.keys, List.mem_singleton, forall_eq, RTree.ReadoutsFit] at hb hk hf
    refine ⟨⟨⟨_, rfl⟩, hB.absorbNodes' hp hb inv, by simp, fun nm κ hκ => ?_⟩, ?_, fun κ h => ?_, ?_,
      fun _ nm => ?_, fun h => by cases h⟩
    · simp only [normNaming_single, NormStep.naming]
      exact absorbNaming_ne nm _ _ _ _ (by simp at hκ ⊢; omega)
    · show s.1.length + 2 < (s.1 ++ absorbNodes s.1 p z inv).length
      cases inv <;> simp [absorbNodes]
    · simp only [RTree.keys, List.mem_singleton] at h
      subst h; simp
    · show Fits (peel (s.1 ++ absorbNodes s.1 p z inv) (s.1.length + 2) (d + 1)).1
        ((s.1 ++ absorbNodes s.1 p z inv).word (s.1.length + 2)).length
      rw [peel_absorbNodes s.1 hB p z d inv hp hb, word_absorbNodes s.1 p z inv hp hb]
      refine ⟨by simp [WordNode.dualWord]; omega, ?_⟩
      have : (WordNode.dualWord (crossWord s.1 p inv) ++ s.1.word z ++ crossWord s.1 p inv).length -
          2 * (crossWord s.1 p inv).length = (s.1.word z).length := by
        simp [WordNode.dualWord]; omega
      rw [this]
      exact hf
    · simp only [normNaming_single, NormStep.naming]
      rw [absorb_toCTree s.1 hB nm s.2 key kr k p z d inv hp hb hf]
      exact CTree.Agrees.refl Kt sd _

/-! ## Leaves -/

theorem RTree.crossOn_leaves (key p : ℕ) (inv : Bool) (c' : RTree) (s : (WordProgram × ℕ)) :
    (RTree.crossOn key p inv c' s).1.leaves = c'.leaves := by
  cases c' with
  | equality cs => cases cs <;> simp [RTree.crossOn, RTree.leaves]
  | _ => simp [RTree.crossOn, RTree.leaves]

mutual
theorem RTree.norm_leaves : ∀ (t : RTree) (s : (WordProgram × ℕ)), (t.norm s).1.leaves = t.leaves
  | .equality cs, s => by
    simp only [RTree.norm, RTree.leaves]
    rw [RTree.collapse_sum_eq RTree.leaves _ fun ts => by simp [RTree.leaves, RForest.leaves_ofTrees]]
    exact RForest.norm_leaves cs s
  | .crossing key p inv c, s => by
    simp only [RTree.norm, RTree.leaves, RTree.crossOn_leaves]
    exact RTree.norm_leaves c s
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.norm_leaves : ∀ (cs : RForest) (s : (WordProgram × ℕ)), ((cs.norm s).1.map RTree.leaves).sum = cs.leaves
  | .nil, _ => rfl
  | .cons t rest, s => by
    simp only [RForest.norm, List.map_append, List.sum_append, RForest.leaves]
    rw [RTree.spliceOne_sum_eq RTree.leaves (fun cs => by simp [RTree.leaves, RForest.sum_trees_leaves]),
      RTree.norm_leaves t s, RForest.norm_leaves rest]
end

mutual
/-- **A tree without leaves is a leg that ends nowhere**, and its normal form writes nothing. -/
theorem RTree.norm_leafless : ∀ (t : RTree) (s : (WordProgram × ℕ)), t.leaves = 0 →
    (t.norm s).1 = .equality .nil ∧ (t.norm s).2.1 = s
  | .equality cs, s, h => by
    simp only [RTree.leaves] at h
    obtain ⟨h₁, h₂⟩ := RForest.norm_leafless cs s h
    simp only [RTree.norm, h₁, h₂, RTree.collapse, and_self]
  | .crossing key p inv c, s, h => by
    simp only [RTree.leaves] at h
    obtain ⟨h₁, h₂⟩ := RTree.norm_leafless c s h
    simp only [RTree.norm, h₁, h₂, RTree.crossOn, and_self]
  | .readout _ _ _ _, _, h => by simp [RTree.leaves] at h
  | .corner _, _, h => by simp [RTree.leaves] at h

theorem RForest.norm_leafless : ∀ (cs : RForest) (s : (WordProgram × ℕ)), cs.leaves = 0 →
    (cs.norm s).1 = [] ∧ (cs.norm s).2.1 = s
  | .nil, _, _ => ⟨rfl, rfl⟩
  | .cons t rest, s, h => by
    simp only [RForest.leaves] at h
    obtain ⟨h₁, h₂⟩ := RTree.norm_leafless t s (by omega)
    obtain ⟨h₃, h₄⟩ := RForest.norm_leafless rest s (by omega)
    simp only [RForest.norm, h₁, h₂, h₃, h₄, RTree.spliceOne, RForest.trees, List.append_nil, and_self]
end

/-! ## The diagram is kept -/

mutual
/-- **The normal form keeps the diagram** (proof of Lemma 14.23, `Trees`): from a program that refers backwards, a
tree on it whose keys lie below the next fresh key and whose readout leaves fit, the normal form appends nodes that
refer backwards, takes fresh keys, changes the naming only at them, refers to the program, keeps the keys below the
next fresh key and the readout leaves fitting, and its tree of the diagram, under the naming of its steps, agrees with
the tree of the diagram of the tree with its crossings on legs that end nowhere removed. -/
theorem RTree.norm_spec (Kt : OpenKit) (sd : Bool) : ∀ (t : RTree) (s : (WordProgram × ℕ)), Backward s.1 → t.NodesBelow s.1.length →
    (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 →
    NormOK s (t.norm s).2.1 (t.norm s).2.2 ∧ (t.norm s).1.NodesBelow (t.norm s).2.1.1.length ∧
      (∀ κ ∈ (t.norm s).1.keys, κ < (t.norm s).2.1.2) ∧ (t.norm s).1.ReadoutsFit (t.norm s).2.1.1 ∧
      ∀ nm, CTree.Agrees Kt sd ((t.norm s).1.toCTree (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm))
        (t.clearStubs.toCTree s.1 nm)
  | .equality cs, s, hB, hb, hk, hf => by
    obtain ⟨hok, hb', hk', hf', hag⟩ := RForest.norm_spec Kt sd cs s hB hb hk hf
    obtain ⟨c₁, c₂, c₃⟩ := RTree.collapse_facts hb' hk' hf'
    simp only [RTree.norm]
    exact ⟨hok, c₁, c₂, c₃, fun nm => (agrees_collapse Kt sd _ _ _).trans (hag nm)⟩
  | .crossing key p inv c, s, hB, hb, hk, hf => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', hf', hag⟩ := RTree.norm_spec Kt sd c s hB hb.2 hk.2 hf
    obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆⟩ := RTree.crossOn_spec Kt sd key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      (lt_of_lt_of_le hb.1 hok.length_le) (lt_of_lt_of_le hk.1 hok.keys) hb' hk' hf' _ rfl
    simp only [RTree.norm]
    refine ⟨hok.trans o₁, o₂, o₃, o₄, fun nm => ?_⟩
    rw [normNaming_append]
    by_cases hl : c.leaves = 0
    · have hn := (RTree.norm_leafless c s hl).1
      simp only [RTree.clearStubs, hl, if_true]
      rw [o₆ hn]
      exact CTree.Agrees.refl Kt sd _
    · have hn : (c.norm s).1 ≠ .equality .nil := fun h => hl (by
        rw [← RTree.norm_leaves c s, h]; rfl)
      simp only [RTree.clearStubs, hl, if_false]
      refine (o₅ hn _).trans (agrees_crossing ?_ ?_ (hag nm))
      · obtain ⟨more, e⟩ := hok.grow
        rw [e]; exact crossWord_append' hb.1 inv
      · intro _ _; rw [hok.naming nm key (Or.inl hk.1)]
  | .readout key k p d, s, hB, hb, hk, hf => by
    simp only [RTree.norm, RTree.clearStubs]
    exact ⟨NormOK.refl hB, hb, hk, hf, fun nm => CTree.Agrees.refl Kt sd _⟩
  | .corner c, s, hB, hb, hk, hf => by
    simp only [RTree.norm, RTree.clearStubs]
    exact ⟨NormOK.refl hB, hb, hk, hf, fun nm => CTree.Agrees.refl Kt sd _⟩

/-- **The normal form of the further legs of an equality tensor keeps the diagram.** -/
theorem RForest.norm_spec (Kt : OpenKit) (sd : Bool) : ∀ (cs : RForest) (s : (WordProgram × ℕ)), Backward s.1 → cs.NodesBelow s.1.length →
    (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    NormOK s (cs.norm s).2.1 (cs.norm s).2.2 ∧ (∀ u ∈ (cs.norm s).1, u.NodesBelow (cs.norm s).2.1.1.length) ∧
      (∀ u ∈ (cs.norm s).1, ∀ κ ∈ u.keys, κ < (cs.norm s).2.1.2) ∧
      (∀ u ∈ (cs.norm s).1, u.ReadoutsFit (cs.norm s).2.1.1) ∧
      ∀ nm, CTree.Agrees Kt sd
        (.copy (CForest.ofList ((cs.norm s).1.map fun u => u.toCTree (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm))))
        (.copy (cs.clearStubs.toCForest s.1 nm))
  | .nil, s, hB, _, _, _ => by
    simp only [RForest.norm, RForest.clearStubs, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and]
    exact ⟨NormOK.refl hB, fun nm => CTree.Agrees.refl Kt sd _⟩
  | .cons t rest, s, hB, hb, hk, hf => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    obtain ⟨hok, hb', hk', hf', hag⟩ := RTree.norm_spec Kt sd t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁
    have hB₁ := hok.backward
    obtain ⟨hok₂, hb₂, hk₂, hf₂', hag₂⟩ := RForest.norm_spec Kt sd rest (t.norm s).2.1 hB₁
      (RForest.nodesBelow_le hok.length_le rest hb.2)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hB hb.2 hf₂)
    simp only [RForest.norm]
    refine ⟨hok.trans hok₂, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun nm => ?_⟩
    · rcases List.mem_append.mp hu with hu | hu
      · exact (RTree.spliceOne_facts hu).1 _ (RTree.nodesBelow_le hok₂.length_le _ hb')
      · exact hb₂ u hu
    · rcases List.mem_append.mp hu with hu | hu
      · intro κ hκ
        exact lt_of_lt_of_le (hk' κ ((RTree.spliceOne_facts hu).2.1 κ hκ)) hok₂.keys
      · exact hk₂ u hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact (RTree.spliceOne_facts hu).2.2.1 _ (hok₂.fit hB₁ hb' hf')
      · exact hf₂' u hu
    · rw [List.map_append, normNaming_append]
      simp only [RForest.clearStubs, RForest.toCForest]
      refine agrees_copy_append ?_ ?_
      · refine (agrees_spliceOne Kt sd _ _ _).trans ?_
        rw [hok₂.toCTree hB₁ hb' hk']
        exact hag nm
      · have e := hok.toCForest hB (RForest.nodesBelow_clearStubs rest hb.2)
          (fun κ h => hk κ (.inr (RForest.keys_clearStubs rest h))) nm
        rw [← e]
        exact hag₂ _
end

/-! ## The normal form -/

theorem RTree.crossOn_normal (key p : ℕ) (inv : Bool) (c' : RTree) (s : (WordProgram × ℕ))
    (h : c' = .equality .nil ∨ c'.Normal) :
    (RTree.crossOn key p inv c' s).1 = .equality .nil ∨ (RTree.crossOn key p inv c' s).1.Normal := by
  cases c' with
  | equality cs =>
    cases cs with
    | nil => exact .inl rfl
    | cons t rest =>
      have hn : (RTree.equality (.cons t rest)).Normal := h.resolve_left (by simp)
      exact .inr ⟨trivial, hn⟩
  | crossing k₂ p₂ inv₂ c₂ => exact .inr (h.resolve_left (by simp))
  | readout kr k z d => exact .inr trivial
  | corner c => exact .inr ⟨trivial, trivial⟩

mutual
theorem RTree.norm_normal' : ∀ (t : RTree) (s : (WordProgram × ℕ)), (t.norm s).1 = .equality .nil ∨ (t.norm s).1.Normal
  | .equality cs, s => by
    simp only [RTree.norm]
    exact RTree.collapse_normal (RForest.norm_normal' cs s)
  | .crossing key p inv c, s => by
    simp only [RTree.norm]
    exact RTree.crossOn_normal _ _ _ _ _ (RTree.norm_normal' c s)
  | .readout _ _ _ _, _ => .inr trivial
  | .corner _, _ => .inr trivial

theorem RForest.norm_normal' : ∀ (cs : RForest) (s : (WordProgram × ℕ)), ∀ u ∈ (cs.norm s).1, u.NotEquality ∧ u.Normal
  | .nil, _ => fun u hu => by simp [RForest.norm] at hu
  | .cons t rest, s => fun u hu => by
    simp only [RForest.norm, List.mem_append] at hu
    rcases hu with hu | hu
    · exact (RTree.spliceOne_facts hu).2.2.2 (RTree.norm_normal' t s)
    · exact RForest.norm_normal' rest _ u hu
end

/-- **The normal form of a tree with a leaf is in normal form** (proof of Lemma 14.23, `Trees`). -/
theorem RTree.norm_normal (t : RTree) (s : (WordProgram × ℕ)) (h : 0 < t.leaves) : (t.norm s).1.Normal := by
  rcases RTree.norm_normal' t s with e | e
  · have := RTree.norm_leaves t s
    rw [e] at this
    simp [RTree.leaves, RForest.leaves] at this
    omega
  · exact e

/-- The normal form of a tree without leaves is a leg that ends nowhere. -/
theorem RTree.norm_eq_nil_iff (t : RTree) (s : (WordProgram × ℕ)) : (t.norm s).1 = .equality .nil ↔ t.leaves = 0 := by
  constructor
  · intro h
    rw [← RTree.norm_leaves t s, h]
    rfl
  · exact fun h => (RTree.norm_leafless t s h).1

/-! ## Counts -/

/-- The counts of a crossing over a tree. -/
theorem RTree.crossOn_counts (key p : ℕ) (inv : Bool) (c' : RTree) (s : (WordProgram × ℕ)) :
    (RTree.crossOn key p inv c' s).2.1.1.length + 3 * (RTree.crossOn key p inv c' s).1.crossingKeys.length ≤
        s.1.length + 3 * (1 + c'.crossingKeys.length) ∧
      (RTree.crossOn key p inv c' s).2.1.2 + (RTree.crossOn key p inv c' s).1.crossingKeys.length ≤
        s.2 + 1 + c'.crossingKeys.length ∧
      s.2 ≤ (RTree.crossOn key p inv c' s).2.1.2 ∧
      (RTree.crossOn key p inv c' s).2.2.length + (RTree.crossOn key p inv c' s).1.crossingKeys.length ≤
        1 + c'.crossingKeys.length ∧
      (RTree.crossOn key p inv c' s).1.nodes ≤ 1 + c'.nodes ∧
      (RTree.crossOn key p inv c' s).1.corners = c'.corners ∧
      (RTree.crossOn key p inv c' s).1.readoutKeys.length = c'.readoutKeys.length := by
  cases c' with
  | equality cs =>
    cases cs with
    | nil => simp [RTree.crossOn, RTree.crossingKeys, RForest.crossingKeys, RTree.nodes, RForest.nodes]
    | cons t rest => simp [RTree.crossOn, RTree.crossingKeys, RTree.nodes, RTree.corners, RTree.readoutKeys]; omega
  | crossing k₂ p₂ inv₂ c₂ =>
    have := mergeNodes_length s.1 p inv p₂ inv₂
    simp [RTree.crossOn, RTree.crossingKeys, RTree.nodes, RTree.corners, RTree.readoutKeys]
    omega
  | readout kr k z d =>
    cases inv <;> simp [RTree.crossOn, absorbNodes, RTree.crossingKeys, RTree.nodes, RTree.corners, RTree.readoutKeys]
  | corner c => simp [RTree.crossOn, RTree.crossingKeys, RTree.nodes, RTree.corners, RTree.readoutKeys]

mutual
/-- **The counts of the normal form** (proof of Lemma 14.23): at most three program nodes and at most one key for
each crossing removed, one step for each crossing removed, no more tree nodes, the same corner and readout leaves. -/
theorem RTree.norm_counts : ∀ (t : RTree) (s : (WordProgram × ℕ)),
    (t.norm s).2.1.1.length + 3 * (t.norm s).1.crossingKeys.length ≤ s.1.length + 3 * t.crossingKeys.length ∧
      (t.norm s).2.1.2 + (t.norm s).1.crossingKeys.length ≤ s.2 + t.crossingKeys.length ∧
      s.2 ≤ (t.norm s).2.1.2 ∧
      (t.norm s).2.2.length + (t.norm s).1.crossingKeys.length ≤ t.crossingKeys.length ∧
      (t.norm s).1.nodes ≤ t.nodes ∧ (t.norm s).1.corners = t.corners ∧
      (t.norm s).1.readoutKeys.length = t.readoutKeys.length
  | .equality cs, s => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := RForest.norm_counts cs s
    have e₁ := RTree.collapse_sum_eq (fun t => t.crossingKeys.length) (cs.norm s).1
      fun ts => by simp [RTree.crossingKeys, RForest.crossingKeys_ofTrees]
    have e₂ := RTree.collapse_sum RTree.nodes (cs.norm s).1
      (fun ts _ => by simp [RTree.nodes, RForest.nodes_ofTrees]) (by simp [RTree.nodes, RForest.nodes])
    have e₃ := RTree.collapse_sum_eq RTree.corners (cs.norm s).1
      fun ts => by simp [RTree.corners, RForest.corners_ofTrees]
    have e₄ := RTree.collapse_sum_eq (fun t => t.readoutKeys.length) (cs.norm s).1
      fun ts => by simp [RTree.readoutKeys, RForest.readoutKeys_ofTrees]
    simp only [RTree.norm, RTree.crossingKeys, RTree.nodes, RTree.corners, RTree.readoutKeys]
    rw [e₁, e₃, e₄]
    exact ⟨h₁, h₂, h₃, h₄, by omega, h₆, h₇⟩
  | .crossing key p inv c, s => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := RTree.norm_counts c s
    obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆, o₇⟩ := RTree.crossOn_counts key p inv (c.norm s).1 (c.norm s).2.1
    simp only [RTree.norm, RTree.crossingKeys, RTree.nodes, RTree.corners, RTree.readoutKeys, List.length_cons,
      List.length_append]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by rw [o₆, h₆], by rw [o₇, h₇]⟩
  | .readout _ _ _ _, s => by simp [RTree.norm]
  | .corner _, s => by simp [RTree.norm]

/-- The counts of the normal form of a forest. -/
theorem RForest.norm_counts : ∀ (cs : RForest) (s : (WordProgram × ℕ)),
    (cs.norm s).2.1.1.length + 3 * ((cs.norm s).1.map fun t => t.crossingKeys.length).sum ≤
        s.1.length + 3 * cs.crossingKeys.length ∧
      (cs.norm s).2.1.2 + ((cs.norm s).1.map fun t => t.crossingKeys.length).sum ≤ s.2 + cs.crossingKeys.length ∧
      s.2 ≤ (cs.norm s).2.1.2 ∧
      (cs.norm s).2.2.length + ((cs.norm s).1.map fun t => t.crossingKeys.length).sum ≤ cs.crossingKeys.length ∧
      ((cs.norm s).1.map RTree.nodes).sum ≤ cs.nodes ∧ ((cs.norm s).1.map RTree.corners).sum = cs.corners ∧
      ((cs.norm s).1.map fun t => t.readoutKeys.length).sum = cs.readoutKeys.length
  | .nil, s => by simp [RForest.norm, RForest.crossingKeys, RForest.nodes, RForest.corners, RForest.readoutKeys]
  | .cons t rest, s => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := RTree.norm_counts t s
    obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := RForest.norm_counts rest (t.norm s).2.1
    have e₁ := RTree.spliceOne_sum_eq (fun t => t.crossingKeys.length)
      (fun cs => by simp [RTree.crossingKeys, RForest.sum_trees_crossingKeys]) (t.norm s).1
    have e₂ := RTree.spliceOne_sum RTree.nodes
      (fun cs => by simp [RTree.nodes, RForest.sum_trees_nodes]; try omega) (t.norm s).1
    have e₃ := RTree.spliceOne_sum_eq RTree.corners
      (fun cs => by simp [RTree.corners, RForest.sum_trees_corners]) (t.norm s).1
    have e₄ := RTree.spliceOne_sum_eq (fun t => t.readoutKeys.length)
      (fun cs => by simp [RTree.readoutKeys, RForest.sum_trees_readoutKeys]) (t.norm s).1
    simp only [RForest.norm, List.map_append, List.sum_append, RForest.crossingKeys, RForest.nodes,
      RForest.corners, RForest.readoutKeys, List.length_append]
    rw [e₁, e₃, e₄]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by rw [h₆, g₆], by rw [h₇, g₇]⟩
end

/-! ## What the steps leave -/

theorem NormStep.Legs.mono {x : NormStep} {ws : WordProgram} {nm : Naming} {b : ℕ} {s s' : (WordProgram × ℕ)}
    {l : List NormStep} (hx : x.Legs ws nm b) (h : NormOK s s' l) (hws : ws = s.1) (hb : b ≤ s.2) :
    x.Legs s'.1 (normNaming l nm) s'.2 := by
  subst hws
  obtain ⟨more, e⟩ := h.grow
  have hn : ∀ κ, κ < b → ∀ side n, names (normNaming l nm) κ side 0 n = names nm κ side 0 n := fun κ hκ side n =>
    names_congr _ _ _ _ _ _ fun i => by rw [h.naming nm κ (.inl (by omega))]
  have hk := h.keys
  cases x with
  | stub key p inv => exact ⟨by have := hx.1; omega, by rw [e]; simp; have := hx.2; omega⟩
  | merge key k₁ k₂ n₁ n₂ P =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hx
    refine ⟨by omega, by omega, by omega, by rw [e]; simp; omega, by rw [e, WordProgram.word_append _ _ h₄, h₅], ?_, ?_⟩
    · simp only [hn key h₁, hn k₁ h₂, hn k₂ h₃]; exact h₆
    · simp only [hn key h₁, hn k₁ h₂, hn k₂ h₃]; exact h₇
  | absorb key kc kr n m P =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hx
    refine ⟨by omega, by omega, by omega, by rw [e]; simp; omega, by rw [e, WordProgram.word_append _ _ h₄, h₅], ?_⟩
    simp only [hn key h₁, hn kc h₂, hn kr h₃]; exact h₆

theorem names_mergeNaming_ne (nm : Naming) {κ key : ℕ} (h : κ ≠ key) (k₁ k₂ n₁ n₂ side start len : ℕ) :
    names (mergeNaming nm key k₁ k₂ n₁ n₂) κ side start len = names nm κ side start len :=
  names_congr _ _ _ _ _ _ fun i => by simp [mergeNaming, h]

theorem names_absorbNaming_ne (nm : Naming) {κ key : ℕ} (h : κ ≠ key) (kc kr n m side start len : ℕ) :
    names (absorbNaming nm key kc kr n m) κ side start len = names nm κ side start len :=
  names_congr _ _ _ _ _ _ fun i => by simp [absorbNaming, h]

theorem names_absorbNaming (nm : Naming) (key kc kr n m : ℕ) :
    names (absorbNaming nm key kc kr n m) key readSide 0 (n + m + n) =
      names nm kc nearSide 0 n ++ names nm kr readSide 0 m ++ names nm kc farSide 0 n := by
  apply List.ext_getElem
  · simp [length_names]; omega
  · intro i h₁ _
    simp only [length_names] at h₁
    simp only [names, List.getElem_map, List.getElem_range, Nat.zero_add]
    rw [List.getElem_append]
    split
    · next h =>
      rw [List.getElem_append]
      split
      · next h' => simp at h'; simp [absorbNaming, h']
      · next h' =>
        simp at h h'
        simp [absorbNaming, show ¬ i < n by omega, show i < n + m by omega]
    · next h =>
      simp at h
      simp [absorbNaming, show ¬ i < n by omega, show ¬ i < n + m by omega]
      congr 1; omega

theorem RTree.crossOn_legs (key p : ℕ) (inv : Bool) (c' : RTree) (s : (WordProgram × ℕ))
    (hB : Backward s.1) (hp : p < s.1.length) (hkey : key < s.2) (hb : c'.NodesBelow s.1.length)
    (hk : ∀ κ ∈ c'.keys, κ < s.2) (nm : Naming) :
    ∀ x ∈ (RTree.crossOn key p inv c' s).2.2,
      x.Legs (RTree.crossOn key p inv c' s).2.1.1 (normNaming (RTree.crossOn key p inv c' s).2.2 nm)
        (RTree.crossOn key p inv c' s).2.1.2 := by
  cases c' with
  | equality cs =>
    cases cs with
    | nil =>
      simp only [RTree.crossOn, List.mem_singleton]
      rintro x rfl
      exact ⟨hkey, hp⟩
    | cons t rest => simp [RTree.crossOn]
  | corner c => simp [RTree.crossOn]
  | crossing k₂ p₂ inv₂ c₂ =>
    simp only [RTree.crossOn, List.mem_singleton]
    rintro x rfl
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp] at hb hk
    obtain ⟨_, _, hP, hcw, _⟩ := mergeNodes_spec hB inv inv₂ hp hb.1
    have hl := congrArg List.length hcw
    rw [length_crossWord, List.length_append] at hl
    refine ⟨by omega, by omega, by omega, hP, hl, ?_, ?_⟩
    · simp only [normNaming_single, NormStep.naming, names_mergeNaming_ne nm (Nat.ne_of_lt hkey),
        names_mergeNaming_ne nm (Nat.ne_of_lt (hk.1))]
      exact names_split _ _ _ _ _ _ _ _ fun i => by simp [mergeNaming]
    · simp only [normNaming_single, NormStep.naming, names_mergeNaming_ne nm (Nat.ne_of_lt hkey),
        names_mergeNaming_ne nm (Nat.ne_of_lt (hk.1))]
      exact names_split _ _ _ _ _ _ _ _ fun i => by simp [mergeNaming, farSide, nearSide]
  | readout kr k z d =>
    simp only [RTree.crossOn, List.mem_singleton]
    rintro x rfl
    simp only [RTree.NodesBelow, RTree.keys, List.mem_singleton, forall_eq] at hb hk
    refine ⟨by omega, by omega, by omega, by cases inv <;> simp [absorbNodes], ?_, ?_⟩
    · rw [word_absorbNodes s.1 p z inv hp hb]
      simp [WordNode.dualWord, length_crossWord]
      omega
    · simp only [normNaming_single, NormStep.naming, names_absorbNaming_ne nm (Nat.ne_of_lt hkey),
        names_absorbNaming_ne nm (Nat.ne_of_lt hk)]
      exact names_absorbNaming _ _ _ _ _ _

mutual
/-- **The steps of the normal form, read on its program and naming**: each merged crossing and each new readout leaf
has the legs of the items it replaces, and the stubs' strings lie on the program. -/
theorem RTree.norm_legs (Kt : OpenKit) : ∀ (t : RTree) (s : (WordProgram × ℕ)), Backward s.1 → t.NodesBelow s.1.length →
    (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → ∀ nm, ∀ x ∈ (t.norm s).2.2,
      x.Legs (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm) (t.norm s).2.1.2
  | .equality cs, s, hB, hb, hk, hf => by
    simp only [RTree.norm]
    exact RForest.norm_legs Kt cs s hB hb hk hf
  | .crossing key p inv c, s, hB, hb, hk, hf => by
    have hb₀ := hb; have hk₀ := hk
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', hf', _⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
    have hp₁ := lt_of_lt_of_le hb.1 hok.length_le
    have hkey₁ := lt_of_lt_of_le hk.1 hok.keys
    obtain ⟨o₁, -⟩ := RTree.crossOn_spec Kt false key p inv (c.norm s).1 (c.norm s).2.1 hok.backward hp₁ hkey₁
      hb' hk' hf' _ rfl
    intro nm x hx
    simp only [RTree.norm] at hx ⊢
    rw [normNaming_append]
    rcases List.mem_append.mp hx with hx | hx
    · exact (RTree.norm_legs Kt c s hB hb.2 hk.2 hf nm x hx).mono o₁ rfl (le_refl _)
    · exact RTree.crossOn_legs key p inv _ _ hok.backward hp₁ hkey₁ hb' hk' _ x hx
  | .readout _ _ _ _, s, _, _, _, _ => by simp [RTree.norm]
  | .corner _, s, _, _, _, _ => by simp [RTree.norm]

/-- The steps of the normal form of a forest, read on its program and naming. -/
theorem RForest.norm_legs (Kt : OpenKit) : ∀ (cs : RForest) (s : (WordProgram × ℕ)), Backward s.1 → cs.NodesBelow s.1.length →
    (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) → ∀ nm, ∀ x ∈ (cs.norm s).2.2,
      x.Legs (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm) (cs.norm s).2.1.2
  | .nil, _, _, _, _, _ => by simp [RForest.norm]
  | .cons t rest, s, hB, hb, hk, hf => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    obtain ⟨hok, -⟩ := RTree.norm_spec Kt false t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁
    have hb₂ := RForest.nodesBelow_le hok.length_le rest hb.2
    have hk₂ : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys
    have hf₂' := hok.fitF hB hb.2 hf₂
    obtain ⟨hok₂, -⟩ := RForest.norm_spec Kt false rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂'
    intro nm x hx
    simp only [RForest.norm] at hx ⊢
    rw [normNaming_append]
    rcases List.mem_append.mp hx with hx | hx
    · exact (RTree.norm_legs Kt t s hB hb.1 (fun κ h => hk κ (.inl h)) hf₁ nm x hx).mono hok₂ rfl (le_refl _)
    · exact RForest.norm_legs Kt rest _ hok.backward hb₂ hk₂ hf₂' _ x hx
end

end SymPlGH.Paper.Section14Record
