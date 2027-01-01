module

public import SymPlGH.Paper.Section14RecordMoveSizeBare
public import SymPlGH.Paper.Section14RecordMoveSizeGrow
public import SymPlGH.Paper.Section14RecordMoveSizeNorm
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWLPDetached
public import SymPlGH.Paper.Section14RecordMoveSizeLeafSteps

/-!
# The numbers written by the clearing of a vertex (proof of Lemma 14.23)

The cups of a face after the clearing of a vertex (`clearFaceCups`) stand at letters of its new reading, so at most
its items times `2^|ws|` (`clearFaceCups_le`); the clearing then grows the record with cups of free numbers at most `X`
as soon as the items of the cleared record times `2^L` are at most `X` (`clearVertex_grows`). The trees of the cleared
record are its old trees, the collapsed chains of the hub and the grafts, whose numbers are at most the bound `Y` of
the old numbers, twice the fresh key, the nodes of the program and the nodes of the hub, with two (`clearVertex_trees`);
their tokens grow by at most twenty for each node of the hub, and twenty (`clearVertex_treesCode`). The dart code, the
exponent, the number of faces and of forms and the wires of the forms stay (`clearVertex_forms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The letters of the cups -/

theorem itemsLetters_append (ws : WordProgram) (l₁ l₂ : List RItem) :
    itemsLetters ws (l₁ ++ l₂) = itemsLetters ws l₁ + itemsLetters ws l₂ := by
  simp [itemsLetters]

theorem itemsLetters_cons (ws : WordProgram) (it : RItem) (l : List RItem) :
    itemsLetters ws (it :: l) = (ws.word it.node).length + itemsLetters ws l := by
  simp [itemsLetters]

theorem secCups_le (ws : WordProgram) : ∀ (s : List CTok) (n : ℕ), ∀ c ∈ secCups ws s n,
    c.1 ≤ n + itemsLetters ws (secItems s)
  | [], n, c, h => by simp [secCups] at h
  | .item it :: rest, n, c, h => by
    have := secCups_le ws rest (n + (ws.word it.node).length) c h
    simp only [secItems, List.filterMap_cons] at this ⊢
    rw [itemsLetters_cons]
    omega
  | .gap (some p) :: rest, n, c, h => by
    simp only [secCups, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [secItems, List.filterMap_cons]; omega
    · have := secCups_le ws rest n c h
      simpa [secItems, List.filterMap_cons] using this
  | .gap none :: rest, n, c, h => by
    have := secCups_le ws rest n c h
    simpa [secItems, List.filterMap_cons] using this
  | .corner _ :: rest, n, c, h => by
    have := secCups_le ws rest n c h
    simpa [secItems, List.filterMap_cons] using this

theorem clearEntryCups_le (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) (a a' : ℕ)
    (en : List RItem) : ∀ c ∈ clearEntryCups r ws x secs a a' en, c.1 ≤ itemsLetters ws (clearEntry r x secs a a' en) := by
  intro c hc
  unfold clearEntryCups at hc
  unfold clearEntry
  split at hc
  · next j hj =>
    rw [itemsLetters_append]
    exact secCups_le ws _ _ c hc
  · simp at hc

theorem runCups_le (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (qs : List ((ℕ × ℕ) × List RItem)), ∀ c ∈ runCups r ws x secs qs,
      c.1 ≤ (qs.map fun q => itemsLetters ws (clearEntry r x secs q.1.1 q.1.2 q.2)).sum
  | [], c, h => by simp [runCups] at h
  | q :: qs, c, h => by
    simp only [runCups, List.mem_append, List.mem_map] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with h | ⟨c', hc', rfl⟩
    · have := clearEntryCups_le r ws x secs q.1.1 q.1.2 q.2 c h; omega
    · have := runCups_le r ws x secs qs c' hc'; simp only; omega

theorem itemsLetters_flatten (ws : WordProgram) : ∀ L : List (List RItem),
    itemsLetters ws L.flatten = (L.map (itemsLetters ws)).sum
  | [] => by simp [itemsLetters]
  | l :: L => by rw [List.flatten_cons, itemsLetters_append, itemsLetters_flatten ws L]; simp

/-- **The cups of a face after the clearing stand at letters of its new reading.** -/
theorem clearFaceCups_le (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok))
    (f : List ℕ × List (List RItem) × ℕ) :
    ∀ c ∈ clearFaceCups r ws x secs f, c.1 ≤ itemsLetters ws (clearEntries r x secs f).flatten := by
  intro c hc
  have h := runCups_le r ws x secs _ c hc
  rw [itemsLetters_flatten]
  unfold clearEntries
  rw [List.map_reverse, List.sum_reverse] at h
  simpa [List.map_map, Function.comp_def] using h

/-! ## Placing the cups -/

variable {X A L : ℕ}

theorem placeOneCup_forms (s : CupState) (c : ℕ × ℕ) :
    (placeOneCup s c).2.1.length = s.2.1.length ∧
      ∀ g ∈ (placeOneCup s c).2.1, ∃ g₀ ∈ s.2.1, g.right = g₀.right ∧ g.left = g₀.left := by
  unfold placeOneCup
  split
  · next fm hfm =>
    refine ⟨by simp, fun g hg => ?_⟩
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    split
    · exact ⟨fm, List.mem_of_find?_eq_some hfm, rfl, rfl⟩
    · exact ⟨g₀, hg₀, rfl, rfl⟩
  · exact ⟨rfl, fun g hg => ⟨g, hg, rfl, rfl⟩⟩

theorem placeOneCup_exprs (s : CupState) (c : ℕ × ℕ) (hc : c.1 ≤ X) :
    ∃ more, (placeOneCup s c).1 = s.1 ++ more ∧ ∀ e ∈ more, e.SizeOK X A := by
  unfold placeOneCup
  split
  · refine ⟨_, rfl, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by simp [ENode.FreeLe, hc], fun t w h => by simp at h⟩
  · refine ⟨_, rfl, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact ⟨by simp [ENode.FreeLe, hc], fun t w h => by simp at h⟩

theorem placeCups_forms : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    (placeCups s cups).2.1.length = s.2.1.length ∧
      ∀ g ∈ (placeCups s cups).2.1, ∃ g₀ ∈ s.2.1, g.right = g₀.right ∧ g.left = g₀.left
  | [], s => ⟨by simp [placeCups], fun g hg => ⟨g, by simpa [placeCups] using hg, rfl, rfl⟩⟩
  | c :: cups, s => by
    obtain ⟨hl, hw⟩ := placeOneCup_forms s c
    obtain ⟨hl', hw'⟩ := placeCups_forms cups (placeOneCup s c)
    refine ⟨?_, fun g hg => ?_⟩
    · show (placeCups (placeOneCup s c) cups).2.1.length = _
      rw [hl', hl]
    · obtain ⟨g₁, hg₁, e₁, e₂⟩ := hw' g hg
      obtain ⟨g₀, hg₀, e₃, e₄⟩ := hw g₁ hg₁
      exact ⟨g₀, hg₀, e₁.trans e₃, e₂.trans e₄⟩

theorem placeCups_exprs_ok : ∀ (cups : List (ℕ × ℕ)) (s : CupState), (∀ c ∈ cups, c.1 ≤ X) →
    ∃ more, (placeCups s cups).1 = s.1 ++ more ∧ ∀ e ∈ more, e.SizeOK X A
  | [], s, _ => ⟨[], by simp [placeCups], by simp⟩
  | c :: cups, s, h => by
    obtain ⟨m, hm, hmo⟩ := placeOneCup_exprs (A := A) s c (h c (by simp))
    obtain ⟨m', hm', hmo'⟩ := placeCups_exprs_ok cups (placeOneCup s c) fun c' hc' => h c' (by simp [hc'])
    refine ⟨m ++ m', ?_, ?_⟩
    · show (placeCups (placeOneCup s c) cups).1 = _
      rw [hm', hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hmo e he
      · exact hmo' e he

/-! ## The faces -/

theorem clearFaces_forms (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      (clearFaces r ws x secs fs s).2.2.length = s.2.length ∧
        (∀ g ∈ (clearFaces r ws x secs fs s).2.2, ∃ g₀ ∈ s.2, g.right = g₀.right ∧ g.left = g₀.left) ∧
        (clearFaces r ws x secs fs s).1.map (fun f => (f.1, f.2.1)) = fs.map fun f => (f.1, clearEntries r x secs f)
  | [], s => ⟨by simp [clearFaces], fun g hg => ⟨g, by simpa [clearFaces] using hg, rfl, rfl⟩, by simp [clearFaces]⟩
  | f :: fs, s => by
    obtain ⟨hl, hw⟩ := placeCups_forms (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
    obtain ⟨hl', hw', hf'⟩ := clearFaces_forms r ws x secs fs
      ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
        (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
    refine ⟨?_, ?_, ?_⟩
    · show (clearFaces r ws x secs fs _).2.2.length = _
      rw [hl']; exact hl
    · intro g hg
      obtain ⟨g₁, hg₁, e₁, e₂⟩ := hw' g hg
      obtain ⟨g₀, hg₀, e₃, e₄⟩ := hw g₁ hg₁
      exact ⟨g₀, hg₀, e₁.trans e₃, e₂.trans e₄⟩
    · simp only [clearFaces, List.map_cons, hf']

theorem clearFaces_exprs_ok (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      (∀ f ∈ fs, ∀ c ∈ clearFaceCups r ws x secs f, c.1 ≤ X) →
      ∃ more, (clearFaces r ws x secs fs s).2.1 = s.1 ++ more ∧ ∀ e ∈ more, e.SizeOK X A
  | [], s, _ => ⟨[], by simp [clearFaces], by simp⟩
  | f :: fs, s, h => by
    obtain ⟨m, hm, hmo⟩ := placeCups_exprs_ok (A := A) (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
      (h f (by simp))
    obtain ⟨m', hm', hmo'⟩ := clearFaces_exprs_ok r ws x secs fs
      ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
        (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1) fun g hg => h g (by simp [hg])
    refine ⟨m ++ m', ?_, ?_⟩
    · show (clearFaces r ws x secs fs _).2.1 = _
      rw [hm']; simp only at hm; rw [hm, List.append_assoc]
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hmo e he
      · exact hmo' e he

/-! ## The cleared record -/

theorem items_le_of_mem {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    f.2.1.flatten.length ≤ r.items := by
  unfold Record.items
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten.length) hf)

/-- **The clearing of a vertex keeps the number of forms and their wires.** -/
theorem clearVertex_forms (r : Record) (x : ℕ) : (r.clearVertex x).forms.length = r.forms.length ∧
    ∀ g ∈ (r.clearVertex x).forms, ∃ g₀ ∈ r.forms, g.right = g₀.right ∧ g.left = g₀.left := by
  rcases hd : r.clearData x with _ | ⟨ρ, ch, gp, ws⟩
  · have : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [this]; exact ⟨rfl, fun g hg => ⟨g, hg, rfl, rfl⟩⟩
  · obtain ⟨-, -, -, -, -, hB⟩ := Record.clearVertex_some hd
    obtain ⟨h₁, h₂, -⟩ := clearFaces_forms r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    rw [hB]; exact ⟨h₁, h₂⟩

theorem faces_length_clearVertex (r : Record) (x : ℕ) : (r.clearVertex x).faces.length = r.faces.length := by
  rcases hd : r.clearData x with _ | ⟨ρ, ch, gp, ws⟩
  · have : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [this]
  · obtain ⟨-, -, hF, -⟩ := Record.clearVertex_some hd
    obtain ⟨-, -, h₃⟩ := clearFaces_forms r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    rw [hF]
    simpa using congrArg List.length h₃

/-- **The clearing of a vertex grows the record** when its items times `2^L` are at most `X`. -/
theorem clearVertex_grows (r : Record) (x : ℕ) (hX : (r.clearVertex x).items * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.clearVertex x) := by
  rcases hd : r.clearData x with _ | ⟨ρ, ch, gp, ws⟩
  · have : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [this]; exact Grows.refl L _ r
  · obtain ⟨hv, hs, hF, hP, hE, hB⟩ := Record.clearVertex_some hd
    obtain ⟨hi, -, -, hws⟩ := Record.clearData_some hd
    set secs := splitCorners (chainToks ch gp)
    obtain ⟨more, hmore⟩ : ∃ more, ws = r.program ++ more := by
      rw [hws]
      exact (RTree.bare_bound _ none _ (payload_of_code _ fun y hy => le_foldr_max_nat hy) (by simp)).1
    obtain ⟨m₀, hm₀, -⟩ := clearFaces_exprs r ws x secs r.faces (r.exprs, r.forms)
    refine ⟨⟨more, by rw [hP, hmore]⟩, le_of_eq (clearVertex_forms r x).1, m₀, by rw [hE, hm₀], fun hL e he => ?_⟩
    rw [hP] at hL
    have hcups : ∀ f ∈ r.faces, ∀ c ∈ clearFaceCups r ws x secs f, c.1 ≤ X := by
      intro f hf c hc
      have h₁ := clearFaceCups_le r ws x secs f c hc
      have h₂ := itemsLetters_le ws (clearEntries r x secs f).flatten
      obtain ⟨-, -, h₃⟩ := clearFaces_forms r ws x secs r.faces (r.exprs, r.forms)
      have hmem : (f.1, clearEntries r x secs f) ∈ (clearFaces r ws x secs r.faces (r.exprs, r.forms)).1.map
          (fun f => (f.1, f.2.1)) := by rw [h₃]; exact List.mem_map_of_mem hf
      obtain ⟨f', hf', e'⟩ := List.mem_map.1 hmem
      have h₄ : f'.2.1.flatten.length ≤ (r.clearVertex x).items := items_le_of_mem (by rw [hF]; exact hf')
      have e₂ : f'.2.1 = clearEntries r x secs f := (Prod.mk.inj e').2
      rw [e₂] at h₄
      calc c.1 ≤ _ := h₁
        _ ≤ _ := h₂
        _ ≤ (r.clearVertex x).items * 2 ^ L := Nat.mul_le_mul h₄ (pow_le_pow_of_le' hL)
        _ ≤ X := hX
    obtain ⟨m₁, hm₁, hmo⟩ := clearFaces_exprs_ok (A := A) r ws x secs r.faces (r.exprs, r.forms) hcups
    rw [hm₁] at hm₀
    have := List.append_cancel_left hm₀
    subst this
    exact hmo e he

/-! ## The trees of the cleared record -/

theorem freshKey_le {r : Record} {M : ℕ} (ht : ∀ t ∈ r.trees, t.Payload M) (hk : ∀ it ∈ r.allItems, it.key ≤ M) :
    r.freshKey ≤ M + 1 := by
  unfold Record.freshKey
  have : ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)).foldr max 0 ≤ M := by
    refine foldr_max_le fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht', hk'⟩ := List.mem_flatMap.1 hx
      exact keys_payload t (ht t ht') x hk'
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
      exact hk it hit
  omega

theorem mem_trees_set_appendStretch {vs : List (ℕ × RTree)} {i : ℕ} {v : ℕ × RTree}
    {ss : List (ℕ × List (Bool × RTree))} {j : ℕ} {more : List (Bool × RTree)} {t : RTree}
    (h : t ∈ (vs.set i v).map Prod.snd ++ (appendStretch ss j more).flatMap fun s => s.2.map Prod.snd) :
    t ∈ vs.map Prod.snd ++ ss.flatMap (fun s => s.2.map Prod.snd) ∨ t = v.2 ∨ t ∈ more.map Prod.snd := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact .inl (List.mem_append_left _ (List.mem_map_of_mem hw))
    · exact .inr (.inl rfl)
  · unfold appendStretch at h
    split_ifs at h with h₁ h₂
    · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      rw [List.getElem_modify] at ht
      split_ifs at ht with hk'
      · simp only [List.map_append, List.mem_append] at ht
        rcases ht with ht | ht
        · exact .inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem _, ht⟩))
        · exact .inr (.inr ht)
      · exact .inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem _, ht⟩))
    · exact .inl (List.mem_append_right _ h)
    · rw [List.flatMap_append] at h
      rcases List.mem_append.1 h with h | h
      · exact .inl (List.mem_append_right _ h)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
        exact .inr (.inr h)

theorem mem_of_mem_dropWhile' {α : Type} (p : α → Bool) {l : List α} {a : α} (h : a ∈ l.dropWhile p) : a ∈ l := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]; exact List.mem_append_right _ h

theorem mem_of_mem_takeWhile' {α : Type} (p : α → Bool) {l : List α} {a : α} (h : a ∈ l.takeWhile p) : a ∈ l := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]; exact List.mem_append_left _ h

/-- **The numbers of the trees after the clearing of a vertex**: the old trees, and the chains of the hub, whose
numbers are at most the bound `Y` of the old numbers, three times the fresh key, the nodes of the program after the
clearing and the nodes of the trees, with two. -/
theorem clearVertex_trees {r : Record} {Y : ℕ} (hY : ∀ t ∈ r.trees, t.Payload Y)
    (hn : ∀ i, r.graph.cornerNames.getD i 0 ≤ Y) (x : ℕ) :
    ∀ t ∈ (r.clearVertex x).trees,
      t.Payload (Y + 3 * r.freshKey + 2 + (r.clearVertex x).program.length + r.treeNodes) := by
  rcases hd : r.clearData x with _ | ⟨ρ, ch, gp, ws⟩
  · have : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [this]; intro t ht; exact (hY t ht).mono (by omega)
  · obtain ⟨hv, hs, -, hP, -⟩ := Record.clearVertex_some hd
    obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some hd
    set hub := (r.vertexTrees[r.hubIndex x]).2
    have hhub : hub.Payload Y := hY hub (List.mem_append_left _ (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩))
    have hhn : hub.nodes ≤ r.treeNodes := tree_nodes_le_vertex (List.getElem_mem hi)
    set t₀ := rerootAt r.graph r.freshKey x ρ hub
    have h₀ : t₀.Payload (r.freshKey + Y) ∧ t₀.nodes ≤ hub.nodes + 1 := by
      unfold t₀ rerootAt
      split_ifs
      · refine ⟨rerootIn_payload hub _ hhub (by
          show r.graph.cname ρ ≤ r.freshKey + Y
          have := hn ρ; unfold DartCode.cname; omega), ?_⟩
        have := rerootIn_nodes_le r.freshKey (r.graph.cname x) hub (.corner (r.graph.cname ρ))
        simpa [RTree.nodes] using this
      · exact ⟨hhub.mono (by omega), by omega⟩
    obtain ⟨-, -, -, hk, -, hpay⟩ := RTree.bare_bound t₀ none (r.program, r.freshKey + r.freshKey) h₀.1 (by simp)
    have hch' : ∀ u ∈ ch, u.Payload (Y + 3 * r.freshKey + 2 + (r.clearVertex x).program.length + r.treeNodes) := by
      intro u hu
      rw [hch] at hu
      refine (hpay u hu).mono ?_
      rw [hP, hws]
      simp only at hk
      omega
    intro t ht
    unfold Record.trees at ht
    rw [hv, hs] at ht
    rcases mem_trees_set_appendStretch ht with ht | rfl | ht
    · exact (hY t ht).mono (by omega)
    · exact collapse_payload fun u hu => hch' u (mem_of_mem_dropWhile' _ hu)
    · simp only [List.map_map, Function.comp_def, List.map_id'] at ht
      exact hch' t (mem_of_mem_takeWhile' _ ht)

theorem sum_code_le_nodes (l : List RTree) : (l.map fun t => t.code.length).sum ≤ 5 * (l.map RTree.nodes).sum :=
  treesCode_le l

/-- **The tokens of the trees after the clearing of a vertex** grow by at most ten for each node of the trees, and
twelve. -/
theorem clearVertex_treesCode (r : Record) (x : ℕ) :
    treesCode (r.clearVertex x).trees ≤ treesCode r.trees + 10 * r.treeNodes + 12 := by
  rcases hd : r.clearData x with _ | ⟨ρ, ch, gp, ws⟩
  · have : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [this]; omega
  · obtain ⟨hv, hs, -⟩ := Record.clearVertex_some hd
    obtain ⟨hi, hρ, hch, -⟩ := Record.clearData_some hd
    set hub := (r.vertexTrees[r.hubIndex x]).2
    have hhn : hub.nodes ≤ r.treeNodes := tree_nodes_le_vertex (List.getElem_mem hi)
    set t₀ := rerootAt r.graph r.freshKey x ρ hub
    have h₀ : t₀.nodes ≤ hub.nodes + 1 := by
      unfold t₀ rerootAt
      split_ifs
      · have := rerootIn_nodes_le r.freshKey (r.graph.cname x) hub (.corner (r.graph.cname ρ))
        simpa [RTree.nodes] using this
      · omega
    obtain ⟨-, -, -, -, hsum, -⟩ := RTree.bare_bound t₀ none (r.program, r.freshKey + r.freshKey)
      (payload_of_code _ fun y hy => le_foldr_max_nat hy) (by simp)
    rw [← hch] at hsum
    have hc := sum_code_le_nodes ch
    set g : RTree → ℕ := fun t => t.code.length
    have e₁ : treesCode (r.clearVertex x).trees = ((r.clearVertex x).trees.map g).sum := rfl
    have e₂ : treesCode r.trees = (r.trees.map g).sum := rfl
    have T1 := Record.trees_sum (r.clearVertex x) g
    have T2 := Record.trees_sum r g
    rw [hv, hs, sum_appendStretch, List.map_set] at T1
    have h₁ := sum_map_set g (r.vertexTrees.map Prod.snd) (r.hubIndex x)
      (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)).2 (by simpa using hi)
    have h₂ : g (RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)) ≤
        ((ch.dropWhile fun t => t.cornerNames.isEmpty).map g).sum + 2 := collapse_code_length _
    have hsplit := List.takeWhile_append_dropWhile (p := fun t : RTree => t.cornerNames.isEmpty) (l := ch)
    have h₃ : ((ch.takeWhile fun t => t.cornerNames.isEmpty).map g).sum +
        ((ch.dropWhile fun t => t.cornerNames.isEmpty).map g).sum = (ch.map g).sum := by
      conv_rhs => rw [← hsplit, List.map_append, List.sum_append]
    have h₄ : ((((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g)).map
        Prod.snd).map g).sum = ((ch.takeWhile fun t => t.cornerNames.isEmpty).map g).sum := by
      simp [Function.comp_def]
    rw [h₄] at T1
    simp only [List.getElem_map] at h₁
    dsimp only at h₁ T1
    have : (ch.map g).sum ≤ 10 * r.treeNodes + 10 := by
      have : (ch.map fun t => t.code.length).sum = (ch.map g).sum := rfl
      omega
    omega

end SymPlGH.Paper.Section14Record
