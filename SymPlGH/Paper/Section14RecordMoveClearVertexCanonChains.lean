module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreReadouts

/-!
# The chains of the cleared tree at its root (proof of Theorem 14.10, `Clearing`)

When the vertex is already rooted at the corner of the clearing, the record makes its tree bare without re-rooting,
and the chains of the record spell the chains of the normal form of the state tree with one naming
(`bare_matches_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem forall₂_imp_mem_cv {α β : Type} {R S : α → β → Prop} : ∀ {A : List α} {B : List β}, List.Forall₂ R A B →
    (∀ a b, a ∈ A → b ∈ B → R a b → S a b) → List.Forall₂ S A B
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons (h _ _ List.mem_cons_self List.mem_cons_self h₁)
      (forall₂_imp_mem_cv h₂ fun a b ha hb hab => h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab)

theorem vertexTree_mem_trees {r : Record} {j : ℕ} (hj : j < r.vertexTrees.length) : r.vertexTrees[j].2 ∈ r.trees := by
  simp only [Record.trees, List.mem_append, List.mem_map]
  exact .inl ⟨_, List.getElem_mem hj, rfl⟩

theorem stretchTree_mem_trees {r : Record} {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) {f : Bool × RTree}
    (hf : f ∈ s.2) : f.2 ∈ r.trees := by
  simp only [Record.trees, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inr ⟨s, hs, f, hf, rfl⟩

/-- **The chains of a tree made bare at its root spell the chains of the state**, with one naming `g` that is `nm`
below the bound `b` of the keys. -/
theorem bare_matches_root (Kt : OpenKit) (s : Bool) {ws : WordProgram} {nm : Naming} {b : ℕ} {t : RTree}
    {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (hB : Backward ws) (hn : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws) (hk : ∀ κ ∈ t.keys, κ < b)
    (hm : CTree.Merged (t.toCTree ws nm) T.clean) (hG : T.Good) (hp : Pushes [] T ch cu) :
    ∃ g : Naming, (∀ κ, κ < b → g κ = nm κ) ∧
      List.Forall₂ (fun (rc : RTree) (c : CTree) =>
        rc.NodesBelow (t.bare none (ws, b + b)).2.1.length ∧
        CTree.Agrees Kt s c (rc.toCTree (t.bare none (ws, b + b)).2.1 g) ∧
        CTree.Merged (rc.toCTree (t.bare none (ws, b + b)).2.1 g) c.clean)
        (t.bare none (ws, b + b)).1 ch := by
  have hp' := pushes_clean hp hG (by simp [SidesOK])
  have hR := (RTree.bareM_spec Kt s nm (b + b) t none (ws, b + b) [] _ (ch.map CTree.clean) cu
    hB hn hf (fun κ hκ => by have := hk κ hκ; omega) le_rfl rfl (by simp [SidesOK]) hm hp').1
  have hC : List.Forall₂ (ChainMatches Kt s (t.bare none (ws, b + b)).2.1 nm (b + b))
      (t.bare none (ws, b + b)).1 (ch.map CTree.clean) :=
    hR.imp fun {rc c} h => h c ⟨[], [], c, rfl, rfl, rfl, rfl, rfl, rfl, by simp [SidesOK], by simp [SidesOK]⟩
  have hnd := (RTree.bare_keys (b + b) t none (ws, b + b) (fun κ hκ => by have := hk κ hκ; omega) le_rfl).2.1
  obtain ⟨g, hg, hF⟩ := glue_chains hC hnd
  refine ⟨g, fun κ hκ => hg κ fun hm' => by
      obtain ⟨_, _, _, h⟩ := mem_freshKeys.mp hm'
      omega, ?_⟩
  rw [List.forall₂_map_right_iff] at hF
  exact hF.imp fun {rc c} h => ⟨h.1, (CTree.agrees_clean Kt s c).trans h.2.1, h.2.2⟩


theorem forall₂_of_map_eq_cv {α : Type} {f : α → Word} : ∀ {gp : List α} {cu : List (Word × List ℕ × List ℕ)},
    gp.map f = cu.map Prod.fst → (∀ y ∈ cu, y.2.1.length = y.1.length ∧ y.2.2.length = y.1.length) →
    List.Forall₂ (fun (o : α) (y : Word × List ℕ × List ℕ) => f o = y.1 ∧ y.2.1.length = y.1.length ∧
      y.2.2.length = y.1.length) gp cu
  | [], [], _, _ => .nil
  | o :: gp, y :: cu, h, hl => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons ⟨h.1, hl y List.mem_cons_self⟩ (forall₂_of_map_eq_cv h.2 fun z hz => hl z (List.mem_cons_of_mem _ hz))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- **The data of the chains of a tree made bare at its root**: the record chains spell the state chains with one
naming, the gaps carry the strings of the cups, and the chains cut at their cups spell the old contour. -/
theorem chain_data_root (Kt : OpenKit) (s : Bool) {ws : WordProgram} {nm : Naming} {b : ℕ} {t : RTree}
    {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (hB : Backward ws) (hn : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws) (hk : ∀ κ ∈ t.keys, κ < b)
    (hm : CTree.Merged (t.toCTree ws nm) T.clean) (hG : T.Good) (hp : Pushes [] T ch cu) :
    ∃ g : Naming, (∀ κ, κ < b → g κ = nm κ) ∧
      List.Forall₂ (fun (rc : RTree) (c : CTree) =>
        rc.NodesBelow (t.bare none (ws, b + b)).2.1.length ∧ rc.ReadoutsFit (t.bare none (ws, b + b)).2.1 ∧
        CTree.Agrees Kt s c (rc.toCTree (t.bare none (ws, b + b)).2.1 g) ∧
        CTree.Merged (rc.toCTree (t.bare none (ws, b + b)).2.1 g) c.clean)
        (t.bare none (ws, b + b)).1 ch ∧
      List.Forall₂ (fun (o : Option ℕ) (y : Word × List ℕ × List ℕ) =>
        gapWord (t.bare none (ws, b + b)).2.1 o = y.1 ∧ y.2.1.length = y.1.length ∧ y.2.2.length = y.1.length)
        (t.bareGaps none (ws, b + b)) cu ∧
      ∃ ms, ChainSplit [] [] ch cu ms ∧ ms.flatten = T.items := by
  obtain ⟨g, hg, hF⟩ := bare_matches_root Kt s hB hn hf hk hm hG hp
  obtain ⟨-, -, hc⟩ := RTree.bare_ext t none (ws, b + b) hB hn (by simp)
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · have hfit : ∀ rc ∈ (t.bare none (ws, b + b)).1, rc.ReadoutsFit (t.bare none (ws, b + b)).2.1 :=
      fun rc hrc => (hc rc hrc).2 hf
    exact forall₂_imp_mem_cv hF fun rc c hrc _ h => ⟨h.1, hfit rc hrc, h.2⟩
  · have hw := (RTree.bareGaps_words t none (ws, b + b) hB hn (by simp) nm).1
    have hp' := pushes_clean hp hG (by simp [SidesOK])
    have hcw := pushes_cupWords hp'
    rw [hm.cupWords] at hw
    refine forall₂_of_map_eq_cv ?_ (pushes_cups_lengths hp)
    rw [hw, hcw]
    rfl
  · obtain ⟨ms, h₁, h₂⟩ := pushes_split hp
    exact ⟨ms, h₁, h₂⟩


/-- **The data of the chains of a tree re-rooted at its corner leaf `k` and made bare** (the old root corner `ρk`
attached): the record chains spell the state chains of the re-rooted tree with one naming, the gaps carry the strings
of the cups, and the chains cut at their cups spell the contour of the re-rooted tree. -/
theorem chain_data_reroot (Kt : OpenKit) (s : Bool) {ws : WordProgram} {nm : Naming} {b k ρk : ℕ} {t : RTree}
    {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (hB : Backward ws) (hn : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws) (hk : ∀ κ ∈ t.keys, κ < b)
    (hm : CTree.Merged (t.toCTree ws nm) T.clean) (hG : T.Good) (hkT : k ∈ t.cornerNames)
    (hp : Pushes [] (T.rerootIn k (.leaf ρk)) ch cu) :
    ∃ g : Naming, (∀ κ, κ < b → g κ = nm κ) ∧
      List.Forall₂ (fun (rc : RTree) (c : CTree) =>
        rc.NodesBelow ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1.length ∧
        rc.ReadoutsFit ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1 ∧
        CTree.Agrees Kt s c (rc.toCTree ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1 g) ∧
        CTree.Merged (rc.toCTree ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1 g) c.clean)
        ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).1 ch ∧
      List.Forall₂ (fun (o : Option ℕ) (y : Word × List ℕ × List ℕ) =>
        gapWord ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1 o = y.1 ∧ y.2.1.length = y.1.length ∧
          y.2.2.length = y.1.length)
        ((t.rerootIn b k (.corner ρk)).bareGaps none (ws, b + b)) cu ∧
      ∃ ms, ChainSplit [] [] ch cu ms ∧ ms.flatten = (T.rerootIn k (.leaf ρk)).items := by
  obtain ⟨g, hg, hF⟩ := bare_matches Kt s hB hn hf hk hm hG hkT hp
  set t₁ := t.rerootIn b k (.corner ρk) with ht₁
  have hf₁ := RTree.rerootIn_facts ws b k t (.corner ρk) hk hn hf (by simp [RTree.keys]) trivial trivial
  obtain ⟨-, -, hc⟩ := RTree.bare_ext t₁ none (ws, b + b) hB hf₁.2.1 (by simp)
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · have hfit : ∀ rc ∈ (t₁.bare none (ws, b + b)).1, rc.ReadoutsFit (t₁.bare none (ws, b + b)).2.1 :=
      fun rc hrc => (hc rc hrc).2 hf₁.2.2
    exact forall₂_imp_mem_cv hF fun rc c hrc _ h => ⟨h.1, hfit rc hrc, h.2⟩
  · have hM₁ : CTree.Merged (t₁.toCTree ws (rerootNaming nm b)) (T.clean.rerootIn k (.leaf ρk)) :=
      RTree.merged_rerootIn ws nm b k t (.corner ρk) T.clean (.leaf ρk) hk hkT hm (.leaf ρk)
    have hkTl : k ∈ T.leaves := by
      have := hm.leaves_eq
      rw [RTree.leaves_toCTree, CTree.leaves_clean] at this
      rw [← this]; exact hkT
    have hTc : (T.rerootIn k (.leaf ρk)).clean = T.clean.rerootIn k (.leaf ρk) := by
      rw [CTree.clean_rerootIn k T _ hkTl]
      exact CTree.clean_rerootIn_clean k T (.leaf ρk) hkTl trivial rfl
    have hw := (RTree.bareGaps_words t₁ none (ws, b + b) hB hf₁.2.1 (by simp) (rerootNaming nm b)).1
    have hp' := pushes_clean hp (CTree.Good.rerootIn k _ hG trivial) (by simp [SidesOK])
    have hcw := pushes_cupWords hp'
    rw [hM₁.cupWords, ← hTc] at hw
    refine forall₂_of_map_eq_cv ?_ (pushes_cups_lengths hp)
    rw [hw, hcw]
    rfl
  · obtain ⟨ms, h₁, h₂⟩ := pushes_split hp
    exact ⟨ms, h₁, h₂⟩

end SymPlGH.Paper.Section14Record
