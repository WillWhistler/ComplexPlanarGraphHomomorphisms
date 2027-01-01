module

public import SymPlGH.Paper.Section14RecordMoveClearVertexShape
public import SymPlGH.Paper.Section14RecordMoveClearVertexChains

/-!
# The trees of the vertices after the clearing (proof of Theorem 14.10, `Clearing`)

The cleared tree of the vertex is one equality tensor over its chains (`RTree.collapse`), the state tree one COPY
vertex over its chains: when the chains match one by one, the trees match (`collapse_matches`). The trees of the
other vertices keep matching under the longer program and a naming that changes only above the keys of the record
(`matches_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Agreement over the children of a COPY vertex -/

theorem forest_agrees_ofList (Kt : OpenKit) (s : Bool) : ∀ {A B : List CTree},
    List.Forall₂ (CTree.Agrees Kt s) A B →
      (CForest.ofList A).items = (CForest.ofList B).items ∧
        (CForest.ofList A).word (Kt.strand s) = (CForest.ofList B).word (Kt.strand s) ∧
        ∀ p, p < Kt.q → ∀ κ ℓ : ℕ → ℕ,
          (CForest.ofList A).val (Kt.strand s) p κ ℓ = (CForest.ofList B).val (Kt.strand s) p κ ℓ
  | [], [], .nil => ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
  | a :: A, b :: B, .cons h hs => by
    obtain ⟨h₁, h₂, h₃⟩ := forest_agrees_ofList Kt s hs
    refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
    · simp only [CForest.ofList, CForest.items, h.1, h₁]
    · simp only [CForest.ofList, CForest.word, h.2.1, h₂]
    · simp only [CForest.ofList, CForest.val, h.2.2 p hp κ ℓ, h₃ p hp κ ℓ]

/-- Agreeing children give agreeing COPY vertices. -/
theorem agrees_copy_ofList (Kt : OpenKit) (s : Bool) {A B : List CTree} (h : List.Forall₂ (CTree.Agrees Kt s) A B) :
    CTree.Agrees Kt s (.copy (CForest.ofList A)) (.copy (CForest.ofList B)) := by
  obtain ⟨h₁, h₂, h₃⟩ := forest_agrees_ofList Kt s h
  exact ⟨by simp [CTree.items, h₁], by simp [CTree.word, h₂], fun p hp κ ℓ => by simp [CTree.val, h₃ p hp κ ℓ]⟩

/-- A COPY vertex with one child agrees with the child. -/
theorem agrees_copy_one (Kt : OpenKit) (s : Bool) (c : CTree) :
    CTree.Agrees Kt s (.copy (CForest.ofList [c])) c := by
  refine ⟨by simp [CForest.ofList, CTree.items, CForest.items], by simp [CForest.ofList, CTree.word, CForest.word],
    fun p _ κ ℓ => by simp [CForest.ofList, CTree.val, CForest.val]⟩

theorem RTree.toCTree_collapse (ws : WordProgram) (g : Naming) :
    ∀ L : List RTree, (RTree.collapse L).toCTree ws g =
      if L.length = 1 then (L.headD (.equality .nil)).toCTree ws g else .copy (CForest.ofList (L.map fun t => t.toCTree ws g))
  | [] => rfl
  | [t] => rfl
  | t :: u :: ts => by
    simp only [RTree.collapse, RTree.toCTree, RForest.toCForest_ofTrees, List.length_cons]
    rw [if_neg (by omega)]

theorem cleanList_chains {L : List CTree} (h : ∀ c ∈ L, c.clean.isEmptyCopy = false) :
    cleanList L = L.map CTree.clean := by
  unfold cleanList
  rw [List.filter_eq_self.mpr]
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  simp [h c' hc']

theorem mergedF_ofList : ∀ {A B : List CTree}, List.Forall₂ CTree.Merged A B →
    CForest.MergedF (CForest.ofList A) (CForest.ofList B)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons _ _ _ _ h (mergedF_ofList hs)

/-- **The cleared tree of a vertex matches the state's COPY vertex over its chains** when the chains match one by one
and none cleans to an empty COPY vertex. -/
theorem collapse_matches (Kt : OpenKit) (s : Bool) (ws : WordProgram) (g : Naming) {rs : List RTree} {cs : List CTree}
    (h : List.Forall₂ (fun (rc : RTree) (c : CTree) => CTree.Agrees Kt s c (rc.toCTree ws g) ∧
      CTree.Merged (rc.toCTree ws g) c.clean) rs cs)
    (hne : ∀ c ∈ cs, c.clean.isEmptyCopy = false) :
    CTree.Matches Kt s (.copy (CForest.ofList cs)) ((RTree.collapse rs).toCTree ws g) := by
  have hclean : (CTree.copy (CForest.ofList cs)).clean = (CForest.ofList (cs.map CTree.clean)).collapse := by
    rw [CTree.clean_copy, CForest.clean_ofList, cleanList_chains hne]
  unfold CTree.Matches
  rw [RTree.toCTree_collapse, hclean]
  have hlen := h.length_eq
  match rs, cs, h with
  | [], [], .nil => exact ⟨CTree.Agrees.refl _ _ _, .copy _ _ .nil⟩
  | [rc], [c], .cons h₁ .nil =>
    simp only [List.length_singleton, ↓reduceIte, List.headD_cons, List.map_cons, List.map_nil, CForest.ofList,
      CForest.collapse]
    exact ⟨(agrees_copy_one Kt s c).trans h₁.1, h₁.2⟩
  | rc :: rc' :: rcs, c :: c' :: cs', h =>
    have hl : ¬ (rc :: rc' :: rcs).length = 1 := by simp
    rw [if_neg hl]
    have hA : List.Forall₂ (CTree.Agrees Kt s) (c :: c' :: cs')
        ((rc :: rc' :: rcs).map fun t => t.toCTree ws g) := by
      rw [List.forall₂_map_right_iff]
      exact (forall₂_swap h).imp fun {_ _} h' => h'.1
    have hM : List.Forall₂ CTree.Merged ((rc :: rc' :: rcs).map fun t => t.toCTree ws g)
        ((c :: c' :: cs').map CTree.clean) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact h.imp fun {_ _} h' => h'.2
    refine ⟨agrees_copy_ofList Kt s hA, ?_⟩
    rw [show (CForest.ofList ((c :: c' :: cs').map CTree.clean)).collapse =
      .copy (CForest.ofList ((c :: c' :: cs').map CTree.clean)) from rfl]
    exact .copy _ _ (mergedF_ofList hM)


/-- **A tree the clearing does not touch keeps its tree of the diagram** under the longer program and a naming that
agrees below the bound of its keys. -/
theorem toCTree_keep {ws more : WordProgram} (hB : Backward ws) {nm g : Naming} {b : ℕ} (hg : ∀ κ, κ < b → g κ = nm κ)
    {t : RTree} (hn : t.NodesBelow ws.length) (hk : ∀ κ ∈ t.keys, κ < b) :
    t.toCTree (ws ++ more) g = t.toCTree ws nm :=
  RTree.toCTree_append ws more hB nm g t hn fun κ hκ s i => by rw [hg κ (hk κ hκ)]

theorem matches_keep {Kt : OpenKit} {s : Bool} {T : CTree} {ws more : WordProgram} (hB : Backward ws) {nm g : Naming}
    {b : ℕ} (hg : ∀ κ, κ < b → g κ = nm κ) {t : RTree} (hn : t.NodesBelow ws.length) (hk : ∀ κ ∈ t.keys, κ < b)
    (h : CTree.Matches Kt s T (t.toCTree ws nm)) : CTree.Matches Kt s T (t.toCTree (ws ++ more) g) := by
  rw [toCTree_keep hB hg hn hk]; exact h

end SymPlGH.Paper.Section14Record
