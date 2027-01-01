module

public import SymPlGH.Even.Direct.Leaf.LeafDigonCloseFacts
public import SymPlGH.Even.Direct.Leaf.LeafPetalOldNodes
public import SymPlGH.Even.Direct.Leaf.LeafHubShape
public import SymPlGH.Even.Direct.NodesAvoid
public import SymPlGH.Even.Direct.Route.RouteTag1

/-!
# The anchor clauses after the move of tag 2

Lemmas 14.9, 14.11, 14.23 and 14.34. The nodes the move of
tag 2 writes that are not physical are the old nodes of the state renamed and grouping junctions on old words, and the
move extends the word program (`ReplayTable.tag2State_split`); a renaming keeps the labels, the recipes and the shape
of the vacua, so no node is a host passage, the owners avoid what the owners of the state avoid, the vacua keep one
unflagged port and the cups of the owners stay on words of old letters (`ReplayTable.anchorNodes_renamed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Source

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The four node clauses of the anchor pass a writer whose nodes that are not physical are those before, renamed,
and grouping junctions, and which extends the word program** (Lemmas 14.23 and 14.34): a renaming keeps the labels, the
recipes and the shape of a vacuum node. -/
theorem anchorNodes_renamed {m m' : Macro} {σ : ℕ → ℕ} {e₀ : ℕ} (wf : m.WellFormed)
    (split : ∀ v ∈ m'.2.2, T.physNode v = false →
      (∃ u ∈ m.2.2, v = renameNode σ u) ∨ ∃ w, v.1 = .inr (junctionRecipe e₀ w))
    (ext : ProgExtends m m')
    (noHostPass : ∀ v ∈ m.2.2, v.1 ≠ .inl T.hostPass)
    (avoid : ∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ m.2.2)
    (vacPorts : ∀ v ∈ m.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ m.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (m.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (m.1.word w)) :
    (∀ v ∈ m'.2.2, v.1 ≠ .inl T.hostPass) ∧ (∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ m'.2.2) ∧
      (∀ v ∈ m'.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)])) ∧
      ∀ v ∈ m'.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
        (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (m'.1.word w)) ∧
          ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (m'.1.word w) := by
  have recipeNP : ∀ v : MacroVertex, ∀ recipe, v.1 = .inr recipe → T.physNode v = false := fun v recipe hr => by
    unfold ReplayTable.physNode
    rw [hr]
  refine ⟨fun v hv e => ?_, fun l₀ free v hv recipe hr => ?_, fun v hv hvac => ?_, fun v hv vb va J₀ hr => ?_⟩
  · have hp : T.physNode v = false := by
      unfold ReplayTable.physNode
      rw [e]
      exact T.physicalLabel_hostPass
    rcases split v hv hp with ⟨u, hu, rfl⟩ | ⟨w, hw⟩
    · exact noHostPass u hu e
    · rw [hw] at e
      cases e
  · rcases split v hv (recipeNP v recipe hr) with ⟨u, hu, rfl⟩ | ⟨w, hw⟩
    · exact avoid l₀ free u hu recipe hr
    · rw [hw] at hr
      cases hr
      exact List.not_mem_nil
  · obtain ⟨b', ω, hω, e⟩ := id hvac
    rcases split v hv (T.physNode_of_recordNode (m := m) (Or.inl ⟨ω, T.vacuaOld b' ω hω, e⟩)) with
      ⟨u, hu, rfl⟩ | ⟨w, hw⟩
    · obtain ⟨ω', r, rfl⟩ := vacPorts u hu hvac
      exact ⟨ω', σ r, rfl⟩
    · rw [hw] at e
      cases e
  · rcases split v hv (recipeNP v _ hr) with ⟨u, hu, rfl⟩ | ⟨w, hw⟩
    · obtain ⟨hb', ha'⟩ := cupsOld u hu vb va J₀ hr
      have hwi := wf.recipes u hu _ hr
      refine ⟨fun w' e' => ?_, fun w' e' => ?_⟩
      · subst e'
        rw [ext.word hwi.1.1]
        exact hb' w' rfl
      · subst e'
        rw [ext.word hwi.1.2]
        exact ha' w' rfl
    · rw [hw] at hr
      simp only [junctionRecipe, Sum.inr.injEq, Expr.comp.injEq, Expr.tensor.injEq] at hr
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hr
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **The nodes of the black leaf petal that are not physical** are the old nodes of the state renamed and grouping
junctions, and the move extends the word program (Section 14). -/
theorem tag2State_split (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord s.1 p.1, a.1 ∈ T.oldLetters)
    (oldIn : ∀ v ∈ old, v ∈ s.1.2.2) :
    ∃ σ : ℕ → ℕ, (∀ v ∈ (T.tag2State M hostIn legs root stem fringe d s).1.2.2, T.physNode v = false →
      (∃ u ∈ s.1.2.2, v = renameNode σ u) ∨ ∃ w, v.1 = .inr (junctionRecipe s.1.1.length w)) ∧
      ProgExtends s.1 (T.tag2State M hostIn legs root stem fringe d s).1 := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  unfold ReplayTable.tag2State
  split_ifs with rr
  · obtain ⟨⟨σ, ⟨J, e, hJ⟩, more, hmore, -⟩, -⟩ := T.tag2WriteDigon_facts M s.1 hostIn legs physical old root stem
      fringe W d bl rr s.freshBase hb T.matesOn_old
    refine ⟨σ, fun v hv hp => ?_, ⟨more, hmore⟩⟩
    have hv' : v ∈ T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d s.freshBase s.1).2.2 :=
      List.mem_filter.mpr ⟨hv, by simp [hp]⟩
    rw [e] at hv'
    rcases List.mem_append.mp hv' with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨u, (List.mem_filter.mp hu).1, rfl⟩
    · obtain ⟨w, hw, -⟩ := hJ v h
      exact Or.inr ⟨w, hw⟩
  · obtain ⟨J, hperm, hJ⟩ := T.tag2WriteHub_oldNodes M s.1 hostIn legs physical old root stem fringe W d bl rr
      s.freshBase hb oldNP oldPorts
    refine ⟨mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName s.freshBase 0 0)
      (sweepName s.freshBase 0 1) (sweepName s.freshBase 0 2))), fun v hv hp => ?_,
      T.progExtends_tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1⟩
    rcases List.mem_append.mp (hperm.subset (List.mem_filter.mpr ⟨hv, by simp [hp]⟩)) with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨u, oldIn u hu, rfl⟩
    · exact Or.inr (hJ v h)

end ReplayTable

end SymPlGH.Record.Direct
