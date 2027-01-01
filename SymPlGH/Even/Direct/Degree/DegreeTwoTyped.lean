module

public import SymPlGH.Even.Direct.Route.RouteTyped
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBWritten

/-!
# The degree-two move of case B keeps the route typing

Theorem 14.1 and Lemmas 14.8 and 14.34. The contractions of
case B erase the stems of `z` and `x` and rename the surviving ports by identifying ribbons with equal words (the host
ribbon read by a corner with the host ribbon it writes, the two `Y` ribbons of a strip). Every node of the new drawing
is a node of the old one renamed, with the same words at its ports, over the word program extended by the empty word;
so the route typing is kept (`tag0WriteB_routeTyped`).

* `eraseAll_subset`, `macroWord_mergeRename`: the nodes kept and the words under an identification.
* `tag0WriteB_nodes_renamed`, `tag0WriteB_routeTyped`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Every member of a list with some members erased is a member of the list. -/
theorem eraseAll_subset {α : Type} [DecidableEq α] : ∀ (l R : List α), ∀ a ∈ eraseAll l R, a ∈ l
  | _, [], _, h => h
  | l, r :: rs, a, h => List.erase_subset (eraseAll_subset (l.erase r) rs a h)

/-- An identification of ribbons with equal words keeps the word of every ribbon. -/
theorem macroWord_mergeRename (word : ℕ → Word) (pairs : List (ℕ × ℕ)) (same : ∀ p ∈ pairs, word p.1 = word p.2)
    (e : ℕ) : word (mergeRename pairs e) = word e := by
  rcases mergeRename_mem pairs e with h | ⟨q,hq,eq,h⟩
  · rw [h]
  · rw [h,same q hq,eq]

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The nodes after the move of case B** (for Lemma 14.13): every node of the drawing written by
`tag0WriteB` is a node
of the old drawing renamed by the two identifications. -/
theorem tag0WriteB_nodes_renamed (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ)
    (m : Macro) : ∀ v' ∈ (T.tag0WriteB M hostIn root stem d m).2.2, ∃ v ∈ m.2.2, v' = renameNode
      (mergeRename (stemPairs (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
        (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (stem (M.pair (M.rot (M.degreeTwoBlack d))))) ∘
      mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d)))) v := by
  intro v' hv'
  unfold ReplayTable.tag0WriteB ReplayTable.degreeTwoWriteLeaf Macro.mergeRegion at hv'
  simp only [List.mem_map] at hv'
  obtain ⟨u,hu,rfl⟩ := hv'
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (eraseAll_subset _ _ u hu)
  refine ⟨v,?_,(renameNode_comp _ _ v)⟩
  have := eraseAll_subset _ _ v hv
  simpa [Macro.extendWords] using this

/-- **The move of case B keeps the route typing** (for Lemma 14.13). -/
theorem tag0WriteB_routeTyped (R : RouteTyping) (M : LiveMap) (s s' : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ)
    (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (hs' : s'.1 = T.tag0WriteB M hostIn root stem d s.1) (h : s.RouteTyped T R) : s'.RouteTyped T R := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-⟩ := D
  have hostIn' := hostInWord_of T M s.1 hostIn fringe col W.paths W.hostWord W.hostOutWord
  have wf' := (T.tag0WriteB_value M s.1 hostIn legs physical old root stem fringe W d z one).2
  -- the identified ribbons carry equal words
  have pairsSame : ∀ j ∈ M.blackDarts, ∀ p ∈ stemPairs (hostIn j) (hostName (M.name j)) (stem j),
      macroWord s.1 p.1 = macroWord s.1 p.2 := by
    intro j hj p hp
    simp only [stemPairs,List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' j hj).trans (W.hostWord j hj).symm
    · exact ((W.chains j hj).2 l hl).1.symm
  set ρ := mergeRename (stemPairs (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (stem (M.pair (M.rot (M.degreeTwoBlack d))))) ∘
    mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))) with hρ
  have ρWord : ∀ e, macroWord s.1 (ρ e) = macroWord s.1 e := fun e => by
    rw [hρ,Function.comp_apply,macroWord_mergeRename _ _ (pairsSame _ dxB),
      macroWord_mergeRename _ _ (pairsSame _ dzB)]
  refine routeTyped_of_nodes T R s s' h W.wf [.empty] (by rw [hs']; rfl) fun v' hv' => Or.inl ?_
  rw [hs'] at hv' ⊢
  obtain ⟨v,hv,rfl⟩ := tag0WriteB_nodes_renamed T M hostIn root stem d s.1 v' hv'
  refine ⟨v,hv,rfl,portWords_rename ρ s.1 _ v fun p hp => ?_⟩
  have port : ρ p.1 ∈ (T.tag0WriteB M hostIn root stem d s.1).2.1.map Prod.fst := by
    have := wf'.ports _ hv' (ρ p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [Macro.ribbonNames] using this
  have sub : macroWord (T.tag0WriteB M hostIn root stem d s.1) (ρ p.1) = macroWord s.1 (ρ p.1) := by
    unfold ReplayTable.tag0WriteB ReplayTable.degreeTwoWriteLeaf at port ⊢
    dsimp only at port ⊢
    obtain ⟨he₁,hx₁,hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp port
    obtain ⟨-,hz₁,hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp he₁
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ hx₁ hx₂,Macro.macroWord_mergeRegion _ _ _ _ _ hz₁ hz₂,
      macroWord_extendEmpty _ W.wf]
  rw [sub,ρWord]

/-- **The move of case C keeps the route typing** (for Lemma 14.13): the contractions of the stems of
`x'` and `z` identify ribbons with equal words, and the two swaps give the corner of `x` the names of the corner of
`x'`; every node of the new drawing is a node of the old one renamed, with the same words at its ports. -/
theorem tag0WriteC_routeTyped (R : RouteTyping) (M : LiveMap) (s s' : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ)
    (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (hs' : s'.1 = T.tag0WriteC M hostIn root stem d s.1) (h : s.RouteTyped T R) : s'.RouteTyped T R := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,-,dx'B,-⟩ := D
  have hostIn' := hostInWord_of T M s.1 hostIn fringe col W.paths W.hostWord W.hostOutWord
  have wf' := (T.tag0WriteC_value M s.1 hostIn legs physical old root stem fringe W d z one).2
  have pairsSame : ∀ j ∈ M.blackDarts, ∀ p ∈ stemPairs (hostIn j) (hostName (M.name j)) (stem j),
      macroWord s.1 p.1 = macroWord s.1 p.2 := by
    intro j hj p hp
    simp only [stemPairs,List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' j hj).trans (W.hostWord j hj).symm
    · exact ((W.chains j hj).2 l hl).1.symm
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set σ := (Equiv.swap (legName (M.name dx)) (legName (M.name dx'))).trans
    (Equiv.swap (hostName (M.name dx)) (hostName (M.name dx'))) with hσ
  set m₁ := T.degreeTwoWriteLeaf (s.1.extendWords [.empty]) (M.shore dz) (root dx') (stem dx') (hostIn dx')
    (hostName (M.name dx')) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) with hm₁
  set ρ := mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) ∘
    mergeRename (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')) with hρ
  have eq : T.tag0WriteC M hostIn root stem d s.1 = m₁.rename σ := rfl
  have ρWord : ∀ e, macroWord s.1 (ρ e) = macroWord s.1 e := fun e => by
    rw [hρ,Function.comp_apply,macroWord_mergeRename _ _ (pairsSame _ dzB),
      macroWord_mergeRename _ _ (pairsSame _ dx'B)]
  refine routeTyped_of_nodes T R s s' h W.wf [.empty] (by rw [hs']; rfl) fun v' hv' => Or.inl ?_
  rw [hs',eq] at hv' ⊢
  -- the nodes of the new drawing
  simp only [Macro.rename,List.mem_map] at hv'
  obtain ⟨u,hu,rfl⟩ := hv'
  have hu' := hu
  rw [hm₁] at hu
  unfold ReplayTable.degreeTwoWriteLeaf Macro.mergeRegion at hu
  simp only [List.mem_map] at hu
  obtain ⟨u₁,hu₁,rfl⟩ := hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (eraseAll_subset _ _ u₁ hu₁)
  have hvs : v ∈ s.1.2.2 := by
    have := eraseAll_subset _ _ v hv
    simpa [Macro.extendWords] using this
  rw [renameNode_comp,renameNode_comp]
  refine ⟨v,hvs,rfl,portWords_rename _ s.1 _ v fun p hp => ?_⟩
  -- the word at a renamed port
  have inNew : σ (ρ p.1) ∈ (m₁.rename σ).2.1.map Prod.fst := by
    have := wf'.ports _ (by rw [eq]; exact List.mem_map.mpr ⟨_,hu',rfl⟩) (σ (ρ p.1),p.2) (by
      simp only [renameNode,List.map_map,List.mem_map,Function.comp_def]
      exact ⟨p,hp,rfl⟩)
    rw [eq] at this
    simpa [Macro.ribbonNames] using this
  have in₁ : ρ p.1 ∈ m₁.2.1.map Prod.fst := by
    simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at inNew
    obtain ⟨r,hr,e⟩ := inNew
    rw [← σ.injective e]
    exact List.mem_map_of_mem hr
  have w₁ : macroWord m₁ (ρ p.1) = macroWord s.1 (ρ p.1) := by
    rw [hm₁] at in₁ ⊢
    unfold ReplayTable.degreeTwoWriteLeaf at in₁ ⊢
    obtain ⟨he₁,hx₁,hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp in₁
    obtain ⟨-,hz₁,hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp he₁
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ hx₁ hx₂,Macro.macroWord_mergeRegion _ _ _ _ _ hz₁ hz₂,
      macroWord_extendEmpty _ W.wf]
  show macroWord (m₁.rename σ) ((σ ∘ ρ) p.1) = _
  rw [Function.comp_apply,macroWord_rename σ.injective,w₁,ρWord]

end SymPlGH.Record.Direct
