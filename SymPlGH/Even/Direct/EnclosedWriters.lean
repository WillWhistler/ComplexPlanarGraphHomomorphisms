module

public import SymPlGH.Even.Direct.EnclosedRot
public import SymPlGH.Even.Direct.CircleCutsWriters

/-!
# The number of enclosed strands through the writers that keep the old nodes

Lemma 14.23 (no event copies a strand; a grouping junction is the identity
of a concatenation) and Lemma 14.23.

The number of enclosed strands of a state is the sum of the numbers of its owners
(`length_enclosedStrands_respellState`), and the number of an owner reads only the words at its addresses, which
appended words keep. So a writer changes it only where it writes owner recipes:

* the coupons enclose no strand, so the number is that of the nodes that are not physical
  (`ReplayTable.nodeEnclosedSum_nonPhys`);
* a grouping junction reads every letter at its source or its target, so it encloses no strand
  (`Expr.enclosedCount_junctionRecipe`);
* a writer whose new nodes that are not physical are the old ones renamed and grouping junctions, with words appended
  (`ReplayTable.OldSteps`), keeps the number (`ReplayTable.nodeEnclosedSum_oldSteps`), and so does the writer of the
  black bigon move (`ReplayTable.nodeEnclosedSum_tag1Write`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

namespace Expr

/-- **A grouping junction encloses no strand**: its identities read every letter at its source, its cup every letter at
its target. -/
theorem enclosedCount_junctionRecipe (ws : WordProgram) (e₀ w : ℕ) :
    enclosedCount ws listOne tsrc (junctionRecipe e₀ w) = 0 := by
  unfold enclosedCount
  set r := (respellFrom ws.length 0 (junctionRecipe e₀ w)).2 with hr
  have hshape : ∃ a b c : ℕ, r = .comp (.tensor (.identity a) (.identity b)) (.cup c) := by
    simp only [hr, junctionRecipe, respellFrom]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨a, b, c, hrabc⟩ := hshape
  rw [hrabc, enclosedStarts_eq_nil_of_boundary]
  · rfl
  intro x hx
  rw [positions_comp_append, positions_tensor_append] at hx
  have hid : ∀ {d : ℕ}, x ∈ positions (respellWords ws (junctionRecipe e₀ w).addresses.length) (.identity d) →
      x ∈ posWord (respellWords ws (junctionRecipe e₀ w).addresses.length) d := fun h => by
    simpa [positions, addresses] using h
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨false, Or.inl (by
        simp only [srcEnds, srcPos, List.mem_append, List.mem_map]
        exact Or.inl ⟨x, hid hx, rfl⟩)⟩
    · exact ⟨false, Or.inl (by
        simp only [srcEnds, srcPos, List.mem_append, List.mem_map]
        exact Or.inr ⟨x, hid hx, rfl⟩)⟩
  · have hc : x ∈ posWord (respellWords ws (junctionRecipe e₀ w).addresses.length) c := by
      simpa [positions, addresses] using hx
    refine ⟨true, Or.inr ?_⟩
    simp only [tgtEnds, tgtPos, List.map_append, List.mem_append, List.map_map, List.mem_map]
    exact Or.inl ⟨x, hc, rfl⟩

end Expr

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The enclosed strands are those of the nodes that are not physical**: the physical nodes are coupons. -/
theorem nodeEnclosedSum_nonPhys (ws : WordProgram) (vs : List MacroVertex) :
    nodeEnclosedSum listOne tsrc ws (T.nonPhys vs) = nodeEnclosedSum listOne tsrc ws vs :=
  nodeEnclosedSum_filter listOne tsrc ws _ (fun v recipe hr => by simp [ReplayTable.physNode, hr]) vs

/-- **A writer with old steps keeps the number of enclosed strands** (Section 14): its nodes that are not physical are
those of the drawing renamed, with the same recipes on the same words, and grouping junctions, which enclose no
strand. -/
theorem nodeEnclosedSum_oldSteps {ws₀ : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro}
    (h : T.OldSteps ws₀ e₀ σ m m') (hwf : ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    nodeEnclosedSum listOne tsrc m'.1 m'.2.2 = nodeEnclosedSum listOne tsrc m.1 m.2.2 := by
  obtain ⟨⟨J, hJ, hJo⟩, more, hm, -⟩ := h
  have hJ0 : nodeEnclosedSum listOne tsrc m'.1 J = 0 := by
    unfold nodeEnclosedSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w, hw, -, -⟩ := hJo v hv
    simp only [nodeEnclosedCount, hw]
    exact Expr.enclosedCount_junctionRecipe listOne tsrc _ e₀ w
  rw [← T.nodeEnclosedSum_nonPhys listOne tsrc m'.1 m'.2.2, hJ, nodeEnclosedSum_append_nodes, hJ0, Nat.add_zero,
    nodeEnclosedSum_renameNode, hm,
    nodeEnclosedSum_append listOne tsrc more (vs := T.nonPhys m.2.2) fun v hv => hwf v (List.mem_filter.mp hv).1,
    T.nodeEnclosedSum_nonPhys]

/-- **The writer of the black bigon move keeps the number of enclosed strands** (Section 14): its nodes that
are not physical are the old nodes and grouping junctions on the extended program. -/
theorem nodeEnclosedSum_tag1Write {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) {b : ℕ}
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (hwf : ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    nodeEnclosedSum listOne tsrc (T.tag1Write M hostIn legs root stem fringe d b m).1
        (T.tag1Write M hostIn legs root stem fringe d b m).2.2 = nodeEnclosedSum listOne tsrc m.1 m.2.2 := by
  obtain ⟨J, hperm, hJ⟩ := T.tag1Write_oldNodes M m hostIn legs physical old root stem fringe W d bb b hb oldNP oldPorts
  obtain ⟨more, hmore⟩ := T.progExtends_tag1Write M hostIn legs root stem fringe d b m
  have pm := T.nonPhys_written W oldNP
  have hold : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length :=
    fun v hv => hwf v (List.mem_filter.mp (pm.symm.subset hv)).1
  have hJ0 : nodeEnclosedSum listOne tsrc (T.tag1Write M hostIn legs root stem fringe d b m).1 J = 0 := by
    unfold nodeEnclosedSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w, hw⟩ := hJ v hv
    simp only [nodeEnclosedCount, hw]
    exact Expr.enclosedCount_junctionRecipe listOne tsrc _ _ w
  rw [← T.nodeEnclosedSum_nonPhys listOne tsrc _ (T.tag1Write M hostIn legs root stem fringe d b m).2.2,
    nodeEnclosedSum_perm listOne tsrc _ hperm, nodeEnclosedSum_append_nodes, hJ0, Nat.add_zero, hmore,
    nodeEnclosedSum_append listOne tsrc more hold, ← nodeEnclosedSum_perm listOne tsrc _ pm,
    T.nodeEnclosedSum_nonPhys]

end ReplayTable

end SymPlGH.Record.Direct
