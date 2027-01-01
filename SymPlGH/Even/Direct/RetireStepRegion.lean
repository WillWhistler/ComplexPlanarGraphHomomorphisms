module

public import SymPlGH.Even.Direct.StripLabels
public import SymPlGH.Even.Direct.RetireState
public import SymPlGH.Even.Direct.RetireAll
public import SymPlGH.Even.Direct.Bigon.BigonPrepareNodes

/-!
# The retirement as a step in region form

Lemmas 14.22, 14.23 and 14.34 (the island is replaced by the owner `J_M` fed
by the vacuum `ω_N`). The retirement of a pure closed root tree (`ReplayTable.retireState`)
replaces the nodes of the tree by its owner, removes the inner ribbons of the tree and appends the words of the owner;
it keeps the record and the strand starts. So it is a step in region form without events and without fresh ribbons
(`ReplayTable.retireState_regionStep`): the inner ribbons are read twice by the nodes of the tree
(`RootTree.count_inner`), so by no other node, and every other port of the tree is a contour port, a port of the owner
(`RootTree.ports_of_nodes`). It keeps the equal replays of the strips (`ReplayTable.retireState_stripLabels`).

The deletion of a detached COPY node without legs (`ReplayTable.deleteBareState`) keeps a well formed drawing
(`Macro.wellFormed_erase_bare`), is a step in region form without new nodes (`ReplayTable.deleteBare_regionStep`), and
keeps the joins, the labelled old letters, the node starts and the equal replays of the strips
(`ReplayTable.deleteBare_labels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The inner ribbons of a root tree are read twice by its nodes.** -/
theorem RootTree.count_inner {t : RootTree} {word : ℕ → Word} (good : t.Good T word) {e : ℕ} (he : e ∈ t.inner) :
    (portList (t.nodes T)).count e = 2 := by
  rw [(RootTree.portList_nodes_perm good).count_eq, List.count_append, List.count_append,
    List.count_eq_one_of_mem good.inner_nodup he, List.count_eq_zero.mpr (RootTree.inner_not_port good e he)]

/-- **The retirement of a root tree is a step in region form** (Section 14): without events and
fresh ribbons, the nodes of
the tree replaced by its owner, its inner ribbons removed, the words of the owner appended. -/
theorem ReplayTable.retireState_regionStep (lab : IslandShape → ℕ) {s : MacroState} {t : RootTree}
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1))
    (sub : (t.nodes T).Subperm s.1.2.2) (N chartL ω ℓ : ℕ) :
    RegionStep s (T.retireState lab s t N chartL ω ℓ) [] (islandProgramE s.1.address s.1.1.length N ℓ t)
      (t.nodes T) [t.owner T lab s.1 N chartL ω ℓ] t.inner [] where
  drawing := rfl
  strands := rfl
  wiring := (List.append_nil _).symm
  record := by rw [List.append_nil]; exact rec
  once := by simp [WritesOnce]
  wf := wf
  wf' := RootTree.retire_wellFormed wf good sub N chartL ω ℓ
  nodes := fun _ hv => sub.subset hv
  outside := fun v hvs hvR q hq hqI =>
    eraseAll_away s.1 wf _ sub q.1 (RootTree.count_inner T good hqI) v (mem_eraseAll_keep _ _ hvs hvR)
      (List.mem_map_of_mem hq)
  outputs := fun _ hev => absurd hev List.not_mem_nil
  inputs := fun _ hev => absurd hev List.not_mem_nil
  ports := fun v hv q hq hqI =>
    ⟨_, List.mem_singleton_self _, RootTree.ports_of_nodes good q (List.mem_flatMap.mpr ⟨v, hv, hq⟩) hqI⟩
  new := fun _ hr => absurd hr List.not_mem_nil

/-- **The retirement keeps the equal replays of the strips**: its only new node is the owner, no strip. -/
theorem ReplayTable.retireState_stripLabels (lab : IslandShape → ℕ) {s : MacroState} {t : RootTree}
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1))
    (sub : (t.nodes T).Subperm s.1.2.2) (N chartL ω ℓ : ℕ) (hs : StripLabels T s) :
    StripLabels T (T.retireState lab s t N chartL ω ℓ) :=
  (T.retireState_regionStep lab rec wf good sub N chartL ω ℓ).stripLabels hs
    fun v hv _ sh legIn yIn yOut legOut hvs => by
      obtain rfl := List.mem_singleton.mp hv
      simp [RootTree.owner, stripNode] at hvs

/-- **Deleting a node without ports keeps a well formed drawing.** -/
theorem Macro.wellFormed_erase_bare (m : Macro) (wf : m.WellFormed) {v : MacroVertex} (hv : v ∈ m.2.2)
    (hp : v.2 = []) : Macro.WellFormed (m.1, (m.2.1, m.2.2.erase v)) where
  names := wf.names
  ports := fun u hu q hq => wf.ports u (List.mem_of_mem_erase hu) q hq
  twice := fun e he => by
    have hperm := (List.perm_cons_erase hv).flatMap_right fun u : MacroVertex => u.2.map Prod.fst
    have h := wf.twice e he
    rw [hperm.count_eq, List.flatMap_cons, hp, List.map_nil, List.nil_append] at h
    exact h
  addresses := wf.addresses
  recipes := fun u hu recipe hr => wf.recipes u (List.mem_of_mem_erase hu) recipe hr

/-- The test of a node against a COPY node without legs is equality. -/
theorem beq_copyNode (L : PhysicalLabels) (x : MacroVertex) : (x == copyNode L []) = decide (x = copyNode L []) := by
  obtain ⟨a, ps⟩ := x
  cases a with
  | inl n =>
      cases ps with
      | nil =>
          show (n == L.copy && ([] : List (ℕ × Bool)) == []) = decide ((Sum.inl n, []) = copyNode L [])
          rw [Bool.eq_iff_iff]
          simp [copyNode]
      | cons p ps => simp [copyNode]
  | inr e => simp [copyNode]

/-- Erasing a COPY node without legs is erasing it as a region. -/
theorem erase_copyNode (L : PhysicalLabels) :
    ∀ l : List MacroVertex, l.erase (copyNode L []) = eraseAll l [copyNode L []]
  | [] => rfl
  | x :: xs => by
      have ih := erase_copyNode L xs
      simp only [eraseAll] at ih ⊢
      simp only [List.erase_cons]
      rw [beq_copyNode, ih]
      by_cases h : x = copyNode L [] <;> simp [h]

/-- **The deletion of a bare COPY node is a step in region form** (Lemma 14.22: a bare zero-leg root): no events, no new
node, no ribbon removed. -/
theorem ReplayTable.deleteBare_regionStep {s : MacroState} (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed)
    (hin : copyNode T.L [] ∈ s.1.2.2) :
    RegionStep s (T.deleteBareState s) [] [] [copyNode T.L []] [] [] [] where
  drawing := by
    simp only [ReplayTable.deleteBareState, MacroState.withSubdrawing, Macro.replaceRegion, Macro.extendWords,
      List.append_nil, List.not_mem_nil, not_false_eq_true, decide_true, List.filter_true, erase_copyNode]
  strands := rfl
  wiring := (List.append_nil _).symm
  record := by rw [List.append_nil]; exact rec
  once := by simp [WritesOnce]
  wf := wf
  wf' := Macro.wellFormed_erase_bare s.1 wf hin rfl
  nodes := fun v hv => by rw [List.mem_singleton.mp hv]; exact hin
  outside := fun _ _ _ _ _ h => absurd h List.not_mem_nil
  outputs := fun _ hev => absurd hev List.not_mem_nil
  inputs := fun _ hev => absurd hev List.not_mem_nil
  ports := fun v hv q hq => by
    rw [List.mem_singleton.mp hv] at hq
    simp [copyNode] at hq
  new := fun _ hr => absurd hr List.not_mem_nil

/-- **The deletion of a bare COPY node keeps the labels** (Section 14): it joins what it joined, the labelled old
letters come from the drawing, the node starts continue, and the strips keep equal replays. -/
theorem ReplayTable.deleteBare_labels (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {s : MacroState}
    (rec : WiringWellFormed s.wiring) (wf : s.1.WellFormed) (hin : copyNode T.L [] ∈ s.1.2.2) :
    LocalJoins T listOne tsrc s (T.deleteBareState s) [] [copyNode T.L []] [] [] ∧
      OriginsInDrawing T s (T.deleteBareState s) [] ∧ NewNodeStarts T listOne tsrc s (T.deleteBareState s) ∧
      (StripLabels T s → StripLabels T (T.deleteBareState s)) := by
  have h := T.deleteBare_regionStep rec wf hin
  obtain ⟨j, o, n⟩ := h.no_old T listOne tsrc (fun _ hv => absurd hv List.not_mem_nil)
    (fun _ he => absurd he List.not_mem_nil)
  exact ⟨j, o, n, fun hs => h.stripLabels hs fun _ hv => absurd hv List.not_mem_nil⟩

end SymPlGH.Record.Direct
