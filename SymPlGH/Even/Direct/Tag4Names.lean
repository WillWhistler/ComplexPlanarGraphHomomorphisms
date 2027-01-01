module

public import SymPlGH.Even.Direct.Tag4StateCounts
public import SymPlGH.Even.Direct.Tag3.Tag3NamesRun
public import SymPlGH.Even.Direct.Tag0Numbers

/-!
# The names of the move of a white petal

Lemmas 14.11 and 14.23 (the count). The move of a white leaf
petal whose hub has degree at least four names its new ribbons and the auxiliary wires of its events in the slots of the
steps `0` to `6` of the sweep, below a bound linear in the passed leaves, the other hub legs and the stems of `pair d`
and `face (rot d)` (`ReplayTable.tag4SlotBound`): the passed old ribbons at the step `0` from the slot `3`, the clearing
of the stem of `face (rot d)` at the step `2`, the bundle of the loop at the step `4`, the fold at the steps `5` and
`6`, the auxiliary wires of the pass at the step `1`. So its drawing and its record have their names below the names
of the state and the largest such slot (`ReplayTable.names_tag4Write_le`, `ReplayTable.names_tag4Events_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The bound of the slots of the move of a white petal**: ten, four times the weights of the passed leaves, twice
the other hub legs and twice the stems of `face (rot d)` and `pair d`. -/
def tag4SlotBound (M : LiveMap) (legs : ℕ → List ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d : ℕ) : ℕ :=
  10 + 4 * ((fringe (M.pair d) ++ fringe (M.rot d)).map fun f => f.links.length + 2).sum +
    2 * (legs (M.vertex (M.face (M.rot d)))).length + 2 * (stem (M.face (M.rot d))).length +
      2 * (stem (M.pair d)).length

section Names

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ) {X : ℕ}

/-- The passed old ribbons are renamed in the slots of the step `0` below the bound. -/
theorem tag4Rename_le
    (hs : ∀ k ≤ 6, ∀ j ≤ tag4SlotBound M legs stem fringe d, sweepName base k j ≤ X) :
    ∀ e ∈ (fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld, tag4Rename M fringe d base e ≤ X := by
  intro e he
  unfold tag4Rename tag4Olds oldIndex
  rw [ite_eq_left he]
  have h₁ := List.idxOf_lt_length_of_mem he
  have h₂ := length_flatMap_leafOld (fringe (M.pair d) ++ fringe (M.rot d))
  have h₃ := sum_double_le (fringe (M.pair d) ++ fringe (M.rot d))
  refine hs 0 (by omega) _ ?_
  unfold tag4SlotBound
  omega

/-- **The ribbons of the swept front** are named below the names of the state and the slots of the move. -/
theorem names_tag4WriteSwept_le (m : Macro) (hm : NamesLe X m) (hhA : hostName (M.name (M.pair d)) ≤ X)
    (hρ : hostIn (M.rot d) ≤ X ∧ ∀ l ∈ stem (M.rot d), l.1 ≤ X)
    (hfa : ∀ f ∈ fringe (M.pair d), LeafNamesLe X f) (hfv : ∀ f ∈ fringe (M.rot d), LeafNamesLe X f)
    (hleaf : (tag4Leaves M hostIn stem fringe d).flatMap leafOld =
      (fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld)
    (hs : ∀ k ≤ 6, ∀ j ≤ tag4SlotBound M legs stem fringe d, sweepName base k j ≤ X) :
    NamesLe X (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  have h10 : 10 ≤ tag4SlotBound M legs stem fringe d := by unfold tag4SlotBound; omega
  have hmerge : NamesLe X (((T.permCopy (m.extendWords [.empty]) (legs (M.vertex (M.face (M.rot d))))
      (root (M.face (M.rot d)) :: (rotateAt (root (M.face (M.rot d)))
        (legs (M.vertex (M.face (M.rot d))))).tail)).mergeRegion
      (T.stemRegion (!M.shore (M.pair d)) (root (M.rot d)) (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
        (stem (M.rot d)))
      (linkLegs (root (M.rot d)) (stem (M.rot d)))
      (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))) :=
    names_mergeRegion_le (T.names_permCopy_le (names_extendWords_le hm))
  have hpairs : ∀ p ∈ stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)), p.1 ≤ X := by
    intro p hp
    simp only [stemPairs, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨l, hl, rfl⟩
    · exact hρ.1
    · exact hρ.2 l hl
  have hfs : ∀ f ∈ tag4Leaves M hostIn stem fringe d, LeafNamesLe X f := by
    intro f hf
    unfold tag4Leaves at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hfa f hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
      exact renameAll_leafNamesLe (hfv f' hf') fun e he => mergeRename_le hpairs he
  have hσ : ∀ e ∈ (tag4Leaves M hostIn stem fringe d).flatMap leafOld, tag4Rename M fringe d base e ≤ X := by
    rw [hleaf]
    exact tag4Rename_le M legs stem fringe d base hs
  have hOb : 2 * ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail).length ≤
      tag4SlotBound M legs stem fringe d := by
    have : ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail).length ≤
        (legs (M.vertex (M.face (M.rot d)))).length := by
      rw [List.length_tail, rotateAt, List.length_rotate]
      omega
    unfold tag4SlotBound
    omega
  have hts := clearChain_le (base := base) (K := 2) (hs 2 (by omega)) hOb
  unfold tag4WriteSwept tag4WriteFront petalFront petalConnect
  dsimp only
  split_ifs
  · exact names_replaceRegion_le hmerge (by simp)
  · refine names_replaceRegion_le (T.names_clearOpt_le (T.names_passOpt_le hmerge hσ (hs 0 (by omega) 0 (by omega))
      (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega)) hhA hfs) (hs 2 (by omega) 0 (by omega))
      (chainOut_le (hs 2 (by omega) 0 (by omega)) hts) hts) (by simp)

/-- **The ribbons of the bundled front** are named below the names of the state and the slots of the move. -/
theorem names_tag4WriteLoop_le (m : Macro) (hF : NamesLe X (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
    (hs : ∀ k ≤ 6, ∀ j ≤ tag4SlotBound M legs stem fringe d, sweepName base k j ≤ X) :
    NamesLe X (T.tag4WriteLoop M hostIn legs root stem fringe d base m) := by
  have h10 : 10 ≤ tag4SlotBound M legs stem fringe d := by unfold tag4SlotBound; omega
  exact T.names_bundleChainStep_le hF (hs 4 (by omega) 0 (by omega)) (hs 4 (by omega) 1 (by omega))

/-- **The ribbons of the folded drawing** are named below the names of the state and the slots of the move. -/
theorem names_tag4Folded_le (X' : T.FoldedExtraction) (m : Macro) (ω : ℕ)
    (hL : NamesLe X (T.tag4WriteLoop M hostIn legs root stem fringe d base m))
    (hs : ∀ k ≤ 6, ∀ j ≤ tag4SlotBound M legs stem fringe d, sweepName base k j ≤ X) :
    NamesLe X (T.tag4Folded X' M hostIn legs root stem fringe d base m ω) := by
  have h10 : 10 ≤ tag4SlotBound M legs stem fringe d := by unfold tag4SlotBound; omega
  have hW : NamesLe X (X'.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1, false)]) := names_replaceRegion_le (names_extendWords_le hL) (by simp)
  have hG : NamesLe X (T.tag4Gathered X' M hostIn legs root stem fringe d base m ω) := by
    unfold tag4Gathered FoldedExtraction.gatherWrite
    split
    · unfold unglueWriteFirst
      exact names_replaceRegion_le (names_extendWords_le hW) (by simpa using hs 6 (by omega) 0 (by omega))
    · unfold unglueWriteLast
      exact names_replaceRegion_le (names_extendWords_le hW) (by simpa using hs 6 (by omega) 0 (by omega))
  have h60 := hs 6 (by omega) 0 (by omega)
  have h50 := hs 5 (by omega) 0 (by omega)
  unfold tag4Folded tag4WriteFold petalFold petalFoldRaw
  refine names_rename_le (names_replaceRegion_le hG ?_) fun e he => ?_
  · simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact h50
    · exact hs 5 (by omega) 1 (by omega)
    · exact hs 5 (by omega) 2 (by omega)
  · rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- **The ribbons after the clear** are named below the names of the state and the slots of the move, when the
internal ribbons of the interior are. -/
theorem names_tag4WriteClear_le (m : Macro) (IO : List ℕ) (O : List MacroVertex)
    (hL : NamesLe X (T.tag4WriteLoop M hostIn legs root stem fringe d base m)) (hIO : ∀ e ∈ IO, e ≤ X) :
    NamesLe X (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m) := by
  unfold tag4WriteClear petalClear
  refine names_replaceRegion_le hL fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hIO e he

/-- The passed leaves have their names below `X` when the fringe leaves of `pair d` and of the corner of the leaf and
the merged ribbons of the stem of the leaf have. -/
theorem tag4Leaves_namesLe (hρ : hostIn (M.rot d) ≤ X ∧ ∀ l ∈ stem (M.rot d), l.1 ≤ X)
    (hfa : ∀ f ∈ fringe (M.pair d), LeafNamesLe X f) (hfv : ∀ f ∈ fringe (M.rot d), LeafNamesLe X f) :
    ∀ f ∈ tag4Leaves M hostIn stem fringe d, LeafNamesLe X f := by
  have hpairs : ∀ p ∈ stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)), p.1 ≤ X := by
    intro p hp
    simp only [stemPairs, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨l, hl, rfl⟩
    · exact hρ.1
    · exact hρ.2 l hl
  intro f hf
  unfold tag4Leaves at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hfa f hf
  · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
    exact renameAll_leafNamesLe (hfv f' hf') fun e he => mergeRename_le hpairs he

/-- The names of the continuations of born wires are the born wires. -/
theorem mem_recordNames_bornEvents' {B : List (ℕ × Word)} {e : ℕ} (he : e ∈ recordNames (bornEvents B)) :
    ∃ p ∈ B, e = p.1 := by
  simp only [recordNames, bornEvents, List.flatMap_map, List.mem_flatMap, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, or_self] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact ⟨p, hp, rfl⟩

/-- **The names of the events of the move of a white petal** are below the names of the state and the slots of the
move. -/
theorem names_tag4Events_le (m : Macro) (hρ : hostIn (M.rot d) ≤ X ∧ ∀ l ∈ stem (M.rot d), l.1 ≤ X)
    (hfa : ∀ f ∈ fringe (M.pair d), LeafNamesLe X f) (hfv : ∀ f ∈ fringe (M.rot d), LeafNamesLe X f)
    (hleaf : (tag4Leaves M hostIn stem fringe d).flatMap leafOld =
      (fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld)
    (hla : ∀ l ∈ stem (M.pair d), l.1 ≤ X ∧ l.2.1 ≤ X) (hlb : ∀ l ∈ stem (M.face (M.rot d)), l.1 ≤ X ∧ l.2.1 ≤ X)
    (hs : ∀ k ≤ 6, ∀ j ≤ tag4SlotBound M legs stem fringe d, sweepName base k j ≤ X) :
    ∀ e ∈ recordNames (T.tag4Events M hostIn legs root stem fringe d base m), e ≤ X := by
  have h10 : 10 ≤ tag4SlotBound M legs stem fringe d := by unfold tag4SlotBound; omega
  have hfs := tag4Leaves_namesLe M hostIn stem fringe d hρ hfa hfv
  have hW : ((tag4Leaves M hostIn stem fringe d).map fun f => 2 * f.links.length + 1).sum ≤
      2 * ((fringe (M.pair d) ++ fringe (M.rot d)).map fun f => f.links.length + 2).sum := by
    have e := sum_map_renameAll (fun x => 2 * x + 1)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))) (fringe (M.rot d))
    have h₃ := sum_double_le (fringe (M.pair d) ++ fringe (M.rot d))
    unfold tag4Leaves
    rw [List.map_append, List.sum_append]
    rw [List.map_append, List.sum_append] at h₃
    omega
  have hOb : ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail).length ≤
      (legs (M.vertex (M.face (M.rot d)))).length := by
    rw [List.length_tail, rotateAt, List.length_rotate]
    omega
  have hLL : (tag4LoopLinks M hostIn legs root stem fringe d base).length ≤ (stem (M.pair d)).length + 2 := by
    unfold tag4LoopLinks petalLoopLinks
    rw [List.length_append]
    have := length_passLinks_le (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (sweepName base 0 0)
      (sweepName base 0 1) (sweepName base 0 2)
    split_ifs <;> simp <;> omega
  have hts := clearChain_le (base := base) (K := 2) (os := (rotateAt (root (M.face (M.rot d)))
    (legs (M.vertex (M.face (M.rot d))))).tail) (hs 2 (by omega)) (by unfold tag4SlotBound; omega)
  have hloop : ∀ l ∈ tag4LoopLinks M hostIn legs root stem fringe d base, l.1 ≤ X ∧ l.2.1 ≤ X := by
    intro l hl
    unfold tag4LoopLinks petalLoopLinks passLinks at hl
    simp only [List.mem_append] at hl
    rcases hl with hl | hl
    · split_ifs at hl with h
      · simp at hl
      · rw [List.mem_singleton] at hl
        subst hl
        refine ⟨hs 2 (by omega) 0 (by omega), ?_⟩
        show ((tag4Chain M legs root d base).map (·.2.2)).headD (sweepName base 2 0) ≤ X
        cases hc : tag4Chain M legs root d base with
        | nil => exact hs 2 (by omega) 0 (by omega)
        | cons t ts =>
          have := (hts t (by unfold tag4Chain at hc; rw [hc]; exact List.mem_cons_self)).2
          simpa using this
    · split_ifs at hl with h
      · exact hla l hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact hla l hl
        · rw [List.mem_singleton] at hl
          subst hl
          exact ⟨hs 0 (by omega) 1 (by omega), hs 0 (by omega) 2 (by omega)⟩
  unfold tag4Events
  split_ifs with hb hf
  · exact names_le_nil
  · refine names_le_append (names_le_append names_le_nil ?_) ?_
    · exact clearStepEvents_names_le _ _ _ _ _ hlb fun j hj => hs 2 (by omega) j (by unfold tag4SlotBound; omega)
    · exact clearEvents_names_le _ _ _ _ _ _ (hs 4 (by omega) 0 (by omega)) (hs 4 (by omega) 1 (by omega)) hloop
        (fun j hj => hs 4 (by omega) (2 + j) (by unfold tag4SlotBound; omega)) (fun x hx => by
          simp [chainMiddles] at hx)
  · refine names_le_append (names_le_append ?_ ?_) ?_
    · refine passEvents_names_le _ _ _ _ _ _ (hs 0 (by omega) 1 (by omega)) (hs 0 (by omega) 2 (by omega))
        (fun e he => ⟨?_, ?_⟩) (fun j hj => hs 1 (by omega) (3 + j) ?_)
      · obtain ⟨f, hf', he'⟩ := List.mem_flatMap.mp he
        exact leafOld_le (hfs f hf') e he'
      · rw [hleaf] at he
        exact tag4Rename_le M legs stem fringe d base hs e he
      · rw [length_pathCrossings] at hj
        unfold tag4SlotBound
        omega
    · exact clearStepEvents_names_le _ _ _ _ _ hlb fun j hj => hs 2 (by omega) j (by unfold tag4SlotBound; omega)
    · exact clearEvents_names_le _ _ _ _ _ _ (hs 4 (by omega) 0 (by omega)) (hs 4 (by omega) 1 (by omega)) hloop
        (fun j hj => hs 4 (by omega) (2 + j) (by unfold tag4SlotBound; omega)) (fun x hx => by
          simp [chainMiddles] at hx)

end Names

/-- **The name bound after the move of a white petal** (Lemmas 14.11 and 14.23): below the fresh
base of the state and three
times the square of the slots of the move, when the internal ribbons of the interior at a clear are ribbons of the
bundled front. -/
theorem tag4State_nameBound (X' : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (hIO : ¬Tag4Bare M stem fringe d → T.tag4Factor X' M hostIn legs root stem fringe d s.freshBase s.1 = none →
      ∀ e ∈ T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1,
        e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.1.map Prod.fst) :
    (T.tag4State X' M hostIn legs root stem fringe d s).nameBound ≤
      s.freshBase + 3 * (6 + tag4SlotBound M legs stem fringe d + 1) ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = s.freshBase + 3 * (6 + tag4SlotBound M legs stem fringe d + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hs : ∀ k ≤ 6, ∀ j ≤ tag4SlotBound M legs stem fringe d, sweepName s.freshBase k j ≤ X := fun k hk j hj => by
    have h₁ := sweepName_le s.freshBase k j
    have h₂ : (k + j + 1) ^ 2 ≤ (6 + tag4SlotBound M legs stem fringe d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hNB : s.nameBound ≤ X := by
    have : s.freshBase = 3 * (s.nameBound + 1) + 2 := rfl
    omega
  have hm : NamesLe X s.1 := fun e he => (mem_le_foldr_max (List.mem_append_left _ he)).trans hNB
  have NB : NamesBelow M X ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  obtain ⟨alt, dvlt, blt, ab, dvb, bb, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts W.coloured W.shored
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt, bb⟩
  have hρ : hostIn (M.rot d) ≤ X ∧ ∀ l ∈ stem (M.rot d), l.1 ≤ X :=
    ⟨NB.hostIn _ vB, fun l hl => (NB.stem _ vB l hl).1⟩
  have hfa : ∀ f ∈ fringe (M.pair d), LeafNamesLe X f := fun f hf => NB.fringe _ aB f hf
  have hfv : ∀ f ∈ fringe (M.rot d), LeafNamesLe X f := fun f hf => NB.fringe _ vB f hf
  have hla : ∀ l ∈ stem (M.pair d), l.1 ≤ X ∧ l.2.1 ≤ X :=
    fun l hl => ⟨(NB.stem _ aB l hl).1, (NB.stem _ aB l hl).2.1⟩
  have hlb : ∀ l ∈ stem (M.face (M.rot d)), l.1 ≤ X ∧ l.2.1 ≤ X :=
    fun l hl => ⟨(NB.stem _ bB l hl).1, (NB.stem _ bB l hl).2.1⟩
  have hleaf := tag4Leaves_leafOld W w hub
  have hF := T.names_tag4WriteSwept_le M hostIn legs root stem fringe d s.freshBase s.1 hm (NB.names _ aB).2 hρ hfa
    hfv hleaf hs
  have hL := T.names_tag4WriteLoop_le M hostIn legs root stem fringe d s.freshBase s.1 hF hs
  have hold : ∀ e ∈ recordNames s.wiring, e ≤ X :=
    fun e he' => (mem_le_foldr_max (List.mem_append_right _ he')).trans hNB
  have hE := T.names_tag4Events_le M hostIn legs root stem fringe d s.freshBase s.1 hρ hfa hfv hleaf hla hlb hs
  have h10 : 10 ≤ tag4SlotBound M legs stem fringe d := by unfold tag4SlotBound; omega
  have hB : ∀ e ∈ recordNames (bornEvents (T.tag4Born X' M hostIn legs root stem fringe d s.freshBase s.1)),
      e ≤ X := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_recordNames_bornEvents' he
    unfold tag4Born at hp
    split_ifs at hp
    · simp at hp
    · split at hp
      · rw [List.mem_singleton] at hp
        subst hp
        exact hs 6 (by omega) 0 (by omega)
      · simp at hp
  unfold tag4State MacroState.afterBorn
  refine nameBound_le_of ?_ (names_le_append (names_le_append hold hE) hB)
  show NamesLe X (T.tag4Write X' M hostIn legs root stem fringe d s.freshBase s.1)
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Write_bare X' M hostIn legs root stem fringe d s.freshBase s.1 hb]
    exact hF
  · cases hf : T.tag4Factor X' M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      rw [T.tag4Write_clear X' M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
      exact T.names_tag4WriteClear_le M hostIn legs root stem fringe d s.freshBase s.1 _ _ hL
        fun e he => hL e (hIO hb hf e he)
    | some ω =>
      rw [T.tag4Write_folded X' M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
      exact T.names_tag4Folded_le M hostIn legs root stem fringe d s.freshBase X' s.1 ω hL hs

end ReplayTable

end SymPlGH.Record.Direct
