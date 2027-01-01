module

public import SymPlGH.Even.Direct.Tag4Names
public import SymPlGH.Even.Direct.Tag1WhiteLegs

/-!
# The ribbons after the move of a white petal

Lemmas 14.11 and 14.23 (the count). Every ribbon the
move of a white leaf petal writes has a name with a property `P` when the ribbons of the state, the names of its written
data at the darts of the petal and the slots of the sweep have it (`ReplayTable.names_tag4Write_in`). The slots of the
sweep are `2 (mod 3)` and the names of the written data are ribbons of the state, so every ribbon after the move is a
ribbon of the state or `2 (mod 3)` (`ReplayTable.tag4State_ribbons`), and no ribbon after the move carries the leg name
of a white dart of the live map after the cut (`ReplayTable.tag4State_whiteLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A leaf renamed by a renaming that keeps the property `P` keeps its names in `P`. -/
theorem renameAll_leafNamesIn {P : ℕ → Prop} {ρ : ℕ → ℕ} {f : FringeLeaf} (hf : LeafNamesIn P f)
    (hρ : ∀ e, P e → P (ρ e)) : LeafNamesIn P (f.renameAll ρ) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf
  refine ⟨hρ _ h₁, hρ _ h₂, hρ _ h₃, hρ _ h₄, fun l hl => ?_⟩
  simp only [FringeLeaf.renameAll, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact ⟨hρ _ (h₅ l' hl').1, hρ _ (h₅ l' hl').2.1, hρ _ (h₅ l' hl').2.2⟩

/-- The merge of ribbons keeps the property `P` of a name when the ribbons it merges into have it. -/
theorem mergeRename_in {P : ℕ → Prop} {pairs : List (ℕ × ℕ)} (hp : ∀ p ∈ pairs, P p.1) {e : ℕ} (he : P e) :
    P (mergeRename pairs e) := by
  rcases mergeRename_mem pairs e with h | ⟨p, hp', -, h⟩
  · rw [h]
    exact he
  · rw [h]
    exact hp p hp'

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Ribbons

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d base : ℕ) {P : ℕ → Prop}

/-- **The ribbons of the swept front** have the property `P` when the ribbons of the drawing, the names of the written
data at the darts of the petal and the slots of the sweep have it. -/
theorem names_tag4WriteSwept_in (m : Macro) (hm : NamesIn P m) (hhA : P (hostName (M.name (M.pair d))))
    (hρ : P (hostIn (M.rot d)) ∧ ∀ l ∈ stem (M.rot d), P l.1)
    (hfa : ∀ f ∈ fringe (M.pair d), LeafNamesIn P f) (hfv : ∀ f ∈ fringe (M.rot d), LeafNamesIn P f)
    (hs : ∀ k j, P (sweepName base k j)) :
    NamesIn P (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  have hmerge : NamesIn P (((T.permCopy (m.extendWords [.empty]) (legs (M.vertex (M.face (M.rot d))))
      (root (M.face (M.rot d)) :: (rotateAt (root (M.face (M.rot d)))
        (legs (M.vertex (M.face (M.rot d))))).tail)).mergeRegion
      (T.stemRegion (!M.shore (M.pair d)) (root (M.rot d)) (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
        (stem (M.rot d)))
      (linkLegs (root (M.rot d)) (stem (M.rot d)))
      (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))) :=
    names_mergeRegion_in (T.names_permCopy_in (names_extendWords_in hm))
  have hpairs : ∀ p ∈ stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)), P p.1 := by
    intro p hp
    simp only [stemPairs, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨l, hl, rfl⟩
    · exact hρ.1
    · exact hρ.2 l hl
  have hfs : ∀ f ∈ tag4Leaves M hostIn stem fringe d, LeafNamesIn P f := by
    intro f hf
    unfold tag4Leaves at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hfa f hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
      exact renameAll_leafNamesIn (hfv f' hf') fun e he => mergeRename_in hpairs he
  have hσ : ∀ e ∈ (tag4Leaves M hostIn stem fringe d).flatMap leafOld, P (tag4Rename M fringe d base e) :=
    fun e _ => hs 0 _
  have hts := clearChain_in (base := base) (K := 2) (P := P)
    (os := (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail) (fun j _ => hs 2 j)
    le_rfl
  unfold tag4WriteSwept tag4WriteFront petalFront petalConnect
  dsimp only
  split_ifs
  · exact names_replaceRegion_in hmerge (by simp)
  · exact names_replaceRegion_in (T.names_clearOpt_in (T.names_passOpt_in hmerge hσ (hs 0 0) (hs 0 1) (hs 0 2) hhA
      hfs) (hs 2 0) (chainOut_in (hs 2 0) hts) hts) (by simp)

/-- **The ribbons of the move of a white petal** have the property `P` when the ribbons of the drawing, the names of
the written data at the darts of the petal and the slots of the sweep have it, and at a clear the internal ribbons of
the interior are ribbons of the bundled front. -/
theorem names_tag4Write_in (X' : T.FoldedExtraction) (m : Macro) (hm : NamesIn P m)
    (hhA : P (hostName (M.name (M.pair d)))) (hρ : P (hostIn (M.rot d)) ∧ ∀ l ∈ stem (M.rot d), P l.1)
    (hfa : ∀ f ∈ fringe (M.pair d), LeafNamesIn P f) (hfv : ∀ f ∈ fringe (M.rot d), LeafNamesIn P f)
    (hs : ∀ k j, P (sweepName base k j))
    (hIO : ¬Tag4Bare M stem fringe d → T.tag4Factor X' M hostIn legs root stem fringe d base m = none →
      ∀ e ∈ T.tag4IO M hostIn legs root stem fringe d base m,
        e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst) :
    NamesIn P (T.tag4Write X' M hostIn legs root stem fringe d base m) := by
  have hF := T.names_tag4WriteSwept_in M hostIn legs root stem fringe d base m hm hhA hρ hfa hfv hs
  have hL : NamesIn P (T.tag4WriteLoop M hostIn legs root stem fringe d base m) :=
    T.names_bundleChainStep_in hF (hs 4 0) (hs 4 1)
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Write_bare X' M hostIn legs root stem fringe d base m hb]
    exact hF
  · cases hf : T.tag4Factor X' M hostIn legs root stem fringe d base m with
    | none =>
      rw [T.tag4Write_clear X' M hostIn legs root stem fringe d base m hb hf]
      unfold tag4WriteClear petalClear
      refine names_replaceRegion_in hL fun p hp => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact hL e (hIO hb hf e he)
    | some ω =>
      rw [T.tag4Write_folded X' M hostIn legs root stem fringe d base m hb hf]
      have hW : NamesIn P (X'.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1, false)]) := names_replaceRegion_in (names_extendWords_in hL) (by simp)
      have hG : NamesIn P (T.tag4Gathered X' M hostIn legs root stem fringe d base m ω) := by
        unfold tag4Gathered FoldedExtraction.gatherWrite
        split
        · unfold unglueWriteFirst
          exact names_replaceRegion_in (names_extendWords_in hW) (by simpa using hs 6 0)
        · unfold unglueWriteLast
          exact names_replaceRegion_in (names_extendWords_in hW) (by simpa using hs 6 0)
      unfold tag4Folded tag4WriteFold petalFold petalFoldRaw
      refine names_rename_in (names_replaceRegion_in hG ?_) fun e he => ?_
      · simp only [List.map_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl)
        · exact hs 5 0
        · exact hs 5 1
        · exact hs 5 2
      · rw [Equiv.swap_apply_def]
        split_ifs
        · exact hs 5 0
        · exact hs 6 0
        · exact he

end Ribbons

/-- **After the move of a white petal every ribbon is a ribbon of the state or `2 (mod 3)`**
(Lemmas 14.11 and 14.23): the
names of the written data at the darts of the petal are ribbons of the state, and the slots of the sweep are
`2 (mod 3)`, when at a clear the internal ribbons of the interior are ribbons of the bundled front. -/
theorem tag4State_ribbons (X' : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (w : M.WhitePetalAt d)
    (hIO : ¬Tag4Bare M stem fringe d → T.tag4Factor X' M hostIn legs root stem fringe d s.freshBase s.1 = none →
      ∀ e ∈ T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1,
        e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.1.map Prod.fst) :
    ∀ e ∈ (T.tag4State X' M hostIn legs root stem fringe d s).1.2.1.map Prod.fst,
      e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, P = fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2 := ⟨_, rfl⟩
  have fb : s.freshBase % 3 = 2 := s.freshBase_mod
  have hs : ∀ k j, P (sweepName s.freshBase k j) := fun k j => by
    rw [hP]
    exact Or.inr (by unfold sweepName; omega)
  have oldR : ∀ e ∈ s.1.2.1.map Prod.fst, P e := fun e he => by
    rw [hP]
    exact Or.inl he
  have NB : DataNamesIn M P ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesIn oldR _ oldR rfl rfl rfl rfl rfl
  obtain ⟨alt, dvlt, -, ab, dvb, -, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts W.coloured W.shored
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have h := T.names_tag4Write_in M hostIn legs root stem fringe d s.freshBase X' s.1 oldR (NB.names _ aB).2
    ⟨NB.hostIn _ vB, fun l hl => (NB.stem _ vB l hl).1⟩ (fun f hf => NB.fringe _ aB f hf)
    (fun f hf => NB.fringe _ vB f hf) hs hIO
  intro e he
  have h' := h e he
  rw [hP] at h'
  exact h'

/-- **No ribbon after the move of a white petal carries the leg name of a white dart of the live map after the cut**
(Section 14): its ribbons are ribbons of the state or `2 (mod 3)`, and the white darts after the cut are
white darts before it. -/
theorem tag4State_whiteLegs (X' : T.FoldedExtraction) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (w : M.WhitePetalAt d)
    (hIO : ¬Tag4Bare M stem fringe d → T.tag4Factor X' M hostIn legs root stem fringe d s.freshBase s.1 = none →
      ∀ e ∈ T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1,
        e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.1.map Prod.fst)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag4State X' M hostIn legs root stem fringe d s).1.ribbonNames :=
  cut.whiteLegs white (T.tag4State_ribbons X' M s hostIn legs W w hIO)

end ReplayTable

end SymPlGH.Record.Direct
