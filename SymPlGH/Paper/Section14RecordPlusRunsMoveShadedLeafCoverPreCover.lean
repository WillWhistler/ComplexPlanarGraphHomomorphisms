module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBounds

/-!
# The faces other than `W` before the normal forms of the shaded doubled leaf (proof of Lemma 14.23)

The record with a program `ws` extending the program of the normal forms and the crossings, readout leaves and contour
of the trees before the normal forms, whose faces are the faces other than `W` re-rooted (`Record.slW₀`), covers them
when the record before the move with the program `ws` covers its faces (`Record.slW₀_cover`): an occurrence at an old
side is an occurrence at the re-rooted side. It keeps the invariants of the steps of the normal forms
(`Record.slW₀_stepInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable (r : Record) (d : ℕ) (ws : WordProgram)

/-- **The record before the normal forms of the shaded doubled leaf**: the program `ws`, the crossings, readout leaves
and contour of the trees before the normal forms, and the faces other than `W`, re-rooted. -/
def slW₀ : Record :=
  ({ r with program := ws } : Record).withState (treesState (r.slPreTrees d) (r.sbS₀ d)) (r.slPreFaces d)

/-- **The readings of the faces before the normal forms are the old readings re-rooted.** -/
theorem slW₀_slots {j : ℕ} (hj : j < (r.slOtherIdx d).length) :
    Record.readingSlots Cat (r.slW₀ d ws) j =
      (Record.readingSlots Cat ({ r with program := ws } : Record) ((r.slOtherIdx d)[j])).map (r.sbRrSlot d) := by
  unfold Record.readingSlots Record.faceReading
  have hf : (r.slW₀ d ws).faces = r.slPreFaces d := rfl
  have hf' : ({ r with program := ws } : Record).faces = r.faces := rfl
  rw [hf, hf', r.slPreFaces_getD d hj]
  simp only []
  have e : ((r.faces.getD ((r.slOtherIdx d)[j]) ([], [], 0)).2.1.map (List.map (r.slRR d))).reverse.flatten =
      ((r.faces.getD ((r.slOtherIdx d)[j]) ([], [], 0)).2.1.reverse.flatten).map (r.sbRR d) := by
    simp [List.map_flatten, List.map_reverse, Record.slRR_eq_sbRR]
  rw [e, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun it _ => ?_
  have hI : Record.itemLen Cat (r.slW₀ d ws) = Record.itemLen Cat ({ r with program := ws } : Record) := rfl
  rw [hI, r.sbRR_node d, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, r.sbRrSlot_item d]

end Record

section Side

variable {r : Record} {d : ℕ} {ws : WordProgram} (hI : RunInv K r) (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hI h hcnt

theorem slPre_cross_keys_nodup :
    (((r.slPreTrees d).flatMap RTree.crossT).map Prod.fst ++
      ((r.slPreTrees d).flatMap RTree.readoutsKND).map Prod.fst).Nodup :=
  (keys_perm_flat _).nodup_iff.mp (Record.slPre_keys hI h hcnt).1

/-- **An occurrence at an old side is an occurrence at the re-rooted side before the normal forms.** -/
theorem slW₀_sideOcc {q κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat ({ r with program := ws } : Record) q κ c sd) :
    Record.SideOcc Cat (r.slW₀ d ws) q (r.sbRrSlot d (κ, c, 0)).1 (r.sbRrSlot d (κ, c, 0)).2.1 sd := by
  have hnd := sb_cross_keys_nodup hI
  have hnd₀ := slPre_cross_keys_nodup hI h hcnt
  set R : Record := { r with program := ws } with hRdef
  have hcrR : ∀ x, x ∈ Record.crossingItems R ↔ ∃ inv, (x.1, x.2, inv) ∈ r.trees.flatMap RTree.crossT := by
    intro x
    show x ∈ r.trees.flatMap RTree.crossingsKN ↔ _
    rw [← crossT_kn_flat]
    simp only [List.mem_map]
    exact ⟨fun ⟨c, hc, e⟩ => ⟨c.2.2, by rw [← e]; exact hc⟩, fun ⟨inv, hm⟩ => ⟨_, hm, rfl⟩⟩
  have hcr₀ : ∀ x, x ∈ Record.crossingItems (r.slW₀ d ws) ↔
      ∃ inv, (x.1, x.2, inv) ∈ (r.slPreTrees d).flatMap RTree.crossT := by
    intro x
    unfold Record.slW₀
    rw [Record.withState_cross]
    simp only [List.mem_map, treesState]
    exact ⟨fun ⟨c, hc, e⟩ => ⟨c.2.2, by rw [← e]; exact hc⟩, fun ⟨inv, hm⟩ => ⟨_, hm, rfl⟩⟩
  have hrd₀ : ∀ x, x ∈ Record.readoutItems (r.slW₀ d ws) ↔ x ∈ (r.slPreTrees d).flatMap RTree.readoutsKND := by
    intro x; unfold Record.slW₀; rw [Record.withState_reads]; rfl
  have hinvR : Record.crossingInvs R = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) :=
    (crossT_ki_flat r.trees).symm
  have hinv₀ : Record.crossingInvs (r.slW₀ d ws) =
      ((r.slPreTrees d).flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    unfold Record.slW₀; rw [Record.withState_invs]; rfl
  have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
    intro x hx
    have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
    have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
    exact r.keys_lt_sbKeyBound _ hmem x hxX
  have hexcl : ∀ (p p' dd : ℕ) (inv : Bool), (κ, p, inv) ∈ r.trees.flatMap RTree.crossT →
      (κ, p', dd) ∈ r.trees.flatMap RTree.readoutsKND → False := fun p p' dd inv h₁ h₂ =>
    List.disjoint_of_nodup_append hnd (List.mem_map_of_mem (f := Prod.fst) h₁)
      (List.mem_map_of_mem (f := Prod.fst) h₂)
  have hndR : (((r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact (List.nodup_append.mp hnd).1
  have hnd₀' : ((((r.slPreTrees d).flatMap RTree.crossT).map fun c => (c.1, c.2.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact (List.nodup_append.mp hnd₀).1
  obtain ⟨h1, p', h2, h3⟩ := hs
  rcases h1 with ⟨p₀, hp₀, hc⟩ | ⟨p₀, d₀, hp₀, hc⟩
  · obtain ⟨inv, hinv⟩ := (hcrR _).mp hp₀
    rw [sbRrSlot_cross hbx hc]
    have hmap : ∀ p i, (κ, p, i) ∈ r.trees.flatMap RTree.crossT →
        ((if κ ∈ sbPath r d then r.sbKeyBound + κ else κ), p, if κ ∈ sbPath r d then !i else i) ∈
          (r.slPreTrees d).flatMap RTree.crossT := by
      intro p i hm
      have := Record.sl_cross_pre h hcnt hI _ hm
      unfold crossFlip at this
      by_cases hS : κ ∈ sbPath r d
      · simp only [hS, ↓reduceIte] at this ⊢; exact this
      · simp only [hS, ↓reduceIte] at this ⊢; exact this
    have hmapC : ∀ p i, (κ, p, i) ∈ r.trees.flatMap RTree.crossT →
        ((if κ ∈ sbPath r d then r.sbKeyBound + κ else κ), p) ∈ Record.crossingItems (r.slW₀ d ws) :=
      fun p i hm => (hcr₀ _).mpr ⟨_, hmap p i hm⟩
    refine ⟨.inl ⟨p₀, hmapC p₀ inv hinv, ?_⟩, p', ?_, ?_⟩
    · split_ifs
      · exact swapCode_lt_two.mpr hc
      · exact hc
    · rcases h2 with hm | ⟨dd, hm⟩
      · obtain ⟨i, hi⟩ := (hcrR _).mp hm; exact .inl (hmapC p' i hi)
      · exact (hexcl p₀ p' dd inv hinv hm).elim
    · have hl₀ : (Record.crossingInvs R).lookup κ = some inv := by
        rw [hinvR]; exact lookup_some_of hndR (List.mem_map.mpr ⟨_, hinv, rfl⟩)
      have hl₁ : (Record.crossingInvs (r.slW₀ d ws)).lookup
          (if κ ∈ sbPath r d then r.sbKeyBound + κ else κ) = some (if κ ∈ sbPath r d then !inv else inv) := by
        rw [hinv₀]; exact lookup_some_of hnd₀' (List.mem_map.mpr ⟨_, hmap p₀ inv hinv, rfl⟩)
      have hsd : Record.sideDual (r.slW₀ d ws) (if κ ∈ sbPath r d then r.sbKeyBound + κ else κ)
          (if κ ∈ sbPath r d then swapCode c else c) = Record.sideDual R κ c := by
        unfold Record.sideDual
        rw [hl₀, hl₁]
        by_cases hS : κ ∈ sbPath r d <;> interval_cases c <;> simp [hS, swapCode]
      rw [hsd]; exact h3
  · subst hc
    rw [sbRrSlot_read]
    refine ⟨.inr ⟨p₀, d₀, (hrd₀ _).mpr (Record.sl_reads_pre h hcnt _ hp₀), rfl⟩, p', ?_, ?_⟩
    · rcases h2 with hm | ⟨dd, hm⟩
      · obtain ⟨i, hi⟩ := (hcrR _).mp hm; exact (hexcl p' p₀ d₀ i hi hp₀).elim
      · exact .inr ⟨dd, (hrd₀ _).mpr (Record.sl_reads_pre h hcnt _ hm)⟩
    · have hsd : Record.sideDual (r.slW₀ d ws) κ 2 = Record.sideDual R κ 2 := by
        unfold Record.sideDual; split <;> split <;> simp_all
      rw [hsd]; exact h3

/-- **The faces other than `W` before the normal forms are covered**, when the record before the move with the
program `ws` is. -/
theorem slW₀_cover (hc : FaceCover Cat K ({ r with program := ws } : Record)) :
    FaceCover Cat K (r.slW₀ d ws) := by
  intro j hj
  have hj' : j < (r.slOtherIdx d).length := by
    have : (r.slW₀ d ws).faces = r.slPreFaces d := rfl
    rw [this, Record.slPreFaces_length] at hj; exact hj
  have hcont : Record.faceContent (r.slW₀ d ws) j =
      Record.faceContent ({ r with program := ws } : Record) ((r.slOtherIdx d)[j]) := by
    unfold Record.faceContent
    show ((r.slPreFaces d).getD j ([], [], 0)).2.2 = _
    rw [Record.slPreFaces_getD r d hj']
  have hp : (r.slW₀ d ws).program = ({ r with program := ws } : Record).program := rfl
  have he : (r.slW₀ d ws).exprs = ({ r with program := ws } : Record).exprs := rfl
  have eT : Record.nodeTagged Cat K (r.slW₀ d ws) = Record.nodeTagged Cat K ({ r with program := ws } : Record) := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]
  have eL : (r.slW₀ d ws).exprLegs K = ({ r with program := ws } : Record).exprLegs K := by
    funext i; unfold Record.exprLegs; rw [hp, he]
  refine faceCoverAt_ofFaceMap (r := ({ r with program := ws } : Record)) hp (r.sbRrSlot d) hj
    (Record.slOtherIdx_lt r d hj') (Record.slW₀_slots r d ws hj') (by rw [hcont, eT]) (by rw [hcont, eL]) ?_ hc
  intro q κ c sd hs _
  exact ⟨_, _, sd, slW₀_sideOcc hI h hcnt hs, fun p _ => rfl⟩

end Side

/-! ## The invariants of the steps -/

namespace Record

variable {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The tree at `y` is fine for the program of the strings.** -/
theorem sl_pre_y₀ : (r.slTy d).Fine (r.sbParts d).sLL.2 (r.sbS₀ d).2 := by
  obtain ⟨hextP, hBLL, -, hextL⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hv : (r.sbParts d).vy.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hy : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
    refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
    · intro κ hκ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
      have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
      omega
    · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
        (by omega)
  have hy' := hy.mono' hBL hextL le_rfl
  have hv' := hv.mono' (B' := (r.sbS₀ d).2) hI.backward hextP (by show _ ≤ 2 * r.sbKeyBound + 1 + _; omega)
  unfold Record.slTy
  split
  · exact closedWith_fine hv' hy'
  · exact RTree.fine_substCorner _ _ hy' _ hv'

/-- **The trees before the normal forms refer to the program of the strings.** -/
theorem slPre_below : ∀ t ∈ r.slPreTrees d, t.NodesBelow (r.sbParts d).sLL.2.length := by
  intro t ht
  obtain ⟨⟨more, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  rcases sbTreesWith_mem d ht with rfl | rfl | ht
  · exact (Record.sl_pre_x hI d).1
  · exact (sl_pre_y₀ hI d).1
  · rw [hm]; exact RTree.nodesBelow_mono (by simp) t (hI.treesBelow t ht)

/-- The program of the normal forms extends the program of the strings. -/
theorem slProgram_sLL : ∃ more, r.slProgram d = (r.sbParts d).sLL.2 ++ more := by
  obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b', eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  exact ⟨a ++ b', by show (r.slParts d).ny.2.1.1 = _; rw [eb, ea, List.append_assoc]⟩

/-- **The record before the normal forms keeps the invariants of the steps.** -/
theorem slW₀_stepInv {ws : WordProgram} (h : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hws : ∃ more, ws = r.slProgram d ++ more) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hcov : r.Covered Cat K) (hRB : Backward ws) :
    Record.StepInv Cat K ({ r with program := ws } : Record) (treesState (r.slPreTrees d) (r.sbS₀ d))
      (r.slPreFaces d) := by
  obtain ⟨hnd, hlt⟩ := Record.slPre_keys hI h hcnt
  obtain ⟨m₀, hm₀⟩ := slProgram_sLL hI d
  obtain ⟨m₁, hm₁⟩ := hws
  obtain ⟨⟨mp, hmp⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hgrow : Record.ProgGrow r ({ r with program := ws } : Record) :=
    ⟨⟨mp ++ m₀ ++ m₁, by show ws = _; rw [hm₁, hm₀, hmp]; simp⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r ({ r with program := ws } : Record) := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hb := slPre_below hI d
  have hc : ∀ c ∈ (treesState (r.slPreTrees d) (r.sbS₀ d)).cross,
      c.1 < (treesState (r.slPreTrees d) (r.sbS₀ d)).b ∧ c.2.1 < (treesState (r.slPreTrees d) (r.sbS₀ d)).ws.length := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    refine ⟨hlt _ (List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t c hct⟩), ?_⟩
    exact RTree.crossKN_below t (hb t ht) (c.1, c.2.1) (by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct)
  have hr : ∀ c ∈ (treesState (r.slPreTrees d) (r.sbS₀ d)).reads,
      c.1 < (treesState (r.slPreTrees d) (r.sbS₀ d)).b ∧ c.2.1 < (treesState (r.slPreTrees d) (r.sbS₀ d)).ws.length := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    exact ⟨hlt _ (List.mem_flatMap.mpr ⟨t, ht, RTree.readouts_keys t c hct⟩), RTree.readKND_below t (hb t ht) c hct⟩
  have hle : r.program.length ≤ (treesState (r.slPreTrees d) (r.sbS₀ d)).ws.length := by
    show r.program.length ≤ (r.sbParts d).sLL.2.length
    rw [hmp, List.length_append]; omega
  exact
    { pre := ⟨m₀ ++ m₁, by show ws = (r.sbParts d).sLL.2 ++ _; rw [hm₁, hm₀, List.append_assoc]⟩
      backward := hRB
      keysNd := slPre_cross_keys_nodup hI h hcnt
      crossLt := hc
      readLt := hr
      itemsLt := by
        intro f hf its hits it hit
        unfold slPreFaces at hf
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
        have hmem : it₀ ∈ r.allItems := by
          have hilt : i < r.faces.length := List.mem_range.mp (List.mem_filter.mp hi).1
          refine List.mem_flatMap.mpr ⟨r.faces.getD i ([], [], 0), ?_, List.mem_flatten.mpr ⟨its₀, hits₀, hit₀⟩⟩
          rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem hilt
        have hk := item_lt_sbKeyBound hmem
        have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
          intro x hx
          have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
          have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
            rw [List.getD_eq_getElem _ _ h.ix_lt]
            simp only [Record.trees, List.mem_append, List.mem_map]
            exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
          exact r.keys_lt_sbKeyBound _ hmem x hxX
        have key1 : ∀ (b : ℕ) (ks : List ℕ) (it : RItem), (it.reroot b ks).key = it.key ∨
            ((it.reroot b ks).key = b + it.key ∧ it.key ∈ ks) := by
          intro b ks it
          unfold RItem.reroot
          rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs with hh <;> simp [hh]
        show (r.slRR d it₀).key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length
        unfold slRR
        rcases key1 r.sbKeyBound (r.slParts d).vy.2 it₀ with e₁ | ⟨e₁, -⟩ <;>
          rcases key1 r.sbKeyBound (r.slParts d).vx.2 (it₀.reroot r.sbKeyBound (r.slParts d).vy.2) with
            e₂ | ⟨e₂, hm⟩
        · rw [e₂, e₁]; omega
        · rw [e₂, e₁]; have := hbx _ (e₁ ▸ hm); omega
        · rw [e₂, e₁]; omega
        · rw [e₁] at hm; have := hbx _ hm; omega
      absentNew := E.absent_withState hF hRB (fun c h => (hc c h).2) (fun c h => (hr c h).2) hle }

end Record

end SymPlGH.Paper.Section14Record
