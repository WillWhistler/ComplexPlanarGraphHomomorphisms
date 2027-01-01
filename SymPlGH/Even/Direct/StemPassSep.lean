module

public import SymPlGH.Even.Direct.StemClearFaces

/-!
# The separation facts of a corner pass in a written drawing

See Section 14. In a written drawing the corner of a
black dart `i` passes the fringe leaves after it (`passOpt`, Lemma 14.8) under separation hypotheses on the
ribbons of
the path: the host ribbon written by the corner and the ribbons of the leaves are distinct, the corner leg and the
host ribbon read by the corner are not among them, and the stem of `i` lies outside the path (`WrittenData.passSep`,
from the slot separation of a written drawing, `shape_separation`). The host ribbon read by the corner of `i` is a
host ribbon of the dart `pair (rotBefore i)` before `i` in its black face (`WrittenData.hostIn_slot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- The dart before a black dart in its black face. -/
theorem LiveMap.Coloured.face_prev (h : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) :
    M.pair (M.rotBefore i) ∈ M.blackDarts ∧ M.face (M.pair (M.rotBefore i)) = i := by
  obtain ⟨ilt, -⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨lt, r⟩ := h.rot_rotBefore i ilt
  obtain ⟨-, wb⟩ := h.rotBefore_white hi
  refine ⟨(M.mem_blackDarts _).mpr ⟨h.pairLt _ lt, ?_⟩, ?_⟩
  · rw [h.blackPair _ lt, wb]; rfl
  · simp only [LiveMap.face, h.pairPair _ lt, r]

/-- The internal ribbons of a path are host ribbons written by its leaves or legs of its leaves. -/
theorem pathInternal_slots : ∀ (fs : List FringeLeaf), ∀ e ∈ pathInternal fs,
    e ∈ fs.map FringeLeaf.hostOut ∨ e ∈ fs.flatMap fun f => linkLegs f.leg f.links
  | [], _, h => absurd h List.not_mem_nil
  | [f], e, h => Or.inr (by simpa [pathInternal] using h)
  | f :: g :: rest, e, h => by
      simp only [pathInternal, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Or.inl List.mem_cons_self
      · exact Or.inr (List.mem_flatMap.mpr ⟨f, List.mem_cons_self, h⟩)
      · rcases pathInternal_slots (g :: rest) e h with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · obtain ⟨f', hf', h''⟩ := List.mem_flatMap.mp h'
          exact Or.inr (List.mem_flatMap.mpr ⟨f', List.mem_cons_of_mem _ hf', h''⟩)

/-- **The separation facts of the pass of the corner of `i`** (Section 14). -/
theorem WrittenData.passSep (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) :
    (hostName (M.name i) :: (fringe i).flatMap leafRibbons).Nodup ∧
    linkEnd (root i) (stem i) ∉ hostName (M.name i) :: (fringe i).flatMap leafRibbons ∧
    hostIn i ∉ hostName (M.name i) :: (fringe i).flatMap leafRibbons ∧
    (∀ x ∈ linkLegs (root i) (stem i) ++ chainYs (stem i), x ∉ hostName (M.name i) :: pathInternal (fringe i)) ∧
    (∀ e ∈ hostName (M.name i) :: pathInternal (fringe i), e ∈ m.2.1.map Prod.fst) ∧
    (∀ e ∈ (fringe i).flatMap leafOld, e ∈ m.2.1.map Prod.fst) ∧
    linkEnd (root i) (stem i) ∈ m.2.1.map Prod.fst := by
  have col := W.coloured
  obtain ⟨ndG, sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set SL := shapeSlots M with hSL
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ SL := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' e hk hj hk' hj' n h h' =>
    slot_apart P SL ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') n h h'
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have leafO : ∀ e ∈ (fringe i).flatMap leafOld, e ∈ O := fun e he =>
    List.mem_flatMap.mpr ⟨i, hi, List.mem_append_right _ he⟩
  have ysO : ∀ e ∈ chainYs (stem i), e ∈ O := fun e he => List.mem_flatMap.mpr ⟨i, hi, List.mem_append_left _ he⟩
  have ndOld : ((fringe i).flatMap leafOld).Nodup := by
    have := W.leafOlds
    have sub := (List.nodup_flatMap.mp this).1 i hi
    exact sub
  have nd1 : (P (1,i)).Nodup := (List.nodup_flatMap.mp ndG).1 _ (slotIn 1 i (by omega) hi)
  have nd2 : (P (2,i)).Nodup := (List.nodup_flatMap.mp ndG).1 _ (slotIn 2 i (by omega) hi)
  have hP1 : P (1,i) = hostName (M.name i) :: (fringe i).map FringeLeaf.hostOut := rfl
  have hP2 : P (2,i) = (fringe i).flatMap fun f => linkLegs f.leg f.links := rfl
  have stem_in := (W.stem_in hi).1
  have leafIn := (W.stem_in hi).2
  -- the ribbons of the path
  have pathPerm : (hostName (M.name i) :: (fringe i).flatMap leafRibbons).Perm
      ((P (1,i) ++ P (2,i)) ++ (fringe i).flatMap leafOld) := by
    rw [hP1, hP2]
    have key : ∀ fs : List FringeLeaf, (fs.flatMap leafRibbons).Perm
        ((fs.map FringeLeaf.hostOut ++ fs.flatMap fun f => linkLegs f.leg f.links) ++ fs.flatMap leafOld) := by
      intro fs
      induction fs with
      | nil => simp
      | cons f fs ih =>
          simp only [List.flatMap_cons, List.map_cons, leafRibbons, leafOld]
          rw [List.perm_iff_count]; intro z
          have := ih.count_eq z
          simp only [List.count_append, List.count_cons] at this ⊢
          omega
    exact (List.Perm.cons _ (key _)).trans (by simp)
  have ndPath : (hostName (M.name i) :: (fringe i).flatMap leafRibbons).Nodup := by
    refine pathPerm.nodup_iff.mpr (List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd1, nd2, fun a ha b hb e => ?_⟩,
      ndOld, fun a ha b hb e => ?_⟩)
    · subst e; exact apart 1 i 2 i a (by omega) hi (by omega) hi (by simp) ha hb
    · subst e
      rcases List.mem_append.mp ha with ha | ha
      · exact GO 1 i a (by omega) hi ha (leafO a hb)
      · exact GO 2 i a (by omega) hi ha (leafO a hb)
  have inPath : ∀ e ∈ hostName (M.name i) :: (fringe i).flatMap leafRibbons,
      e ∈ P (1,i) ∨ e ∈ P (2,i) ∨ e ∈ (fringe i).flatMap leafOld := by
    intro e he
    rcases List.mem_append.mp (pathPerm.subset he) with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have endP0 : linkEnd (root i) (stem i) ∈ P (0,i) := linkEnd_mem _ _
  -- the host ribbon read by the corner of `i` is a host ribbon of the dart before `i`
  obtain ⟨jB, fj⟩ := col.face_prev hi
  have hostInP : hostIn i ∈ P (1, M.pair (M.rotBefore i)) := by
    have path := W.paths _ jB
    rw [fj] at path
    rcases hostPath_end _ _ _ path with h | ⟨f, hf, h⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
  have ji : M.pair (M.rotBefore i) ≠ i := by
    intro e
    have := face_pred_ne col W.shored ((M.mem_blackDarts i).mp hi).1
    rw [← e, fj] at this
    exact this (by rw [e])
  refine ⟨ndPath, fun h => ?_, fun h => ?_, fun x hx h => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · rcases inPath _ h with h' | h' | h'
    · exact apart 0 i 1 i _ (by omega) hi (by omega) hi (by simp) endP0 h'
    · exact apart 0 i 2 i _ (by omega) hi (by omega) hi (by simp) endP0 h'
    · exact GO 0 i _ (by omega) hi endP0 (leafO _ h')
  · rcases inPath _ h with h' | h' | h'
    · exact apart 1 _ 1 i _ (by omega) jB (by omega) hi (by simp [ji]) hostInP h'
    · exact apart 1 _ 2 i _ (by omega) jB (by omega) hi (by simp) hostInP h'
    · exact GO 1 _ _ (by omega) jB hostInP (leafO _ h')
  · have inner : x ∈ P (1,i) ∨ x ∈ P (2,i) := by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases pathInternal_slots _ x h with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr h'
    rcases List.mem_append.mp hx with hx | hx
    · rcases inner with h' | h'
      · exact apart 0 i 1 i x (by omega) hi (by omega) hi (by simp) hx h'
      · exact apart 0 i 2 i x (by omega) hi (by omega) hi (by simp) hx h'
    · rcases inner with h' | h'
      · exact GO 1 i x (by omega) hi h' (ysO x hx)
      · exact GO 2 i x (by omega) hi h' (ysO x hx)
  · rcases List.mem_cons.mp he with rfl | he
    · exact (W.names_of_black T hi).2
    · have := pathInternal_sublist (fringe i)
      obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp (this.subset he)
      exact leafIn f hf e he'
  · obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
    exact leafIn f hf e (leafOld_mem_ribbons f e he')
  · rw [W.ends i hi]; exact (W.names_of_black T hi).1

/-- **The old ribbons of the fringe leaves of a black dart carry old letters**: the input of a leaf and the `Y` ribbons
of its chain. -/
theorem WrittenData.leafOld_old (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ e ∈ (fringe i).flatMap leafOld, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters :=
  T.leafOld_old (macroWord m) (fringe i) fun f hf =>
    let ⟨mem, fl, ch, oi, _⟩ := W.leaves i hi f hf
    ⟨mem, fl, ch, oi⟩

end SymPlGH.Record.Direct
