module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCanonState

/-!
# Facts for the cleared state at a root corner (proof of Theorem 14.10, `Clearing`)

The legs of a contour with cups inserted (`CupsIn.legs_perm`), well formed trees without empty equality tensors
(`CTree.good_of`), and the number of grafts of the record (`graftCount_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The legs of a contour with cups inserted** are the old legs and the names of the cups, up to order. -/
theorem CupsIn.legs_perm : ∀ {o n : List Decision.Even.Open.Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    (itemLegs n).Perm (itemLegs o ++ cupNames c)
  | _, _, _, .nil => by simp [itemLegs, cupNames]
  | _, _, _, .item x h => by
    have ih := CupsIn.legs_perm h
    cases x with
    | inl m => simpa [itemLegs] using ih
    | inr m =>
      simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inr]
      exact ih
  | _, _, _, .cup yf ys h => by
    have ih := CupsIn.legs_perm h
    rw [Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
    simp only [cupNames, List.flatMap_cons]
    have e : (yf ++ ys.reverse).Perm (yf ++ ys) := List.Perm.append_left _ (List.reverse_perm ys)
    refine (e.append ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem keepFilter_self {gl : List ℕ} {l : List Decision.Even.Open.Item}
    (h : ∀ i ∈ l, notMark i = true ∧ ghostKeep gl i = true) : keepFilter gl l = l := by
  unfold keepFilter
  rw [List.filter_eq_self.mpr fun i hi => (h i hi).1, List.filter_eq_self.mpr fun i hi => (h i hi).2]

mutual
/-- **A well-formed tree without empty equality tensors is good.** -/
theorem CTree.good_of (K : StrandKit) (letters : List ℕ) : ∀ t : CTree, t.WF K letters → t.NoNil → t.Good
  | .copy cs, hw, hn => ⟨hn.1, CForest.good_of K letters cs hw hn.2⟩
  | .strip _ _ _ c, hw, hn => ⟨hw.1, hw.2.1, CTree.good_of K letters c hw.2.2.2 hn⟩
  | .decoder _ _, _, _ => trivial
  | .leaf _, _, _ => trivial

theorem CForest.good_of (K : StrandKit) (letters : List ℕ) : ∀ cs : CForest, cs.WF K letters → cs.NoNilF →
    CForest.Good cs
  | .nil, _, _ => trivial
  | .cons t rest, hw, hn => ⟨CTree.good_of K letters t hw.1 hn.1, CForest.good_of K letters rest hw.2 hn.2⟩
end

/-- **The number of grafts of the record** is the number of leading chains of the state without leaves. -/
theorem graftCount_eq {Kt : OpenKit} {s : Bool} {ws : WordProgram} {g : Naming} :
    ∀ {chR : List RTree} {gs rest : List CTree},
      List.Forall₂ (fun (rc : RTree) (c : CTree) => CTree.Agrees Kt s c (rc.toCTree ws g)) chR (gs ++ rest) →
      (∀ c ∈ gs, c.leaves = []) → (∀ c ∈ rest.head?, c.leaves ≠ []) → graftCount chR = gs.length
  | [], [], [], _, _, _ => rfl
  | [], [], _ :: _, h, _, _ => by cases h
  | [], _ :: _, _, h, _, _ => by cases h
  | rc :: chR, [], c :: rest, .cons h₁ _, _, hr => by
    have hl : rc.cornerNames.isEmpty = false := by
      have := hr c (by simp)
      rw [h₁.leaves, RTree.leaves_toCTree] at this
      simpa [List.isEmpty_iff] using this
    simp [graftCount, List.takeWhile_cons, hl]
  | rc :: chR, c :: gs, rest, .cons h₁ h₂, hg, hr => by
    have hl : rc.cornerNames.isEmpty = true := by
      have := hg c List.mem_cons_self
      rw [h₁.leaves, RTree.leaves_toCTree] at this
      simpa [List.isEmpty_iff] using this
    have ih := graftCount_eq h₂ (fun c' hc' => hg c' (List.mem_cons_of_mem _ hc')) hr
    unfold graftCount at ih ⊢
    simp only [List.takeWhile_cons, hl, ↓reduceIte, List.length_cons]
    rw [ih]
  | rc :: chR, [], [], h, _, _ => by cases h


theorem evens_sub {α : Type} : ∀ (l : List α), ∀ y ∈ evens l, y ∈ l
  | [], y, hy => by simp [evens] at hy
  | [a], y, hy => by simpa [evens] using hy
  | a :: b :: l, y, hy => by
    simp only [evens, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (evens_sub l y hy))

namespace PlainClear

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : PlainClear Kt letters decs PM X x ds T blk gs rest)
include P

theorem black_x : X.black x = true :=
  P.inv.records.rootBlack (x, ds) (List.mem_map.mpr ⟨_, P.mem, rfl⟩)

theorem cycle : IsCycleList X.S.left⁻¹ (x :: ds) :=
  P.inv.records.vertCycle (x, ds) (List.mem_map.mpr ⟨_, P.mem, rfl⟩)

theorem treeLegs_nodup : (X.verts.flatMap fun v => v.tree.legs).Nodup := by
  have h := P.inv.legs_obj.nodup_iff.mpr P.inv.legs_nodup
  unfold OState.objLegs at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).1

/-- The ghost legs are no legs of the tree of the vertex. -/
theorem ghost_not_T {n : ℕ} (hg : n ∈ X.strip.ghostLegsAll) : n ∉ T.legs := by
  intro hn
  obtain ⟨v, hv, hnv, hng⟩ := ghostLegs_tree P.hfr hg
  have e : v = ⟨x, ds, T⟩ := Decision.Even.Open.eq_of_mem_flatMap_nodup (fun v : VRec Dt => v.tree.legs)
    P.treeLegs_nodup hv P.mem hnv hn
  subst e
  simp only [P.T_stripMarks, (CTree.gclean_of_noGhost P.noGhost).2] at hng
  simp at hng

/-- The names of the cups are no ghost legs. -/
theorem ghost_not_cups {n : ℕ} (hg : n ∈ X.strip.ghostLegsAll) : n ∉ cupNames (cupPairs (T.pushNF blk [] []).2) :=
  P.data.2.2.1.fresh n (ghostLegs_legs P.inv P.hfr hg)

/-- The items of the white corners of the vertex are legs of its tree. -/
theorem seg_legs {y : Dt} (hy : y ∈ ds) (hw : X.black y = false) :
    ∀ i ∈ X.seg y, ∃ n, i = Sum.inl n ∧ n ∈ T.legs := by
  intro i hi
  have hT := P.inv.items _ P.mem
  have hmem : i ∈ T.items := by
    rw [hT]
    refine List.mem_flatten.mpr ⟨X.cornerItems y, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    simp [OState.cornerItems, hw, hi]
  rcases P.inv.seg_items y hw i hi with ⟨n, rfl⟩ | rfl | rfl
  · refine ⟨n, rfl, ?_⟩
    rw [CTree.legs_eq_items]
    exact List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
  · exact absurd (by rw [CTree.leaves_eq_items]; exact List.mem_filterMap.mpr ⟨_, hmem, rfl⟩) P.m₁
  · exact absurd (by rw [CTree.leaves_eq_items]; exact List.mem_filterMap.mpr ⟨_, hmem, rfl⟩) P.m₂

theorem seg_keep {y : Dt} (hy : y ∈ ds) (hw : X.black y = false) :
    keepFilter X.strip.ghostLegsAll (X.seg y) = X.seg y := by
  refine keepFilter_self fun i hi => ?_
  obtain ⟨n, rfl, hn⟩ := P.seg_legs hy hw i hi
  refine ⟨by simp [notMark], ?_⟩
  simp only [ghostKeep, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun hg => P.ghost_not_T hg hn

/-- The corners of the vertex in the canonical state are those of the state. -/
theorem canon_cornerItems {y : Dt} (hy : y ∈ ds) : (X.canon Kt).cornerItems y = X.cornerItems y := by
  unfold OState.cornerItems
  show (if X.black y then [Sum.inr (X.cname y)] else (X.canon Kt).seg y) = _
  cases hb : X.black y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [P.canonX_seg, P.seg_keep hy hb]
  · rfl


/-- The new contents of the corners of the vertex. -/
abbrev ci (_P : PlainClear Kt letters decs PM X x ds T blk gs rest) : Dt → List Decision.Even.Open.Item :=
  (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1

theorem ci_black {y : Dt} (hb : X.black y = true) : P.ci y = [Sum.inr (X.cname y)] := by
  show (X.rootBareCorners ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) (cupPairs (T.pushNF blk [] []).2)).1 y = _
  rw [(P.data.2.2.1.corners_off y (Or.inr hb)).1]
  simp [OState.cornerItems, hb]

theorem ci_off {y : Dt} (hy : y ∉ ds) : P.ci y = X.cornerItems y := (P.data.2.2.1.corners_off y (Or.inl hy)).1

/-- The items of a new white corner of the vertex: legs of its tree or names of the cups. -/
theorem ci_legs {y : Dt} (hy : y ∈ ds) (hw : X.black y = false) :
    ∀ i ∈ P.ci y, ∃ n, i = Sum.inl n ∧ (n ∈ T.legs ∨ n ∈ cupNames (cupPairs (T.pushNF blk [] []).2)) := by
  intro i hi
  have hc := P.data.2.2.1.corners_in y hy
  have hcy : X.cornerItems y = X.seg y := by simp [OState.cornerItems, hw]
  rcases hc.mem_old_or_leg i hi with h | ⟨m, rfl⟩
  · rw [hcy] at h
    obtain ⟨n, rfl, hn⟩ := P.seg_legs hy hw i h
    exact ⟨n, rfl, .inl hn⟩
  · refine ⟨m, rfl, ?_⟩
    have := (hc.mem_itemLegs m).mp (mem_itemLegs.mpr hi)
    rcases this with h | h
    · rw [hcy] at h
      obtain ⟨n, e, hn⟩ := P.seg_legs hy hw _ (mem_itemLegs.mp h)
      cases e
      exact .inl hn
    · refine .inr ?_
      rw [P.data.2.2.1.cupsEq]
      unfold cupNames at h ⊢
      obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨p, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, hp⟩, hm⟩

theorem ci_keep {y : Dt} (hy : y ∈ ds) (hw : X.black y = false) (k : ℕ) :
    keepFilter X.strip.ghostLegsAll ((P.ci y).drop k) = (P.ci y).drop k := by
  refine keepFilter_self fun i hi => ?_
  obtain ⟨n, rfl, hn⟩ := P.ci_legs hy hw i (List.mem_of_mem_drop hi)
  refine ⟨by simp [notMark], ?_⟩
  simp only [ghostKeep, Bool.not_eq_true', decide_eq_false_iff_not]
  rcases hn with hn | hn
  · exact fun hg => P.ghost_not_T hg hn
  · exact fun hg => P.ghost_not_cups hg hn

/-- **The contour of the chains cut at the leaves** is the list of the new white corners. -/
theorem splitInr_chains : splitInr ((gs ++ rest).flatMap CTree.items) = (evens ds).map P.ci := by
  have hc : (CTree.copy (CForest.ofList (T.pushNF blk [] []).1)).items = (ds.map P.ci).flatten :=
    P.data.2.2.1.contour
  have hl : (CTree.copy (CForest.ofList (T.pushNF blk [] []).1)).items = (gs ++ rest).flatMap CTree.items := by
    simp only [CTree.items, CForest.items_ofList, P.parts]
  rw [← hl, hc]
  set ci' : Dt → List Decision.Even.Open.Item := fun y => if y ∈ ds then P.ci y else
    (if X.black y then [Sum.inr (X.cname y)] else []) with hci'
  have e₁ : ds.map P.ci = ds.map ci' := List.map_congr_left fun y hy => by simp [hci', hy]
  have e₂ : (evens ds).map P.ci = (evens ds).map ci' :=
    List.map_congr_left fun y hy => by simp [hci', evens_sub ds y hy]
  rw [e₁, e₂]
  refine splitInr_corners X.black ci' (fun y hy => ⟨X.cname y, ?_⟩) (fun y hy i hi => ?_) ds
    (P.inv.alt_darts P.mem)
  · by_cases hyd : y ∈ ds
    · simp only [hci', hyd, ↓reduceIte]; exact P.ci_black hy
    · simp [hci', hyd, hy]
  · by_cases hyd : y ∈ ds
    · simp only [hci', hyd, ↓reduceIte] at hi
      obtain ⟨n, rfl, -⟩ := P.ci_legs hyd hy i hi
      exact ⟨n, rfl⟩
    · simp [hci', hyd, hy] at hi

end PlainClear

end SymPlGH.Paper.Section14Record
