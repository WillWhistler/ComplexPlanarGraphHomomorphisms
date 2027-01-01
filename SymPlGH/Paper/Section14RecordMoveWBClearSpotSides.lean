module

public import SymPlGH.Paper.Section14RecordMoveWBClearSpotState
public import SymPlGH.Paper.Section14RecordMoveM2FacesEnds
public import SymPlGH.Paper.Section14RecordMoveM2FacesInterval

/-!
# The sides of the crossing above a deleted corner, read off the state (proof of Theorem 14.10, `Clearing`)

For a record describing an unmarked state with the invariant and a black corner `k`, when a crossing lies directly
above the corner leaf of `k` in a vertex tree, its near side ends the entry of `L (L k)` in its face and its far side
follows the items of the stretch of `R k` in the entry of `k` (`spot_near`, `spot_far`). On the state: the tree of the
vertex of `k` reads its corners in turn, so the white corner `L k` ends with the near legs of the crossing and the
white corner `L⁻¹ k` starts with its far legs; these corners end the entry of `L (L k)` and start the entry of `k`
after its stretch; an item of the trees is located by a leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem RTree.eq_corner_of_isCornerOf {cn : ℕ} : ∀ {c : RTree}, c.isCornerOf cn = true → c = .corner cn
  | .corner c, h => by simp only [RTree.isCornerOf, beq_iff_eq] at h; rw [h]
  | .equality _, h => by simp [RTree.isCornerOf] at h
  | .crossing _ _ _ _, h => by simp [RTree.isCornerOf] at h
  | .readout _ _ _ _, h => by simp [RTree.isCornerOf] at h

mutual
/-- **The contour around a crossing directly above a corner leaf**: its near legs, the corner leaf, its far legs;
its two sides are items of the tree. -/
theorem RTree.cornerCrossing_items (ws : WordProgram) (nm : Naming) (cn : ℕ) : ∀ (t : RTree) {κ p : ℕ} {inv : Bool},
    t.cornerCrossing cn = some (κ, p, inv) →
    (∃ X Y : List SymPlGH.Decision.Even.Open.Item, (t.toCTree ws nm).items =
      X ++ (names nm κ nearSide 0 (crossWord ws p inv).length).map Sum.inl ++
        Sum.inr cn :: ((names nm κ farSide 0 (crossWord ws p inv).length).map Sum.inl ++ Y)) ∧
      (⟨κ, some false, p⟩ : RItem) ∈ t.ritems ∧ (⟨κ, some true, p⟩ : RItem) ∈ t.ritems
  | .equality cs, κ, p, inv, h => by
    obtain ⟨⟨X, Y, e⟩, h₁, h₂⟩ := RForest.cornerCrossing_items ws nm cn cs h
    exact ⟨⟨X, Y, by simpa [RTree.toCTree, CTree.items] using e⟩, h₁, h₂⟩
  | .crossing key q i c, κ, p, inv, h => by
    simp only [RTree.cornerCrossing] at h
    split at h
    · rename_i hc
      cases h
      have hc' := RTree.eq_corner_of_isCornerOf hc
      subst hc'
      refine ⟨⟨[], [], ?_⟩, by simp [RTree.ritems], by simp [RTree.ritems]⟩
      simp [RTree.toCTree, CTree.items]
    · obtain ⟨⟨X, Y, e⟩, h₁, h₂⟩ := RTree.cornerCrossing_items ws nm cn c h
      refine ⟨⟨(names nm key nearSide 0 (crossWord ws q i).length).map Sum.inl ++ X,
        Y ++ (names nm key farSide 0 (crossWord ws q i).length).map Sum.inl, ?_⟩,
        by simp [RTree.ritems, h₁], by simp [RTree.ritems, h₂]⟩
      simp only [RTree.toCTree, CTree.items, e, List.append_assoc, List.cons_append]
  | .readout _ _ _ _, _, _, _, h => by simp [RTree.cornerCrossing] at h
  | .corner _, _, _, _, h => by simp [RTree.cornerCrossing] at h

/-- The contour around a crossing directly above a corner leaf of a forest. -/
theorem RForest.cornerCrossing_items (ws : WordProgram) (nm : Naming) (cn : ℕ) :
    ∀ (cs : RForest) {κ p : ℕ} {inv : Bool}, cs.cornerCrossing cn = some (κ, p, inv) →
    (∃ X Y : List SymPlGH.Decision.Even.Open.Item, (cs.toCForest ws nm).items =
      X ++ (names nm κ nearSide 0 (crossWord ws p inv).length).map Sum.inl ++
        Sum.inr cn :: ((names nm κ farSide 0 (crossWord ws p inv).length).map Sum.inl ++ Y)) ∧
      (⟨κ, some false, p⟩ : RItem) ∈ cs.ritems ∧ (⟨κ, some true, p⟩ : RItem) ∈ cs.ritems
  | .nil, _, _, _, h => by simp [RForest.cornerCrossing] at h
  | .cons t rest, κ, p, inv, h => by
    simp only [RForest.cornerCrossing] at h
    cases ht : t.cornerCrossing cn with
    | none =>
      rw [ht, Option.none_or] at h
      obtain ⟨⟨X, Y, e⟩, h₁, h₂⟩ := RForest.cornerCrossing_items ws nm cn rest h
      refine ⟨⟨(t.toCTree ws nm).items ++ X, Y, ?_⟩, by simp [RForest.ritems, h₁], by simp [RForest.ritems, h₂]⟩
      simp only [RForest.toCForest, CForest.items, e, List.append_assoc]
    | some x =>
      rw [ht, Option.some_or] at h
      cases h
      obtain ⟨⟨X, Y, e⟩, h₁, h₂⟩ := RTree.cornerCrossing_items ws nm cn t ht
      refine ⟨⟨X, Y ++ (rest.toCForest ws nm).items, ?_⟩, by simp [RForest.ritems, h₁],
        by simp [RForest.ritems, h₂]⟩
      simp only [RForest.toCForest, CForest.items, e, List.append_assoc, List.cons_append]
end

theorem forall₂_mem_right_ex {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ {b : β}, b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | _, _, .cons h₁ h₂, _, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h₁⟩
    · obtain ⟨a, ha, h⟩ := forall₂_mem_right_ex h₂ hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- **The facts of the items of the trees** under the invariants between the stages. -/
theorem treeItems_facts_stage {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r) (hD : DenotesE Kt K r nm e st) :
    r.treeItems.Nodup ∧ (readingLegs r.program nm r.treeItems).Nodup ∧
      ∀ it ∈ r.treeItems, it.node < r.program.length ∧ r.program.word it.node ≠ [] := by
  have hfit : ∀ t ∈ r.rtrees, t.ReadoutsFit r.program := hS.fit
  have hnode : ∀ it ∈ r.treeItems, it.node < r.program.length := by
    intro it hit
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
    exact (RTree.mem_ritems t (hS.treesBelow t ht) it hit).2
  have hw : ∀ it ∈ r.treeItems, it.node < r.program.length ∧ r.program.word it.node ≠ [] :=
    fun it hit => ⟨hnode it hit, hS.wordsNonempty _ (hnode it hit)⟩
  have hL : (readingLegs r.program nm r.treeItems).Nodup := by
    rw [readingLegs_treeItems r nm hfit]
    exact hD.denotes.legs.nodup_iff.mp hu.legs_nodup
  exact ⟨nodup_of_readingLegs r.program nm hL fun it hit => (hw it hit).2, hL, hw⟩

/-- **A face of the record matching a face of the state** at every dart of an unshaded face. -/
theorem spot_faceMatch {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {x : Dt} (hx : st.C.faceColour x = false) :
    ∃ f ∈ r.faces, (e x).val ∈ f.1 ∧ ∃ (dsf : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e st.frame.dc.entry st.ltr f dsf R rd ∧ IsCycleList (facePerm st.S) dsf := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩, -⟩ := hD
  have hcov := hu.records.face_cover x
  rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append] at hcov
  rcases hcov with (hb | hw) | ho
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hb
    have := (hu.records.blackCycle L hL).2 x hxL
    rw [hx] at this; exact absurd this (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hw
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hL
    have hw'' : w ∈ ws := hwp.symm.subset hw'
    obtain ⟨f, hf, hfw⟩ : ∃ f ∈ inner, FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R
        (st.frame.dc.reading w.ds) := by
      clear hwp hfo hp₀ hfaces
      induction hwf with
      | nil => exact absurd hw'' List.not_mem_nil
      | @cons f w₀ fs ws₀ h₁ _ ih =>
          rcases List.mem_cons.mp hw'' with rfl | h
          · exact ⟨f, List.mem_cons_self, h₁⟩
          · obtain ⟨g, hg, hgw⟩ := ih h
            exact ⟨g, List.mem_cons_of_mem _ hg, hgw⟩
    have hcyc := (hu.records.whiteCycle w.ds hL).1
    refine ⟨f, by rw [hfaces]; exact List.mem_cons_of_mem _ hf, ?_, _, _, _, hfw, hcyc⟩
    obtain ⟨-, j, -, hj, -⟩ := hfw
    rw [hj, List.mem_rotate, mem_dartsOf] at hxL
    exact hxL
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp ho
    have hcyc := (hu.records.outerCycle L hL).1
    rw [hp₀] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    refine ⟨outer, by rw [hfaces]; exact List.mem_cons_self, ?_, _, _, _, hfo, hcyc⟩
    obtain ⟨-, j, -, hj, -⟩ := hfo
    rw [hj, List.mem_rotate, mem_dartsOf] at hxL
    exact hxL

/-- **The two white corners around a black corner with a crossing above it**: when the tree of a vertex of the state
agrees with a tree of the record holding a crossing directly above the corner leaf of `k`, the white corner `L k` ends
with the last near leg and the white corner `L⁻¹ k` starts with the first far leg. -/
theorem corner_sides {st : OState Dt} (hu : UInv Kt letters decs PM st) {u : VRec Dt} (hu₁ : u ∈ st.verts) {k : Dt}
    (hb : st.black k = true) {ws : WordProgram} {nm : Naming} {t : RTree} (hit : u.tree.items = (t.toCTree ws nm).items)
    {κ p : ℕ} {inv : Bool} (hcc : t.cornerCrossing (st.cname k) = some (κ, p, inv))
    (hpos : 0 < (crossWord ws p inv).length) :
    (st.seg (st.S.left k)).getLast? =
        some (Sum.inl ((names nm κ nearSide 0 (crossWord ws p inv).length).getLast?.getD 0)) ∧
      (st.seg (st.S.left⁻¹ k)).head? =
        some (Sum.inl ((names nm κ farSide 0 (crossWord ws p inv).length).head?.getD 0)) := by
  set n := (crossWord ws p inv).length with hn
  set near := names nm κ nearSide 0 n with hnear
  set far := names nm κ farSide 0 n with hfar
  have hnear0 : near ≠ [] := by
    intro h; have := length_names nm κ nearSide 0 n; rw [← hnear, h] at this; simp at this; omega
  have hfar0 : far ≠ [] := by
    intro h; have := length_names nm κ farSide 0 n; rw [← hfar, h] at this; simp at this; omega
  obtain ⟨⟨X, Y, hXY⟩, -, -⟩ := RTree.cornerCrossing_items ws nm _ t hcc
  rw [← hit, hu.items u hu₁] at hXY
  set c := st.cname k with hc
  -- the corner leaf of `k` occurs once in the contour
  have hcount : ((u.ds.map st.cornerItems).flatten).count (Sum.inr c) = 1 := by
    rw [← hu.items u hu₁, count_inr_eq, ← CTree.leaves_eq_items]
    have hnd : u.tree.leaves.Nodup := (List.nodup_flatMap.mp hu.leaves_nodup).1 u hu₁
    refine List.count_eq_one_of_mem hnd ?_
    have hmem : Sum.inr c ∈ u.tree.items := by
      rw [hu.items u hu₁, hXY]; simp
    rw [CTree.leaves_eq_items]
    exact List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
  -- `k` is a corner of the vertex
  have hk : k ∈ u.ds := by
    have hmem : Sum.inr c ∈ (u.ds.map st.cornerItems).flatten := by rw [hXY]; simp
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    unfold OState.cornerItems at hcl
    split at hcl
    · rename_i hbx
      rw [List.mem_singleton, Sum.inr.injEq] at hcl
      rw [hu.cname_inj x k hbx hb (hcl.symm.trans hc)] at hx
      exact hx
    · rename_i hbx
      obtain ⟨m, hm⟩ := hu.seg_legs x (by simpa using hbx) _ hcl
      exact absurd hm (by simp)
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hk
  have hci : st.cornerItems k = [Sum.inr c] := by simp [OState.cornerItems, hb, hc]
  have hflat : (u.ds.map st.cornerItems).flatten =
      (P.map st.cornerItems).flatten ++ Sum.inr c :: (Q.map st.cornerItems).flatten := by
    rw [hPQ, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, hci]; rfl
  have hx₁ : Sum.inr c ∉ (P.map st.cornerItems).flatten := by
    intro h
    have := hcount
    rw [hflat, List.count_append, List.count_cons_self] at this
    have := List.count_pos_iff.mpr h; omega
  have hx₂ : Sum.inr c ∉ X ++ near.map Sum.inl := by
    intro h
    rcases List.mem_append.mp h with h | h
    · have := hcount
      rw [hXY] at this
      simp only [List.count_append, List.count_cons_self] at this
      have := List.count_pos_iff.mpr h; omega
    · simp at h
  obtain ⟨hPX, hQY⟩ := split_unique (hflat.symm.trans hXY) hx₁ hx₂
  have hcyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu₁)
  rw [hPQ] at hcyc
  have hwL : st.black (st.S.left k) = false := by rw [black_left, hb]; rfl
  have hwR : st.black (st.S.left⁻¹ k) = false := by rw [black_left_inv, hb]; rfl
  constructor
  · -- the corner before `k`
    rcases List.eq_nil_or_concat P with hP | ⟨P', g, hP⟩
    · rw [hP] at hPX
      exact absurd (List.append_eq_nil_iff.mp hPX.symm).2 (by simpa using hnear0)
    · rw [List.concat_eq_append] at hP
      have hg : g = st.S.left k := by
        have h := IsCycleList.consec (A := u.root :: P') (B := Q) (by rw [hP] at hcyc; simpa using hcyc)
        rw [← h]; simp
      subst hg
      refine last_seg_of_contour st hwL (ds := P') (fun pre g' hpre => ?_) ?_
      · have h := IsCycleList.consec (A := u.root :: pre) (B := k :: Q)
          (by rw [hP, hpre] at hcyc; simpa using hcyc)
        have : g' = st.S.left (st.S.left k) := by rw [← h]; simp
        rw [this, black_left, hwL]; rfl
      · rw [← hP, hPX, List.getLast?_append_of_ne_nil _ (by simpa using hnear0)]
        obtain ⟨m, hm⟩ := List.getLast?_isSome.mpr hnear0 |> Option.isSome_iff_exists.mp
        rw [List.getLast?_map, hm]
        simp
  · -- the corner after `k`
    cases Q with
    | nil =>
      exact absurd (List.append_eq_nil_iff.mp hQY.symm).1 (by simpa using hfar0)
    | cons h Q' =>
      have hh : h = st.S.left⁻¹ k := by
        have h' := IsCycleList.consec (A := u.root :: P) (B := Q') (by simpa using hcyc)
        exact h'.symm
      subst hh
      refine head_seg_of_contour st hwR (ds := Q') (fun h₂ rest hr => ?_) ?_
      · rw [hr] at hcyc
        have h' := IsCycleList.consec (A := u.root :: P ++ [k]) (B := rest) (by simpa using hcyc)
        rw [← h', black_left_inv]
        show (!st.black (st.S.left⁻¹ k)) = true
        rw [hwR]; rfl
      · rw [hQY]
        obtain ⟨m, rest, hm⟩ := List.exists_cons_of_ne_nil hfar0
        have hm' : names nm κ farSide 0 (crossWord ws p inv).length = m :: rest := hm
        simp [hm', hm]

end SymPlGH.Paper.Section14Record
