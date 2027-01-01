module

public import SymPlGH.Paper.Section14RecordMoveShadedBounds
public import SymPlGH.Paper.Section14RecordMoveShadedApplies
public import SymPlGH.Paper.Section14RecordMoveShadedExtends
public import SymPlGH.Paper.Section14RecordMoveM2Geometry

/-!
# What the shaded bigon reads off a record of the run (Lemma 14.9(a), proof of Lemma 14.23)

A record that describes an unmarked open state, at a dart where the shaded bigon applies, has the shape that the
record operation reads (`SBShape`): the two vertices of the bigon have vertex trees, distinct entries, since their
darts lie on different shores; the corners after which the trees are re-rooted are black corners of the vertices, so
corner leaves unless they are roots; each vertex has a third dart, since otherwise the two faces across the bigon
would be one face, so the corners `P_x`, `Q_y` are corner leaves of the re-rooted trees, once each (the names of the
black corners are distinct); the hanging trees of the bigon are fringes, which have no corner leaf, and in normal
form; and the stretches on the four removed darts are those of the two edges of the bigon, the other two darts lying
in unshaded faces (`sbShape_of_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Corner leaves after re-rooting -/

theorem RForest.cornerNames_ofTrees_sb : ∀ ts : List RTree, (RForest.ofTrees ts).cornerNames = ts.flatMap RTree.cornerNames
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.cornerNames, RForest.cornerNames_ofTrees_sb ts]

theorem RForest.cornerNames_trees_sb : ∀ cs : RForest, cs.trees.flatMap RTree.cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.cornerNames, RForest.cornerNames_trees_sb rest]

mutual
/-- **Re-rooting at a corner leaf trades that leaf for the corner leaves of the attached part.** -/
theorem RTree.cornerNames_rerootIn_perm (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    ((t.rerootIn b k H).cornerNames ++ [k]).Perm (t.cornerNames ++ H.cornerNames)
  | .equality cs, H, hk => by
    have := RForest.cornerNames_rerootIn_perm b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.rerootIn, RTree.cornerNames] using this
  | .crossing key p inv c, H, hk => by
    have := RTree.cornerNames_rerootIn_perm b k c (.crossing (b + key) p (!inv) H)
      (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.rerootIn, RTree.cornerNames] using this
  | .readout _ _ _ _, _, hk => by simp [RTree.cornerNames] at hk
  | .corner c, H, hk => by
    have : k = c := by simpa [RTree.cornerNames] using hk
    subst this
    simp only [RTree.rerootIn, RTree.cornerNames]
    exact List.perm_append_comm

/-- Re-rooting at an equality tensor, with the legs already passed. -/
theorem RForest.cornerNames_rerootIn_perm (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames →
      ((RForest.rerootIn b k cs H pre).cornerNames ++ [k]).Perm
        (cs.cornerNames ++ H.cornerNames ++ pre.flatMap RTree.cornerNames)
  | .nil, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    split_ifs with hkt
    · refine (RTree.cornerNames_rerootIn_perm b k t _ hkt).trans ?_
      simp only [RTree.cornerNames, RForest.cornerNames_ofTrees_sb, List.flatMap_append, List.flatMap_cons,
        RForest.cornerNames_trees_sb, List.flatMap_reverse, RForest.cornerNames, List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine List.Perm.append_left _ ?_
      exact List.Perm.append_left _ ((List.reverse_perm _).trans (List.Perm.flatMap_left _ fun t _ => List.reverse_perm _))
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      refine (RForest.cornerNames_rerootIn_perm b k rest H (t :: pre) hkr).trans ?_
      simp only [RForest.cornerNames, List.flatMap_cons]
      exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
end

/-! ## Stretches on two darts -/

theorem sb_lookup_eq_none {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ}, a ∉ l.map Prod.fst → l.lookup a = none
  | [], _, _ => rfl
  | (k, c) :: l, a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (a == k) = false := by simpa using h.1
    simp only [List.lookup, hb]
    exact sb_lookup_eq_none h.2

theorem sb_lookup_cons_self {β : Type} (a : ℕ) (c : β) (l : List (ℕ × β)) : ((a, c) :: l).lookup a = some c := by
  simp [List.lookup]

theorem sb_lookup_cons_ne {β : Type} {a k : ℕ} (c : β) (l : List (ℕ × β)) (h : a ≠ k) :
    ((k, c) :: l).lookup a = l.lookup a := by
  have hb : (a == k) = false := by simpa using h
  simp only [List.lookup, hb]

/-- **The lists removed at two keys**: in a list with distinct keys, the entries whose keys are `a` or `b` give the
lists at `b` and `a`. -/
theorem filter_flatMap_perm_two {β : Type} (keep : ℕ → Bool) {a b : ℕ} (hab : a ≠ b) :
    ∀ l : List (ℕ × List β), (l.map Prod.fst).Nodup → (∀ s ∈ l, keep s.1 = false ↔ (s.1 = a ∨ s.1 = b)) →
      ((l.filter fun s => !keep s.1).flatMap Prod.snd).Perm ((l.lookup b).getD [] ++ (l.lookup a).getD [])
  | [], _, _ => by simp
  | (k, c) :: l, hnd, hk => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := filter_flatMap_perm_two keep hab l hnd.2 fun s hs => hk s (List.mem_cons_of_mem _ hs)
    have hk0 := hk (k, c) List.mem_cons_self
    simp only at hk0
    by_cases ha : k = a
    · subst ha
      have hkf : keep k = false := hk0.mpr (Or.inl rfl)
      rw [sb_lookup_eq_none hnd.1] at ih
      rw [List.filter_cons_of_pos (by simp [hkf]), List.flatMap_cons, sb_lookup_cons_self,
        sb_lookup_cons_ne _ _ (Ne.symm hab)]
      simp only [Option.getD_some, Option.getD_none, List.append_nil] at ih ⊢
      exact (ih.append_left c).trans List.perm_append_comm
    · by_cases hb : k = b
      · subst hb
        have hkf : keep k = false := hk0.mpr (Or.inr rfl)
        rw [sb_lookup_eq_none hnd.1] at ih
        rw [List.filter_cons_of_pos (by simp [hkf]), List.flatMap_cons, sb_lookup_cons_self,
          sb_lookup_cons_ne _ _ hab]
        simp only [Option.getD_some, Option.getD_none, List.nil_append] at ih ⊢
        exact ih.append_left c
      · have hkt : keep k = true := by
          cases h : keep k
          · exact absurd (hk0.mp h) (by tauto)
          · rfl
        rw [List.filter_cons_of_neg (by simp [hkt]), sb_lookup_cons_ne _ _ (Ne.symm hb),
          sb_lookup_cons_ne _ _ (Ne.symm ha)]
        exact ih

/-! ## The vertex found at a dart -/

section Translate

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem shore_of_sameCycle_left {st : OState Dt} {a b : Dt} (h : st.S.left.SameCycle a b) :
    st.C.shore a = st.C.shore b := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  subst hk
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, st.C.shoreAtVertex, ih]

/-- **The entry of the vertex trees that the shaded bigon finds at a dart** (`findIdx` of the vertex of the dart):
it exists, and it is the entry of the vertex record holding the dart, with its root dart and a matching tree. -/
theorem sb_findIdx_spec {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (y : Dt) :
    r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y))) < r.vertexTrees.length ∧
    ∃ v ∈ st.verts, y ∈ v.root :: v.ds ∧
      (e v.root).val = (r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y)))) (0, .equality .nil)).1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y)))) (0, .equality .nil)).2.toCTree r.program nm) := by
  obtain ⟨-, ⟨hL, -, -, -, -, ⟨vs, hvs, hF⟩, -⟩, -⟩ := hd
  set p : ℕ × RTree → Bool := fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y)) with hp
  obtain ⟨v, hv, hyv⟩ := uinv_vert_of_dart hu y
  have hlen := hF.length_eq
  have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hsv : st.S.left.SameCycle v.root y :=
    Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem List.mem_cons_self hyv)
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem (hvs.mem_iff.mpr hv)
  have hRi := (List.forall₂_iff_get.mp hF).2 i hi (hlen ▸ hi)
  have hex : ∃ w ∈ r.vertexTrees, p w = true := by
    refine ⟨_, List.getElem_mem (hlen ▸ hi), ?_⟩
    simp only [hp, decide_eq_true_eq]
    have := hRi.1
    simp only [List.get_eq_getElem] at this
    rw [← this, hvi]
    exact sameCycle_code_of_left e hL hsv
  have hlt : r.vertexTrees.findIdx p < r.vertexTrees.length := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have hpw : p r.vertexTrees[r.vertexTrees.findIdx p] = true := List.findIdx_getElem (w := hlt)
  have hget : r.vertexTrees.getD (r.vertexTrees.findIdx p) (0, .equality .nil) =
      r.vertexTrees[r.vertexTrees.findIdx p] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [hget]
  have hj : r.vertexTrees.findIdx p < vs.length := hlen ▸ hlt
  have hRj := (List.forall₂_iff_get.mp hF).2 _ hj hlt
  simp only [List.get_eq_getElem] at hRj
  have hv' : vs[r.vertexTrees.findIdx p] ∈ st.verts := hvs.mem_iff.mp (List.getElem_mem hj)
  have hf : ∀ z, r.graph.L (e z).val = (e (st.S.left z)).val := fun z => (hL z).symm
  have hsame : st.S.left.SameCycle vs[r.vertexTrees.findIdx p].root y := by
    have := hpw
    simp only [hp, decide_eq_true_eq] at this
    rw [← hRj.1] at this
    exact sameCycle_of_read' e hf this
  exact ⟨_, hv', uinv_mem_vert_of_sameCycle hu hv' hsame, hRj.1, hRj.2⟩

/-- The corner leaves of the tree of a vertex record are the names of the black corners of its darts other than the
root. -/
theorem sb_leaves_count {st : OState Dt} (hu : UInv Kt letters decs PM st) {v : VRec Dt} (hv : v ∈ st.verts)
    {w : Dt} (hw : st.black w = true) (hwv : w ∈ v.root :: v.ds) :
    v.tree.leaves.count (st.cname w) = if w = v.root then 0 else 1 := by
  have hnd : v.tree.leaves.Nodup := by
    have h := hu.leaves_nodup
    exact (List.nodup_flatMap.mp h).1 v hv
  have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hnd' := hcyc.nodup
  have hitems : ∀ k, k ∈ v.tree.leaves ↔ ∃ y ∈ v.ds, st.black y = true ∧ st.cname y = k := by
    intro k
    rw [CTree.leaves_eq_items, hu.items v hv, List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, hk⟩
      obtain ⟨y, hy, ha⟩ : ∃ y ∈ v.ds, a ∈ st.cornerItems y := by simpa using ha
      unfold OState.cornerItems at ha
      by_cases hb : st.black y = true
      · rw [_root_.if_pos hb] at ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact ⟨y, hy, hb, by simpa using hk⟩
      · rw [_root_.if_neg hb] at ha
        obtain ⟨n, rfl⟩ := hu.seg_legs y (by simpa using hb) a ha
        simp at hk
    · rintro ⟨y, hy, hb, rfl⟩
      refine ⟨Sum.inr (st.cname y), ?_, rfl⟩
      refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hy, ?_⟩
      simp [OState.cornerItems, hb]
  split_ifs with hroot
  · subst hroot
    refine List.count_eq_zero.mpr fun hm => ?_
    obtain ⟨y, hy, hb, hn⟩ := (hitems _).mp hm
    have := hu.cname_inj _ _ hb hw hn
    subst this
    exact (List.nodup_cons.mp hnd').1 hy
  · have hwd : w ∈ v.ds := (List.mem_cons.mp hwv).resolve_left hroot
    exact List.count_eq_one_of_mem hnd ((hitems _).mpr ⟨w, hwd, hw, rfl⟩)

end Translate

/-! ## The shape -/

section Shape

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem sb_count_one (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' j : ℕ)
    (hk : v.1 ≠ r' → c.sbCname r' ∈ v.2.cornerNames) (hrj : c.sbCname r' ≠ j)
    (hcount : v.2.cornerNames.count j = if c.sbCname v.1 = j then 0 else 1) (hroot : v.1 = r' → c.sbCname v.1 ≠ j) :
    (sbRerootAt c b v r').1.2.cornerNames.count j = 1 := by
  unfold sbRerootAt
  by_cases h : v.1 = r'
  · rw [_root_.if_pos h]
    rw [_root_.if_neg (hroot h)] at hcount
    exact hcount
  · rw [_root_.if_neg h]
    show (v.2.rerootIn b (c.sbCname r') (.corner (c.sbCname v.1))).cornerNames.count j = 1
    have hp := (RTree.cornerNames_rerootIn_perm b (c.sbCname r') v.2 (.corner (c.sbCname v.1)) (hk h)).count_eq j
    simp only [List.count_append, RTree.cornerNames, List.count_cons, List.count_nil, beq_iff_eq] at hp
    by_cases hv : c.sbCname v.1 = j
    · rw [_root_.if_pos hv] at hcount
      rw [_root_.if_neg hrj, _root_.if_pos hv] at hp
      omega
    · rw [_root_.if_neg hv] at hcount
      rw [_root_.if_neg hrj, _root_.if_neg hv] at hp
      omega

/-- **What the shaded bigon reads off a record that describes an unmarked state**, at a dart where it applies. -/
theorem sbShape_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedBigon d) : SBShape r d := by
  obtain ⟨y₁, hbig, hcol, -, he₁⟩ := bbAt_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, hC, hN, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  set y₂ := facePerm st.S y₁ with hy₂
  have he₂ : (e y₂).val = r.graph.sbE₂ d := by rw [hy₂, hF, he₁]; rfl
  have hyy : facePerm st.S y₂ = y₁ := hbig.1.second_to_first
  set P := st.S.right y₂ with hP
  set Q := st.S.right y₁ with hQ
  have heP : (e P).val = r.graph.sbP d := by rw [hP, hR, he₂]; rfl
  have heQ : (e Q).val = r.graph.sbQ d := by rw [hQ, hR, he₁]; rfl
  have hLP : st.S.left P = y₁ := hyy
  have h_lq : st.S.left Q = y₂ := rfl
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  set zx := st.S.left⁻¹ (st.S.left⁻¹ P) with hzx
  set zy := st.S.left⁻¹ (st.S.left⁻¹ Q) with hzy
  have hezx : (e zx).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by rw [← heP, hLinv, hLinv]
  have hezy : (e zy).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by rw [← heQ, hLinv, hLinv]
  -- colours
  have hcol₂ : st.C.faceColour y₂ = true := by rw [hy₂, st.C.colourAtFace]; exact hcol
  have hbP : st.black P = true := by unfold OState.black; rw [hLP]; exact hcol
  have hbQ : st.black Q = true := by unfold OState.black; rw [h_lq]; exact hcol₂
  have hwhite : ∀ z, st.black z = true → st.black (st.S.left⁻¹ (st.S.left⁻¹ z)) = true := by
    intro z hz
    unfold OState.black at hz ⊢
    rw [show st.S.left (st.S.left⁻¹ (st.S.left⁻¹ z)) = st.S.left⁻¹ z by simp]
    have h1 := st.C.colour_at_next_vertex (st.S.left⁻¹ z)
    rw [show st.S.left (st.S.left⁻¹ z) = z by simp] at h1
    rw [st.C.colour_at_next_vertex z, h1] at hz
    simpa using hz
  have hbzx : st.black zx = true := hwhite P (by unfold OState.black; rw [hLP]; exact hcol) |> fun h => by
    have : st.black (st.S.left⁻¹ (st.S.left⁻¹ P)) = true := h
    exact this
  have hbzy : st.black zy = true := hwhite Q hbQ
  -- the vertices
  obtain ⟨hix, vx, hvx, hy₁vx, hrx, hMx⟩ := sb_findIdx_spec hd hu y₁
  obtain ⟨hiy, vy, hvy, hy₂vy, hry, hMy⟩ := sb_findIdx_spec hd hu y₂
  have hixe : (r.sbParts d).ix = r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y₁))) := by
    show r.vertexTrees.findIdx _ = _
    rw [he₁]
  have hiye : (r.sbParts d).iy = r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y₂))) := by
    show r.vertexTrees.findIdx _ = _
    rw [he₂]
  rw [← hixe] at hix hrx hMx
  rw [← hiye] at hiy hry hMy
  have hcycx : IsCycleList st.S.left⁻¹ (vx.root :: vx.ds) :=
    hu.records.vertCycle (vx.root, vx.ds) (List.mem_map.mpr ⟨vx, hvx, rfl⟩)
  have hcycy : IsCycleList st.S.left⁻¹ (vy.root :: vy.ds) :=
    hu.records.vertCycle (vy.root, vy.ds) (List.mem_map.mpr ⟨vy, hvy, rfl⟩)
  have memx : ∀ z, st.S.left.SameCycle y₁ z → z ∈ vx.root :: vx.ds := fun z hz =>
    hcycx.mem_of_sameCycle hy₁vx (Equiv.Perm.sameCycle_inv.mpr hz)
  have memy : ∀ z, st.S.left.SameCycle y₂ z → z ∈ vy.root :: vy.ds := fun z hz =>
    hcycy.mem_of_sameCycle hy₂vy (Equiv.Perm.sameCycle_inv.mpr hz)
  have sPx : st.S.left.SameCycle y₁ P := ⟨-1, by rw [← hLP]; simp⟩
  have sQy : st.S.left.SameCycle y₂ Q := ⟨-1, by rw [← h_lq]; simp⟩
  have s1 : ∀ z, st.S.left.SameCycle z (st.S.left⁻¹ z) := fun z => ⟨-1, by simp [zpow_neg]⟩
  have sZx : st.S.left.SameCycle y₁ zx := (sPx.trans (s1 _)).trans (s1 _)
  have sZy : st.S.left.SameCycle y₂ zy := (sQy.trans (s1 _)).trans (s1 _)
  have hroots_black : ∀ v ∈ st.verts, st.black v.root = true := fun v hv =>
    hu.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  -- the leaves of the vertex trees
  have hleafx : ∀ w, st.black w = true → st.S.left.SameCycle y₁ w →
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames.count (r.graph.sbCname (e w).val) =
        if w = vx.root then 0 else 1 := by
    intro w hw hs
    rw [← RTree.leaves_toCTree r.program nm, ← hMx.1.leaves]
    unfold DartCode.sbCname
    rw [← hN w hw]
    exact sb_leaves_count hu hvx hw (memx w hs)
  have hleafy : ∀ w, st.black w = true → st.S.left.SameCycle y₂ w →
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames.count (r.graph.sbCname (e w).val) =
        if w = vy.root then 0 else 1 := by
    intro w hw hs
    rw [← RTree.leaves_toCTree r.program nm, ← hMy.1.leaves]
    unfold DartCode.sbCname
    rw [← hN w hw]
    exact sb_leaves_count hu hvy hw (memy w hs)
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hcn : ∀ a b : Dt, st.black a = true → st.black b = true →
      r.graph.sbCname (e a).val = r.graph.sbCname (e b).val → a = b := by
    intro a b ha hb h
    unfold DartCode.sbCname at h
    rw [← hN a ha, ← hN b hb] at h
    exact hu.cname_inj a b ha hb h
  -- the third darts
  have hthird_x : zx ≠ P := by
    intro h
    apply hbig.2.2
    have h' : st.S.left y₁ = P := by
      have : st.S.left (st.S.left zx) = st.S.left (st.S.left P) := by rw [h]
      rw [hzx] at this
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      rw [← hLP]; exact this.symm
    refine ⟨1, ?_⟩
    show (facePerm st.S ^ (1 : ℤ)) Q = st.S.right y₂
    simp only [zpow_one]
    show st.S.left (st.S.right (st.S.right y₁)) = _
    rw [st.C.pairInvolutive y₁, h']
  have hthird_y : zy ≠ Q := by
    intro h
    apply hbig.2.2
    have h' : st.S.left y₂ = Q := by
      have : st.S.left (st.S.left zy) = st.S.left (st.S.left Q) := by rw [h]
      rw [hzy] at this
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      rw [← h_lq]; exact this.symm
    refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    show (facePerm st.S ^ (1 : ℤ)) (st.S.right y₂) = Q
    simp only [zpow_one]
    show st.S.left (st.S.right (st.S.right y₂)) = _
    rw [st.C.pairInvolutive y₂, h']
  have hroot_cn : ∀ v ∈ st.verts, ∀ (i : ℕ), (e v.root).val = (r.vertexTrees.getD i (0, .equality .nil)).1 →
      r.graph.sbCname (r.vertexTrees.getD i (0, .equality .nil)).1 = r.graph.sbCname (e v.root).val := by
    intro v _ i h; rw [h]
  have hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames := by
    intro hne
    have hne' : zx ≠ vx.root := fun h => hne (by rw [← hrx, ← hezx, h])
    have := hleafx zx hbzx sZx
    rw [_root_.if_neg hne', hezx] at this
    exact List.count_pos_iff.mp (by omega)
  have hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
      r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames := by
    intro hne
    have hne' : zy ≠ vy.root := fun h => hne (by rw [← hry, ← hezy, h])
    have := hleafy zy hbzy sZy
    rw [_root_.if_neg hne', hezy] at this
    exact List.count_pos_iff.mp (by omega)
  -- the corner counts after re-rooting
  have cnt : ∀ (v : VRec Dt) (i : ℕ) (z w : Dt), (e v.root).val = (r.vertexTrees.getD i (0, .equality .nil)).1 →
      st.black v.root = true → st.black z = true → st.black w = true → z ≠ w →
      ((r.vertexTrees.getD i (0, .equality .nil)).1 ≠ (e z).val →
        r.graph.sbCname (e z).val ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.cornerNames) →
      (r.vertexTrees.getD i (0, .equality .nil)).2.cornerNames.count (r.graph.sbCname (e w).val) =
        (if w = v.root then 0 else 1) →
      (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD i (0, .equality .nil)) (e z).val).1.2.cornerNames.count
        (r.graph.sbCname (e w).val) = 1 := by
    intro v i z w hroot hbr hbz hbw hzw hk hc
    refine sb_count_one r.graph r.sbKeyBound _ _ _ hk (fun h => hzw (hcn z w hbz hbw h)) ?_ ?_
    · rw [hc, ← hroot]
      by_cases hwr : w = v.root
      · rw [_root_.if_pos hwr, _root_.if_pos (by rw [hwr])]
      · rw [_root_.if_neg hwr, _root_.if_neg (fun h => hwr (hcn w v.root hbw hbr h.symm))]
    · intro h h'
      rw [← hroot] at h h'
      have := hinj _ _ h
      subst this
      exact hzw (hcn _ w hbr hbw h')
  refine ⟨hix, hiy, ?_, hrootX, hrootY, ?_, ?_, ?_, ?_, ?_⟩
  · -- distinct vertices
    intro hxy
    have hroot : vx.root = vy.root := hinj _ _ (by rw [hrx, hry, hxy])
    have hv := uinv_vert_unique hu hvx hvy List.mem_cons_self (by rw [hroot]; exact List.mem_cons_self)
    subst hv
    have h₁ : st.S.left.SameCycle vx.root y₁ :=
      Equiv.Perm.sameCycle_inv.mp (hcycx.sameCycle_of_mem List.mem_cons_self hy₁vx)
    have h₂ : st.S.left.SameCycle vx.root y₂ :=
      Equiv.Perm.sameCycle_inv.mp (hcycx.sameCycle_of_mem List.mem_cons_self hy₂vy)
    have hs := shore_of_sameCycle_left (h₁.symm.trans h₂)
    rw [hy₂, st.C.shore_at_next_face] at hs
    cases h : st.C.shore y₁ <;> simp [h] at hs
  · show (sbRerootAt r.graph r.sbKeyBound _ _).1.2.cornerNames.count _ = 1
    rw [← hezx, ← heP]
    refine cnt vx _ zx P hrx (hroots_black vx hvx) hbzx hbP hthird_x ?_ (hleafx P hbP sPx)
    rw [hezx]; exact hrootX
  · show (sbRerootAt r.graph r.sbKeyBound _ _).1.2.cornerNames.count _ = 1
    rw [← hezy, ← heQ]
    refine cnt vy _ zy Q hry (hroots_black vy hvy) hbzy hbQ hthird_y ?_ (hleafy Q hbQ sQy)
    rw [hezy]; exact hrootY
  · -- the hanging trees have no corner leaf
    intro g hg
    have hfree : ∀ y : Dt, ∀ g ∈ (r.stretches.lookup (e y).val).getD [], g.2.corners = 0 := by
      intro y g hg
      obtain ⟨f, hf, hR⟩ := exists_forall₂_left_of_mem (hFr y) g hg
      have h0 := (hu.fringe_ok y f hf).1
      rw [RTree.corners_eq_length, ← RTree.leaves_toCTree r.program nm, ← hR.2.1.leaves, h0]
      rfl
    rcases List.mem_append.mp hg with hg | hg
    · have : (r.sbParts d).J = (r.stretches.lookup (e y₂).val).getD [] := by rw [he₂]; rfl
      rw [this] at hg; exact hfree y₂ g hg
    · have : (r.sbParts d).I = (r.stretches.lookup (e y₁).val).getD [] := by rw [he₁]; rfl
      rw [this] at hg; exact hfree y₁ g hg
  · -- the hanging trees are in normal form
    intro g hg
    have hnorm : ∀ i : ℕ, ∀ g ∈ (r.stretches.lookup i).getD [], g.2.Normal := by
      intro i g hg
      cases hl : r.stretches.lookup i with
      | none => rw [hl] at hg; simp at hg
      | some l =>
        rw [hl] at hg
        exact hrun.normal.2 _ (mem_of_lookup' hl) g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hnorm _ g hg
    · exact hnorm _ g hg
  · -- the removed stretches
    have hne : r.graph.sbE₁ d ≠ r.graph.sbE₂ d := by
      rw [← he₁, ← he₂]
      intro h
      exact hbig.1.1 (hinj _ _ h)
    refine filter_flatMap_perm_two (ubKeep r.graph d) hne r.stretches hrun.stretchesKeyed.1 fun s hs => ?_
    obtain ⟨hdlt, hFF, hFne, -, -, -⟩ := ha
    have hsh := hrun.stretchesShaded s hs
    have hslt := hrun.stretchesKeyed.2 s hs
    have hpair : ({r.graph.sbE₁ d, r.graph.sbE₂ d} : Set ℕ) = {d, r.graph.F d} := by
      unfold DartCode.sbE₂ DartCode.sbE₁
      split
      · rw [hFF]; exact Set.pair_comm _ _
      · rfl
    -- the darts across the two edges lie in unshaded faces
    have hRw : ∀ z : Dt, r.graph.shaded.getD (r.graph.R (e z).val) false = !(st.C.faceColour z) := by
      intro z
      show r.graph.shaded.getD (r.graph.right.getD (e z) 0) false = _
      rw [← hR, ← hC, st.C.colourAcrossEdge]
    let yd := e.symm ⟨d, hdlt⟩
    have hyd : (e yd).val = d := by simp [yd]
    have hFd : r.graph.F d = (e (facePerm st.S yd)).val := by rw [hF, hyd]
    have hcolset : ∀ z : Dt, (e z).val = r.graph.sbE₁ d ∨ (e z).val = r.graph.sbE₂ d → st.C.faceColour z = true := by
      intro z hz
      rcases hz with hz | hz
      · rw [← he₁] at hz; rw [hinj _ _ hz]; exact hcol
      · rw [← he₂] at hz; rw [hinj _ _ hz]; exact hcol₂
    have hdset : d = r.graph.sbE₁ d ∨ d = r.graph.sbE₂ d := by
      have : d ∈ ({r.graph.sbE₁ d, r.graph.sbE₂ d} : Set ℕ) := by rw [hpair]; simp
      simpa using this
    have hFset : r.graph.F d = r.graph.sbE₁ d ∨ r.graph.F d = r.graph.sbE₂ d := by
      have : r.graph.F d ∈ ({r.graph.sbE₁ d, r.graph.sbE₂ d} : Set ℕ) := by rw [hpair]; simp
      simpa using this
    have hRd : s.1 ≠ r.graph.R d := by
      intro h
      rw [h, ← hyd, hRw, hcolset yd (by rw [hyd]; exact hdset)] at hsh
      exact Bool.false_ne_true hsh
    have hRFd : s.1 ≠ r.graph.R (r.graph.F d) := by
      intro h
      rw [h, hFd, hRw, hcolset _ (by rw [← hFd]; exact hFset)] at hsh
      exact Bool.false_ne_true hsh
    rw [Bool.eq_false_iff, ne_eq, ubKeep_iff]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      apply h
      refine ⟨fun h' => ?_, fun h' => ?_, hRd, hRFd⟩
      · rcases hdset with h₁ | h₁ <;> [exact hc.1 (h'.trans h₁); exact hc.2 (h'.trans h₁)]
      · rcases hFset with h₁ | h₁ <;> [exact hc.1 (h'.trans h₁); exact hc.2 (h'.trans h₁)]
    · rintro (h | h) ⟨h₁, h₂, -, -⟩
      · rcases hdset with h' | h' <;> rcases hFset with h'' | h''
        · exact hFne (h''.trans h'.symm)
        · exact h₁ (h.trans h'.symm)
        · exact h₂ (h.trans h''.symm)
        · exact hFne (h''.trans h'.symm)
      · rcases hdset with h' | h' <;> rcases hFset with h'' | h''
        · exact hFne (h''.trans h'.symm)
        · exact h₂ (h.trans h''.symm)
        · exact h₁ (h.trans h'.symm)
        · exact hFne (h''.trans h'.symm)

end Shape

end SymPlGH.Paper.Section14Record
