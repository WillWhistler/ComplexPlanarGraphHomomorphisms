module

public import SymPlGH.Paper.Section14RecordMoveWLPResidual
public import SymPlGH.Paper.Section14RecordSubdivideRunInv
public import SymPlGH.Paper.Section14RecordSubdivideDenotesIff
public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeTrees
public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideRecords

/-!
# The cleared shape after the subdivision of an edge away from the leaf (proof of Lemma 14.11)

Subdividing the edge of a dart `j` of a cleared record, where neither `j` nor its paired dart `b` is a dart of the
leaf at `i` or the corner `P_z` of the hub, keeps the cleared shape at the leaf (`LeafShape`), the cleared tree of
the hub and its split, and the counts of the trees; the corner leaves and vertices stay half the darts.

* `Record.SubAway`: the darts `j` and `b` away from the leaf and the corners of the hub;
* `SubAway.leafShape`: **the cleared shape after the subdivision**;
* `fromMap_of_denotesE`: the dart code of a record that describes a state is read from a map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The dart code of a description -/

/-- **The dart code of a record that describes a state is read from a map.** -/
theorem fromMap_of_denotesE {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hD : DenotesE Kt K r nm e st) :
    r.graph.FromMap := by
  have hx : ∀ i (hi : i < r.graph.count), (e (e.symm ⟨i, hi⟩)).val = i := fun i hi => by simp
  have hL : ∀ x, r.graph.L (e x).val = (e (st.S.left x)).val := fun x => (hD.2.1.1 x).symm
  have hR : ∀ x, r.graph.R (e x).val = (e (st.S.right x)).val := fun x => (hD.2.1.2.1 x).symm
  have hS : ∀ x, st.C.shore x = r.graph.shore.getD (e x) false := hD.2.1.2.2.1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← hx i hi, hL]; exact (e _).isLt
  · rw [← hx i hi, hR]; exact (e _).isLt
  · rw [← hx i hi, ← hx j hj, hL, hL] at h
    have := st.S.left.injective (e.injective (Fin.ext h))
    rw [← hx i hi, ← hx j hj, this]
  · rw [← hx i hi, hR, hR, st.C.pairInvolutive]
  · rw [← hx i hi, hL, ← hS, ← hS, st.C.shoreAtVertex]
  · rw [← hx i hi, hR, ← hS, ← hS, st.C.shoreAcrossEdge]

/-! ## Lists -/

section Lists

theorem insAfter_cons_eq (j : ℕ) (ys : List ℕ) (z : ℕ) (l : List ℕ) :
    Subdivide.insAfter j ys (z :: l) = (if z = j then z :: ys else [z]) ++ Subdivide.insAfter j ys l := by
  simp only [Subdivide.insAfter, List.flatMap_cons]

/-- **The entry of a dart after the subdivision** is its entry before. -/
theorem subItems_idxOf (j n : ℕ) (x : ℕ) (hx₁ : x ≠ n + 1) (hx₃ : x ≠ n + 3) :
    ∀ (l : List ℕ) (its : List (List RItem)), x ∈ l →
      (Record.subItems j l its)[(Subdivide.insAfter j [n + 1, n + 3] l).idxOf x]? = its[l.idxOf x]?
  | [], _, h => absurd h List.not_mem_nil
  | z :: l, [], _ => by
    rcases l with _ | ⟨w, l⟩ <;> simp [Record.subItems]
  | z :: l, y :: ys, h => by
    rw [insAfter_cons_eq]
    by_cases hz : z = x
    · subst hz
      simp only [Record.subItems]
      split_ifs <;> simp
    · have hl : x ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm hz)
      have ih := subItems_idxOf j n x hx₁ hx₃ l ys hl
      rw [List.idxOf_cons_ne l hz]
      simp only [Record.subItems]
      by_cases hj : z = j
      · rw [if_pos hj, if_pos hj, List.cons_append, List.idxOf_cons_ne _ hz, List.cons_append,
          List.idxOf_cons_ne _ (Ne.symm hx₁), List.cons_append, List.idxOf_cons_ne _ (Ne.symm hx₃), List.nil_append]
        simpa using ih
      · rw [if_neg hj, if_neg hj, List.singleton_append, List.idxOf_cons_ne _ hz]
        simpa using ih

theorem find?_map_congr {α β : Type} (g : α → β) (p : β → Bool) (q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p (g a) = q a) → (l.map g).find? p = (l.find? q).map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, h a List.mem_cons_self]
    cases q a
    · exact find?_map_congr g p q l fun b hb => h b (List.mem_cons_of_mem _ hb)
    · rfl

end Lists

/-! ## The darts away from the leaf -/

/-- **The edge of `j` lies away from the leaf at `i`**: the record keeps its darts below its count and reads its
dart code from a map, and neither `j` nor its paired dart `b` is a dart of the leaf, the corner `P_z` of the hub, or
(for `b`) a mate of the leaf at the hub. -/
structure Record.SubAway (r : Record) (i j : ℕ) : Prop where
  fromMap : r.graph.FromMap
  dart : i < r.graph.count
  jlt : j < r.graph.count
  roots : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count
  i_j : i ≠ j
  i_b : i ≠ r.graph.R j
  L_j : r.graph.L i ≠ j
  L_b : r.graph.L i ≠ r.graph.R j
  ki_j : r.graph.leafKi i ≠ j
  ki_b : r.graph.leafKi i ≠ r.graph.R j
  R_b : r.graph.R i ≠ r.graph.R j
  RL_b : r.graph.R (r.graph.L i) ≠ r.graph.R j

namespace Record.SubAway

variable {r : Record} {i j : ℕ} (h : r.SubAway i j) (c : ℕ)
include h

theorem b_lt : r.graph.R j < r.graph.count := h.fromMap.R_lt _ h.jlt

theorem L_eq {x : ℕ} (hx : x < r.graph.count) : (r.subdivide j c).graph.L x = r.graph.L x := by
  show (r.subdivide j c).graph.left.getD x 0 = _
  rw [sub_left_getD, if_pos hx]; exact Record.subShift_lt (h.fromMap.L_lt x hx)

theorem R_eq {x : ℕ} (hx : x < r.graph.count) (hj : x ≠ j) (hb : x ≠ r.graph.R j) :
    (r.subdivide j c).graph.R x = r.graph.R x := by
  show (r.subdivide j c).graph.right.getD x 0 = _
  rw [sub_right_getD, if_pos hx, if_neg hj, if_neg (fun e => hb e.1)]
  exact Record.subShift_lt (h.fromMap.R_lt x hx)

theorem shaded_eq {x : ℕ} (hx : x < r.graph.count) :
    (r.subdivide j c).graph.shadedAt x = r.graph.shadedAt x := by
  show (r.subdivide j c).graph.shaded.getD x false = _
  rw [sub_shaded_getD, if_pos hx]; rfl

theorem shore_eq {x : ℕ} (hx : x < r.graph.count) :
    (r.subdivide j c).graph.shore.getD x false = r.graph.shore.getD x false := by
  rw [sub_shore_getD, if_pos hx]

theorem L_new (k : ℕ) (hk : k < 4) :
    (r.subdivide j c).graph.L (r.graph.count + k) = r.graph.count + [1, 0, 3, 2].getD k 0 := by
  show (r.subdivide j c).graph.left.getD _ 0 = _
  rw [sub_left_getD, if_neg (by omega), show r.graph.count + k - r.graph.count = k by omega]
  interval_cases k <;> rfl

theorem L_ge {x : ℕ} (hx : r.graph.count ≤ x) (hx' : x < r.graph.count + 4) :
    r.graph.count ≤ (r.subdivide j c).graph.L x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = r.graph.count + k := ⟨x - r.graph.count, by omega⟩
  rw [h.L_new c k (by omega)]
  omega

theorem Linv_eq {y : ℕ} (hy : y < r.graph.count) : (r.subdivide j c).graph.Linv y = r.graph.Linv y := by
  refine DartCode.Linv_eq _ (by show _ < r.graph.count + 4; have := h.fromMap.Linv_lt hy; omega) ?_ ?_
  · rw [h.L_eq c (h.fromMap.Linv_lt hy), h.fromMap.L_Linv hy]
  · intro j' hj' e
    by_cases hj : j' < r.graph.count
    · rw [h.L_eq c hj] at e
      rw [← e, h.fromMap.Linv_L hj]
    · have := h.L_ge c (by omega) (show j' < r.graph.count + 4 from hj')
      omega

theorem leafKi_eq : (r.subdivide j c).graph.leafKi i = r.graph.leafKi i := by
  unfold DartCode.leafKi
  rw [h.R_eq c h.dart h.i_j h.i_b, h.Linv_eq c (h.fromMap.R_lt _ h.dart)]

theorem leafR₂_eq : (r.subdivide j c).graph.leafR₂ i = r.graph.leafR₂ i := by
  unfold DartCode.leafR₂
  rw [h.L_eq c h.dart, h.R_eq c (h.fromMap.L_lt _ h.dart) h.L_j h.L_b]

theorem leafKeep_eq : (r.subdivide j c).graph.leafKeep i = r.graph.leafKeep i := by
  funext x
  unfold DartCode.leafKeep DartCode.leafGone
  rw [h.L_eq c h.dart, h.R_eq c h.dart h.i_j h.i_b, h.R_eq c (h.fromMap.L_lt _ h.dart) h.L_j h.L_b]

theorem vertexTreeAt_eq {x : ℕ} (hx : x < r.graph.count) :
    (r.subdivide j c).vertexTreeAt x = r.vertexTreeAt x := by
  unfold Record.vertexTreeAt
  show ((r.vertexTrees ++ [(r.graph.count + 1, RTree.equality .nil), (r.graph.count + 3, RTree.equality .nil)]).lookup x).getD
    _ = _
  rw [List.lookup_append]
  cases hl : r.vertexTrees.lookup x with
  | some t => rfl
  | none =>
    have h₁ : (x == r.graph.count + 1) = false := by simp; omega
    have h₃ : (x == r.graph.count + 3) = false := by simp; omega
    simp [List.lookup, h₁, h₃]

theorem stretchAt_eq {x : ℕ} (hx : x < r.graph.count) (hb : x ≠ r.graph.R j) :
    (r.subdivide j c).stretchAt x = r.stretchAt x := by
  unfold Record.stretchAt
  have : Record.subKey r.graph.count (r.subB j) x = x := by
    unfold Record.subKey; rw [if_neg (show x ≠ r.subB j from hb), Record.subShift_lt hx]
  rw [← lookup_subdivide_key (r := r) (j := j) (c := c) x, this]

theorem subStretchItems_eq {x : ℕ} (hx : x < r.graph.count) (hb : x ≠ r.graph.R j) :
    (r.subdivide j c).stretchItems x = r.stretchItems x := by
  have : Record.subKey r.graph.count (r.subB j) x = x := by
    unfold Record.subKey; rw [if_neg (show x ≠ r.subB j from hb), Record.subShift_lt hx]
  rw [← stretchItems_subdivide_key (r := r) (j := j) (c := c) x, this]

omit h in
theorem subFace_fst {n : ℕ} (j : ℕ) {f : List ℕ × List (List RItem) × ℕ} (hf : ∀ y ∈ f.1, y < n) :
    (Record.subFace n j f).1 = Subdivide.insAfter j [n + 1, n + 3] f.1 := by
  unfold Record.subFace
  rw [List.filter_eq_self.mpr fun y hy => by simpa using hf y hy]

omit h in
theorem mem_subFace {n : ℕ} (j : ℕ) {f : List ℕ × List (List RItem) × ℕ} (hf : ∀ y ∈ f.1, y < n) {x : ℕ}
    (hx : x < n) : x ∈ (Record.subFace n j f).1 ↔ x ∈ f.1 := by
  rw [subFace_fst j hf, Subdivide.mem_insAfter]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · exact .inl

omit h in
theorem subFaceWith_eq (hf : ∀ f ∈ r.faces, ∀ y ∈ f.1, y < r.graph.count) {x : ℕ} (hx : x < r.graph.count) :
    (r.subdivide j c).faceWith x = Record.subFace r.graph.count j (r.faceWith x) := by
  unfold Record.faceWith
  rw [faces_subdivide, find?_map_congr (Record.subFace r.graph.count j) _ (fun f => decide (x ∈ f.1)) r.faces
    (fun f hm => by simp only [decide_eq_decide]; exact mem_subFace j (hf f hm) hx)]
  cases r.faces.find? (fun f => decide (x ∈ f.1)) with
  | none => rfl
  | some f => rfl

omit h in
theorem subFace_snd {n : ℕ} (j : ℕ) {f : List ℕ × List (List RItem) × ℕ} (hf : ∀ y ∈ f.1, y < n) :
    (Record.subFace n j f).2.1 = Record.subItems j f.1 f.2.1 := by
  unfold Record.subFace
  rw [List.filter_eq_self.mpr fun y hy => by simpa using hf y hy]

theorem R_ne_R : r.graph.R i ≠ r.graph.R j := fun e => h.i_j (h.fromMap.R_inj h.dart h.jlt e)

theorem leafKi_lt : r.graph.leafKi i < r.graph.count := h.fromMap.Linv_lt (h.fromMap.R_lt _ h.dart)

theorem Rki_ne_R : r.graph.R (r.graph.leafKi i) ≠ r.graph.R j := fun e => h.ki_j (h.fromMap.R_inj h.leafKi_lt h.jlt e)

theorem leafR₂_lt : r.graph.leafR₂ i < r.graph.count := h.fromMap.R_lt _ (h.fromMap.L_lt _ h.dart)

theorem leafU_eq' : (r.subdivide j c).leafU i = r.leafU i := by
  unfold Record.leafU
  rw [h.leafR₂_eq c, h.vertexTreeAt_eq c h.leafR₂_lt]

theorem leafInterval_eq : (r.subdivide j c).leafInterval i = r.leafInterval i := by
  unfold Record.leafInterval
  rw [h.R_eq c h.dart h.i_j h.i_b, h.L_eq c h.dart, h.stretchAt_eq c (h.fromMap.R_lt _ h.dart) h.R_ne_R,
    h.stretchAt_eq c (h.fromMap.L_lt _ h.dart) h.L_b, h.shore_eq c h.dart, h.vertexTreeAt_eq c h.dart]

/-- **The cleared shape after the subdivision** of the edge of `j` away from the leaf. -/
theorem leafShape {K : RecordKit} {letters : List ℕ} (hS : LeafShape r i) (hI : StageInv K letters r)
    (hG : (r.subdivide j c).graph.FromMap) : LeafShape (r.subdivide j c) i := by
  have hf := hI.facesNodup.2.1
  have hn : (r.subdivide j c).graph.count = r.graph.count + 4 := rfl
  have hLi := h.fromMap.L_lt _ h.dart
  have hRi := h.fromMap.R_lt _ h.dart
  have hx₂ := h.leafR₂_lt
  have hki := h.leafKi_lt
  have hi := h.dart
  refine ⟨⟨hG, by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h.L_eq c h.dart]; exact hS.trees.leafL
  · show ((r.vertexTrees ++ [(r.graph.count + 1, RTree.equality .nil), (r.graph.count + 3, RTree.equality .nil)]).map
      Prod.fst).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨hS.trees.vertexKeys, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    have := h.roots v hv
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · rw [h.vertexTreeAt_eq c h.dart]; exact List.mem_append_left _ hS.trees.leafTree
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    rw [h.leafR₂_eq c]
    have hk := hI.stretchesKeyed.2 s' hs'
    obtain ⟨n₁, n₂⟩ := hS.trees.noStretch s' hs'
    unfold Record.subKey
    split_ifs
    · exact ⟨by omega, by omega⟩
    · rw [Record.subShift_lt hk]; exact ⟨n₁, n₂⟩
  · rw [h.leafKeep_eq c, h.leafKi_eq c, h.R_eq c hki h.ki_j h.ki_b, h.shaded_eq c (h.fromMap.R_lt _ hki)]
    exact hS.trees.keepBefore
  · rw [h.leafU_eq' c]
    have hB := hS.faces.bigon
    have hY := hS.faces.beyond
    have hfB := hf _ hB.1
    have hfY := hf _ hY.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Record.SubAway.subFaceWith_eq c hf h.dart]
      exact ⟨List.mem_map_of_mem hB.1, (Record.SubAway.mem_subFace j hfB h.dart).2 hB.2⟩
    · rw [h.leafKi_eq c, Record.SubAway.subFaceWith_eq c hf hki]
      exact ⟨List.mem_map_of_mem hY.1, (Record.SubAway.mem_subFace j hfY hki).2 hY.2.1,
        fun e => hY.2.2 ((Record.SubAway.mem_subFace j hfY h.dart).1 e)⟩
    · rw [Record.SubAway.subFaceWith_eq c hf h.dart, h.leafInterval_eq c, Record.SubAway.subFace_snd j hfB, subItems_flatten]
      exact hS.faces.bigonItems
    · obtain ⟨e, rest, h₁, h₂⟩ := hS.faces.farItem
      refine ⟨e, rest, ?_, ?_⟩
      · show ((r.subdivide j c).faceWith ((r.subdivide j c).graph.leafKi i)).2.1[
          ((r.subdivide j c).faceWith ((r.subdivide j c).graph.leafKi i)).1.idxOf
            ((r.subdivide j c).graph.leafKi i)]? = some e
        rw [h.leafKi_eq c, Record.SubAway.subFaceWith_eq c hf hki, Record.SubAway.subFace_snd j hfY, Record.SubAway.subFace_fst j hfY,
          subItems_idxOf j r.graph.count _ (by omega) (by omega) _ _ hY.2.1]
        exact h₁
      · show e.drop ((r.subdivide j c).stretchItems ((r.subdivide j c).graph.R
          ((r.subdivide j c).graph.leafKi i))).length = _
        rw [h.leafKi_eq c, h.R_eq c hki h.ki_j h.ki_b, h.subStretchItems_eq c (h.fromMap.R_lt _ hki) h.Rki_ne_R]
        exact h₂
  · intro f hf' hi x hx
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf'
    rw [h.leafKeep_eq c]
    rw [Record.SubAway.subFace_fst j (hf f₀ hf₀), Subdivide.mem_insAfter] at hx
    rcases hx with hx | ⟨-, hx⟩
    · exact hS.keep f₀ hf₀ (fun e => hi ((Record.SubAway.mem_subFace j (hf f₀ hf₀) h.dart).2 e)) x hx
    · have hLR := h.fromMap.R_lt _ hLi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold DartCode.leafKeep DartCode.leafGone
      rcases hx with rfl | rfl <;> simp <;> omega

end Record.SubAway

/-! ## The counts of the trees -/

section Counts

variable {r : Record} {j c : ℕ}

theorem subdivide_trees_sum (f : RTree → ℕ) (hf : f (.equality .nil) = 0) :
    ((r.subdivide j c).trees.map f).sum = (r.trees.map f).sum := by
  rw [trees_subdivide]
  simp [Record.trees, hf]

theorem subdivide_treeLeaves : (r.subdivide j c).treeLeaves = r.treeLeaves :=
  subdivide_trees_sum RTree.leaves rfl

theorem subdivide_treeCorners : (r.subdivide j c).treeCorners = r.treeCorners :=
  subdivide_trees_sum RTree.corners rfl

theorem subdivide_treeReadouts : (r.subdivide j c).treeReadouts = r.treeReadouts :=
  subdivide_trees_sum RTree.readouts rfl

theorem subdivide_treeCrossings : (r.subdivide j c).treeCrossings = r.treeCrossings :=
  subdivide_trees_sum RTree.crossings rfl

theorem subdivide_vertexTrees_length : (r.subdivide j c).vertexTrees.length = r.vertexTrees.length + 2 := by
  simp [Record.subdivide]

/-- **The corner leaves and vertices stay half the darts** after the subdivision. -/
theorem subdivide_cornerIdentity (h : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) :
    2 * ((r.subdivide j c).treeCorners + (r.subdivide j c).vertexTrees.length) = (r.subdivide j c).graph.count := by
  rw [subdivide_treeCorners, subdivide_vertexTrees_length, Record.subdivide_count]
  omega

end Counts

end SymPlGH.Paper.Section14Record
