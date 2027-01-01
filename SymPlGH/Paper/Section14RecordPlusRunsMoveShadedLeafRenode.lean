module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenodeCrossings

/-!
# The runs of the shaded doubled leaf: the fresh crossings of `V` re-noded (Lemma
14.39(d))

From the record with the box regrouped along its output list (`Record.slRegrouped`) to the record after the box with
the expressions of the cups (`Record.slRenoded`): the fresh crossing of the entry `j` of `V`, on the node of the item
`j` of the closed tree `tu₀` of the leaf, its near side reading as the contour of `tu₀` says, is put by the inverse
passage on the node of the dual string of the entry (`Record.slNV`: the node itself when the contour reads it as a
dual, a dual written after the regrouped box otherwise), read from the other side: the face `W` reads its far side,
the box face its near side. This is the re-noding of fresh crossings (`Record.renoded_runLink`), and it keeps the runs
of the diagram (`Record.slRegrouped_runLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The nodes of the regrouped block -/

theorem slRegroupNodes_len_rn : ∀ (ws : WordProgram) (l : List (ℕ × Bool)), (slRegroupNodes ws l).1.length = l.length
  | _, [] => rfl
  | ws, x :: xs => by simp [slRegroupNodes, slRegroupNodes_len_rn _ xs]

theorem slNearNode_snd_len (ws : WordProgram) (p : ℕ) (b : Bool) : ws.length ≤ (slNearNode ws p b).2.length := by
  unfold slNearNode; split <;> simp

/-- **An entry of the regrouped block**: the node of the entry when the entry is read as a dual, else a dual of it
written after the program. -/
theorem slRegroupNodes_entry : ∀ (ws : WordProgram) (l : List (ℕ × Bool)) (j : ℕ), j < l.length →
    ((l.getD j (0, false)).2 = true ∧ (slRegroupNodes ws l).1.getD j 0 = (l.getD j (0, false)).1) ∨
    ((l.getD j (0, false)).2 = false ∧ ws.length ≤ (slRegroupNodes ws l).1.getD j 0 ∧
      (slRegroupNodes ws l).1.getD j 0 < (slRegroupNodes ws l).2.length ∧
      (slRegroupNodes ws l).2.getD ((slRegroupNodes ws l).1.getD j 0) .empty = .dual (l.getD j (0, false)).1)
  | _, [], _, h => absurd h (by simp)
  | ws, x :: xs, 0, _ => by
    obtain ⟨more, hm⟩ := slRegroupNodes_prog (slNearNode ws x.1 x.2).2 xs
    obtain ⟨a, b⟩ := x
    cases b with
    | true => left; simp [slRegroupNodes, slNearNode]
    | false =>
      right
      simp only [slRegroupNodes, slNearNode, Bool.false_eq_true, ite_false] at hm ⊢
      refine ⟨rfl, le_refl _, by rw [hm]; simp, ?_⟩
      rw [hm]
      simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_right (le_refl _)]
      simp
  | ws, x :: xs, j + 1, h => by
    have ih := slRegroupNodes_entry (slNearNode ws x.1 x.2).2 xs j (by simpa using h)
    have hl := slNearNode_snd_len ws x.1 x.2
    simp only [slRegroupNodes, List.getD_cons_succ]
    rcases ih with ih | ⟨h1, h2, h3, h4⟩
    · exact .inl ih
    · exact .inr ⟨h1, by omega, h3, h4⟩

/-- **The duals written for the regrouped block are distinct**: later entries get later nodes. -/
theorem slRegroupNodes_fresh_lt : ∀ (ws : WordProgram) (l : List (ℕ × Bool)) (j j' : ℕ), j < j' → j' < l.length →
    (l.getD j (0, false)).2 = false → (l.getD j' (0, false)).2 = false →
    (slRegroupNodes ws l).1.getD j 0 < (slRegroupNodes ws l).1.getD j' 0
  | _, [], _, _, _, h, _, _ => absurd h (by simp)
  | ws, x :: xs, 0, j' + 1, _, h, hx, hy => by
    have e := slRegroupNodes_entry (slNearNode ws x.1 x.2).2 xs j' (by simpa using h)
    simp only [List.getD_cons_succ] at hy
    simp only [List.getD_cons_zero] at hx
    rcases e with ⟨e1, -⟩ | ⟨-, e2, -⟩
    · rw [hy] at e1; cases e1
    · simp only [slRegroupNodes, List.getD_cons_zero, List.getD_cons_succ]
      obtain ⟨a, b⟩ := x
      simp only at hx
      subst hx
      simp only [slNearNode, Bool.false_eq_true, ite_false, List.length_append, List.length_singleton] at e2 ⊢
      omega
  | ws, x :: xs, j + 1, j' + 1, hjj, h, hx, hy => by
    simp only [slRegroupNodes, List.getD_cons_succ] at hx hy ⊢
    exact slRegroupNodes_fresh_lt _ xs j j' (by omega) (by simpa using h) hx hy
  | _, _ :: _, _, 0, hjj, _, _, _ => absurd hjj (by omega)

/-! ## The contour of a tree read by its passages -/

mutual
/-- **The contour of a tree is the nodes of its items with their reading**, when the record looks up the passages of
its crossings. -/
theorem RTree.contour_eq_sideDual (T : Record) : ∀ t : RTree,
    (∀ x ∈ t.crossingsKI, (Record.crossingInvs T).lookup x.1 = some x.2) →
    t.contour = t.ritems.map fun it => (it.node, Record.sideDual T it.key it.sideCode)
  | .equality cs, h => by
    simp only [RTree.contour, RTree.ritems]
    exact RForest.contour_eq_sideDual T cs (fun x hx => h x (by simpa [RTree.crossingsKI] using hx))
  | .crossing k p b c, h => by
    have hk : (Record.crossingInvs T).lookup k = some b := h (k, b) (by simp [RTree.crossingsKI])
    obtain ⟨s0, s1⟩ := sideDual_of_lookup hk
    have ih := RTree.contour_eq_sideDual T c (fun x hx => h x (by simp [RTree.crossingsKI, hx]))
    have c0 : (⟨k, some false, p⟩ : RItem).sideCode = 0 := rfl
    have c1 : (⟨k, some true, p⟩ : RItem).sideCode = 1 := rfl
    simp only [RTree.contour, RTree.ritems, List.map_cons, List.map_append, List.map_nil, c0, c1, s0, s1, ih]
  | .readout k _ p _, _ => by
    have : Record.sideDual T k readSide = false := by
      unfold Record.sideDual readSide; cases (Record.crossingInvs T).lookup k <;> rfl
    simp [RTree.contour, RTree.ritems, RItem.sideCode, this]
  | .corner _, _ => by simp [RTree.contour, RTree.ritems]
theorem RForest.contour_eq_sideDual (T : Record) : ∀ cs : RForest,
    (∀ x ∈ cs.crossingsKI, (Record.crossingInvs T).lookup x.1 = some x.2) →
    cs.contour = cs.ritems.map fun it => (it.node, Record.sideDual T it.key it.sideCode)
  | .nil, _ => by simp [RForest.contour, RForest.ritems]
  | .cons t rest, h => by
    simp only [RForest.contour, RForest.ritems, List.map_append]
    rw [RTree.contour_eq_sideDual T t (fun x hx => h x (by simp [RForest.crossingsKI, hx])),
      RForest.contour_eq_sideDual T rest (fun x hx => h x (by simp [RForest.crossingsKI, hx]))]
end

mutual
/-- The items of a tree are sides of its crossings or its readout leaves. -/
theorem RTree.ritem_node_mem : ∀ (t : RTree) (it : RItem), it ∈ t.ritems →
    (it.key, it.node) ∈ t.crossingsKN ∨ ∃ d, (it.key, it.node, d) ∈ t.readoutsKND
  | .equality cs, it, h => by
    simpa [RTree.crossingsKN, RTree.readoutsKND] using RForest.ritem_node_mem cs it (by simpa [RTree.ritems] using h)
  | .crossing k p b c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h
    · exact .inl (by simp [RTree.crossingsKN])
    · rcases RTree.ritem_node_mem c it h with h | ⟨d, h⟩
      · exact .inl (by simp [RTree.crossingsKN, h])
      · exact .inr ⟨d, by simpa [RTree.readoutsKND] using h⟩
    · exact .inl (by simp [RTree.crossingsKN])
    · simp at h
  | .readout k _ p d, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h
    exact .inr ⟨d, by simp [RTree.readoutsKND]⟩
  | .corner _, it, h => by simp [RTree.ritems] at h
theorem RForest.ritem_node_mem : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems →
    (it.key, it.node) ∈ cs.crossingsKN ∨ ∃ d, (it.key, it.node, d) ∈ cs.readoutsKND
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · rcases RTree.ritem_node_mem t it h with h | ⟨d, h⟩
      · exact .inl (by simp [RForest.crossingsKN, h])
      · exact .inr ⟨d, by simp [RForest.readoutsKND, h]⟩
    · rcases RForest.ritem_node_mem rest it h with h | ⟨d, h⟩
      · exact .inl (by simp [RForest.crossingsKN, h])
      · exact .inr ⟨d, by simp [RForest.readoutsKND, h]⟩
end

/-! ## Lists -/

theorem mem_set_snd_rn {β : Type} : ∀ (l : List (ℕ × β)) (i a : ℕ) (x y t : β),
    t ∈ (l.set i (a, x)).map Prod.snd → t = x ∨ t ∈ (l.set i (a, y)).map Prod.snd
  | [], _, _, _, _, _, h => by simp at h
  | c :: l, 0, a, x, y, t, h => by
    simp only [List.set_cons_zero, List.map_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inr h)
  | c :: l, i + 1, a, x, y, t, h => by
    simp only [List.set_cons_succ, List.map_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inr (.inl h)
    · rcases mem_set_snd_rn l i a x y t h with h | h
      · exact .inl h
      · exact .inr (.inr h)

theorem zip_range_map_rn (f : ℕ → ℕ) (l : List ℕ) :
    ((List.range l.length).map f).zip l = (List.range l.length).map fun j => (f j, l.getD j 0) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self] at h1
    simp [List.getElem_zip, List.getElem?_eq_getElem h1]

theorem mem_faceReading_rn {F : List ℕ × List (List RItem) × ℕ} {it : RItem} :
    it ∈ Record.faceReading F ↔ it ∈ F.2.1.flatten := by
  unfold Record.faceReading
  simp only [List.mem_flatten, List.mem_reverse]

namespace Record

section Renode

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- The vertex trees before the fresh crossings of `V`. -/
abbrev slRnA : List (ℕ × RTree) := (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d

/-- **The fresh crossings of `V` to be re-noded**: the key, the node and the reading of the item `j` of `tu₀`, and the
node of the dual string of the entry `j` of `V`. -/
def slRnEs : List (ℕ × ℕ × Bool × ℕ) :=
  (List.range (r.slNV₀ d)).map fun j => (r.slBoxKf ops R d j, (tItem (r.slTu₀ d) j).node,
    Record.sideDual (r.slTreeRec ops R d) (tItem (r.slTu₀ d) j).key (tItem (r.slTu₀ d) j).sideCode,
    (r.slNV ops scale d N).1.getD j 0)

theorem slNV_len : (r.slNV ops scale d N).1.length = r.slNV₀ d := slRegroupNodes_len_rn _ _

theorem slBoxPs_eq : r.slBoxPs ops scale R d N =
    (List.range (r.slNV₀ d)).map fun j => (r.slBoxKf ops R d j, (r.slNV ops scale d N).1.getD j 0) := by
  unfold slBoxPs
  have := zip_range_map_rn (r.slFreshKey ops R d + ·) (r.slNV ops scale d N).1
  rw [this, slNV_len]
  rfl

theorem slRnEs_keys : (r.slRnEs ops scale R d N).map Prod.fst = (r.slBoxPs ops scale R d N).map Prod.fst := by
  rw [slBoxPs_eq]; simp [slRnEs, List.map_map, Function.comp_def]

theorem slRnEs_keys_nodup : ((r.slRnEs ops scale R d N).map Prod.fst).Nodup := by
  simp only [slRnEs, List.map_map, Function.comp_def, slBoxKf]
  exact (List.nodup_range).map (fun a b h => by simpa using h)

theorem slRnEs_mem {e : ℕ × ℕ × Bool × ℕ} (he : e ∈ r.slRnEs ops scale R d N) :
    ∃ j, j < r.slNV₀ d ∧ e = (r.slBoxKf ops R d j, (tItem (r.slTu₀ d) j).node,
      Record.sideDual (r.slTreeRec ops R d) (tItem (r.slTu₀ d) j).key (tItem (r.slTu₀ d) j).sideCode,
      (r.slNV ops scale d N).1.getD j 0) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem slRegrouped_vt : (r.slRegrouped ops scale R d N).vertexTrees =
    r.slRnA d ++ (r.slRnEs ops scale R d N).map rnOldTree := by
  show _ ++ _ = _
  simp only [slRnEs, List.map_map, Record.freshTrees]
  rfl

/-- The lookup of a fresh key of `V` among the new nodes. -/
theorem slRn_lookup {j : ℕ} (hj : j < r.slNV₀ d) :
    ((r.slRnEs ops scale R d N).map fun e => (e.1, e.2.2.2)).lookup (r.slBoxKf ops R d j) =
      some ((r.slNV ops scale d N).1.getD j 0) := by
  refine lookup_some_rn ?_ ?_
  · rw [List.map_map]; exact slRnEs_keys_nodup ops scale r R d N
  · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩

theorem slRn_fix {it : RItem} (hk : it.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst) :
    renodeItem (r.slRnEs ops scale R d N) it = it := by
  have hl : ((r.slRnEs ops scale R d N).map fun e => (e.1, e.2.2.2)).lookup it.key = none := by
    refine lookup_none_rn ?_
    rw [List.map_map]
    have := slRnEs_keys ops scale r R d N
    simp only [Function.comp_def] at this ⊢
    rw [this]; exact hk
  unfold renodeItem; rw [hl]

theorem slRn_VNear : (r.slVNear ops R d).map (renodeItem (r.slRnEs ops scale R d N)) =
    slFarIts (r.slBoxPs ops scale R d N) := by
  rw [slBoxPs_eq]
  unfold slVNear slFarIts
  simp only [List.map_map]
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply, renodeItem, slRn_lookup ops scale r R d N (List.mem_range.mp hj)]
  rfl

theorem slRn_VFar : (r.slVFar ops R d).map (renodeItem (r.slRnEs ops scale R d N)) =
    (slNearIts (r.slBoxPs ops scale R d N)).reverse := by
  rw [slBoxPs_eq]
  unfold slVFar slNearIts
  simp only [List.map_map, ← List.map_reverse]
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply, renodeItem,
    slRn_lookup ops scale r R d N (List.mem_range.mp (List.mem_reverse.mp hj))]
  rfl

/-- **The record after the box with the expressions of the cups is the regrouped record re-noded.** -/
theorem slRenoded_eq_renoded
    (hfr : ∀ F ∈ (r.slPreBox ops R d).faces, ∀ it ∈ Record.faceReading F,
      it.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hZk : ∀ x ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, x.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst) :
    r.slRenoded ops scale R d N = (r.slRegrouped ops scale R d N).renoded (r.slRnA d) (r.slRnEs ops scale R d N) := by
  have e1 : (r.slRenoded ops scale R d N).vertexTrees = r.slRnA d ++ (r.slRnEs ops scale R d N).map rnNewTree := by
    show r.slBoxTrees ops scale R d N = _
    rw [slBoxTrees_eq, slBoxPs_eq]
    simp only [slRnEs, List.map_map]
    rfl
  set g : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
    fun f => (f.1, f.2.1.map (List.map (renodeItem (r.slRnEs ops scale R d N))), f.2.2) with hg
  have hfix : ∀ X : List RItem, (∀ x ∈ X, x.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst) →
      X.map (renodeItem (r.slRnEs ops scale R d N)) = X := fun X hX => by
    conv_rhs => rw [← List.map_id X]
    exact List.map_congr_left fun x hx => slRn_fix ops scale r R d N (hX x hx)
  have hFs : (r.slPreBox ops R d).faces.map g = (r.slPreBox ops R d).faces := by
    conv_rhs => rw [← List.map_id (r.slPreBox ops R d).faces]
    refine List.map_congr_left fun F hF => ?_
    simp only [hg, id_eq]
    have : F.2.1.map (List.map (renodeItem (r.slRnEs ops scale R d N))) = F.2.1 := by
      conv_rhs => rw [← List.map_id F.2.1]
      refine List.map_congr_left fun X hX => hfix X fun x hx => hfr F hF x ?_
      exact mem_faceReading_rn.mpr (List.mem_flatten.mpr ⟨X, hX, hx⟩)
    rw [this]
  have e2 : (r.slRenoded ops scale R d N).faces = (r.slRegrouped ops scale R d N).faces.map g := by
    show _ = (_ ++ _ : List _).map g
    rw [List.map_append, List.map_set, hFs]
    show _ ++ _ = _
    simp only [hg, List.map_cons, List.map_nil, List.map_append, slRn_VNear, slRn_VFar]
    rw [hfix (r.slBoxSg d) (fun x hx => hZk x (by simp [hx])),
      hfix (r.slBoxM d) (fun x hx => hZk x (by simp [hx])),
      hfix (r.slBoxCr d) (fun x hx => hZk x (by simp [hx]))]
  unfold Record.renoded
  rw [← e1]
  simp only [← hg]
  rw [← e2]
  rfl

/-! ## The hypotheses of the re-noding -/

theorem slNV₀_le : r.slNV₀ d ≤ (r.slTu₀ d).ritems.length := by
  unfold slNV₀ slV
  exact (List.length_take_le' _ _).trans (RTree.contour_length _).le

theorem slTu_mem (htu : r.slTuIdx d < (r.sbRrTrees d).length) : r.slTu₀ d ∈ (r.slTreeRec ops R d).trees := by
  unfold Record.trees
  refine List.mem_append_left _ (List.mem_map.mpr ⟨(r.slTuRoot d, r.slTu₀ d), ?_, rfl⟩)
  show _ ∈ _ ++ _
  exact List.mem_append_left _ (List.mem_set htu _)

/-- The trees before the fresh crossings are trees of the record with the closed tree of the leaf, or empty. -/
theorem slRn_other {t : RTree} (ht : t ∈ rnOther (r.slRegrouped ops scale R d N) (r.slRnA d)) :
    t = .equality .nil ∨ t ∈ (r.slTreeRec ops R d).trees := by
  unfold rnOther at ht
  unfold Record.trees
  simp only [List.map_append, List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · rcases mem_set_snd_rn _ _ _ _ (r.slTu₀ d) t ht with h | h
    · exact .inl h
    · exact .inr (List.mem_append_left _ (by show t ∈ (_ ++ _ : List _).map Prod.snd; rw [List.map_append]; exact List.mem_append_left _ h))
  · exact .inr (List.mem_append_left _ (by show t ∈ (_ ++ _ : List _).map Prod.snd; rw [List.map_append]; exact List.mem_append_right _ ht))
  · exact .inr (List.mem_append_right _ ht)

/-- The passages of the crossings of the closed tree of the leaf. -/
theorem slTu_lookup (htu : r.slTuIdx d < (r.sbRrTrees d).length)
    (hkeys : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup) :
    ∀ x ∈ (r.slTu₀ d).crossingsKI, (Record.crossingInvs (r.slTreeRec ops R d)).lookup x.1 = some x.2 := by
  intro x hx
  refine lookup_some_rn ?_ (List.mem_flatMap.mpr ⟨_, slTu_mem ops r R d htu, hx⟩)
  have hp := (flatMap_perm_of RTree.keys_perm_cross_read (r.slTreeRec ops R d).trees).trans
    (flatMap_append_perm_of _ _ _)
  have hnd := (List.nodup_append.mp (hp.nodup_iff.mp hkeys)).1
  unfold Record.crossingInvs
  rw [List.map_flatMap]
  have e : ∀ t : RTree, t.crossingsKI.map Prod.fst = t.crossingKeys := fun t => by
    rw [← RTree.keys_crossings, RTree.crossingKeys_map]
  simp only [e]
  exact hnd

/-- **The entries of `V`**: the node and the reading of the item `j` of the closed tree of the leaf. -/
theorem slV_getD (htu : r.slTuIdx d < (r.sbRrTrees d).length)
    (hkeys : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup) {j : ℕ} (hj : j < r.slNV₀ d) :
    (r.slV d).getD j (0, false) = ((tItem (r.slTu₀ d) j).node,
      Record.sideDual (r.slTreeRec ops R d) (tItem (r.slTu₀ d) j).key (tItem (r.slTu₀ d) j).sideCode) := by
  have hj' : j < (r.slTu₀ d).ritems.length := lt_of_lt_of_le hj (slNV₀_le r d)
  have hc := RTree.contour_eq_sideDual (r.slTreeRec ops R d) (r.slTu₀ d) (slTu_lookup ops r R d htu hkeys)
  rw [List.getD_eq_getElem _ _ (show j < (r.slV d).length from hj)]
  simp only [slV, List.getElem_take, hc, List.getElem_map, tItem, List.getD_eq_getElem _ _ hj']

theorem slRn_spot (htu : r.slTuIdx d < (r.sbRrTrees d).length)
    (hkeys : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup)
    (hfk : ∀ j, j < (r.slTu₀ d).ritems.length → r.slBoxKf ops R d j ∉ (r.slTreeRec ops R d).trees.flatMap RTree.keys)
    (hfr : ∀ F ∈ (r.slPreBox ops R d).faces, ∀ it ∈ Record.faceReading F,
      it.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hZk : ∀ x ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, x.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) (hB : Backward R.program) (hF : Cat.FlatCat)
    (hlow : ∀ t ∈ (r.slTreeRec ops R d).trees, (∀ x ∈ t.crossingsKN, x.2 < (r.slBoxR ops scale d N).1.program.length) ∧
      ∀ x ∈ t.readoutsKND, x.2.1 < (r.slBoxR ops scale d N).1.program.length) :
    RenodeSpot Cat (r.slRegrouped ops scale R d N) (r.slRnA d) (r.slRnEs ops scale R d N)
      (r.slBoxR ops scale d N).1.program.length := by
  obtain ⟨more, hmore⟩ := hNV
  have hks := slRnEs_keys ops scale r R d N
  have hent : ∀ j, j < r.slNV₀ d →
      (((r.slV d).getD j (0, false)).2 = true ∧ (r.slNV ops scale d N).1.getD j 0 = ((r.slV d).getD j (0, false)).1) ∨
      (((r.slV d).getD j (0, false)).2 = false ∧
        (r.slBoxR ops scale d N).1.program.length ≤ (r.slNV ops scale d N).1.getD j 0 ∧
        (r.slNV ops scale d N).1.getD j 0 < (r.slNV ops scale d N).2.length ∧
        (r.slNV ops scale d N).2.getD ((r.slNV ops scale d N).1.getD j 0) .empty = .dual ((r.slV d).getD j (0, false)).1) :=
    fun j hj => slRegroupNodes_entry (r.slBoxR ops scale d N).1.program (r.slV d) j hj
  have hVj := fun j (hj : j < r.slNV₀ d) => slV_getD ops r R d htu hkeys hj
  have hlo : ∀ j, j < r.slNV₀ d → (tItem (r.slTu₀ d) j).node < (r.slBoxR ops scale d N).1.program.length := by
    intro j hj
    have hj' : j < (r.slTu₀ d).ritems.length := lt_of_lt_of_le hj (slNV₀_le r d)
    have hm : tItem (r.slTu₀ d) j ∈ (r.slTu₀ d).ritems := by
      unfold tItem; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    rcases RTree.ritem_node_mem _ _ hm with h | ⟨d', h⟩
    · exact (hlow _ (slTu_mem ops r R d htu)).1 _ h
    · exact (hlow _ (slTu_mem ops r R d htu)).2 _ h
  have hkf : ∀ j j', r.slBoxKf ops R d j = r.slBoxKf ops R d j' → j = j' := fun j j' h => by
    unfold slBoxKf at h; omega
  have hR : ∀ m, m < (r.slNV ops scale d N).2.length → m < R.program.length ∧
      R.program.getD m .empty = (r.slNV ops scale d N).2.getD m .empty := fun m hm => by
    rw [hmore]
    exact ⟨by simp; omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm, ← List.getD_eq_getElem?_getD]⟩
  have hfK : ∀ it : RItem, it.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst →
      ∀ e ∈ r.slRnEs ops scale R d N, it.key ≠ e.1 := fun it hit e he hk => by
    rw [← hks] at hit; exact hit (List.mem_map.mpr ⟨e, he, hk.symm⟩)
  refine ⟨slRegrouped_vt ops scale r R d N, slRnEs_keys_nodup ops scale r R d N, ?_, ?_, ?_, ?_, hB, hF, ?_, ?_, ?_⟩
  · -- the fresh keys
    intro e he t ht hk
    obtain ⟨j, hj, rfl⟩ := slRnEs_mem ops scale r R d N he
    rcases slRn_other ops scale r R d N ht with rfl | ht'
    · simp [RTree.keys, RForest.keys] at hk
    · exact hfk j (lt_of_lt_of_le hj (slNV₀_le r d)) (List.mem_flatMap.mpr ⟨t, ht', hk⟩)
  · -- the new nodes
    intro e he
    obtain ⟨j, hj, rfl⟩ := slRnEs_mem ops scale r R d N he
    rcases hent j hj with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · rw [hVj j hj] at h1 h2
      exact .inl ⟨h1, h2⟩
    · rw [hVj j hj] at h1 h4
      simp only at h1 h4
      obtain ⟨hl, hg⟩ := hR _ h3
      have := hlo j hj
      exact .inr ⟨h1, by simp only; omega, hl, hg.trans h4⟩
  · -- distinct duals
    intro e he e' he' hv hv' hm
    obtain ⟨j, hj, rfl⟩ := slRnEs_mem ops scale r R d N he
    obtain ⟨j', hj', rfl⟩ := slRnEs_mem ops scale r R d N he'
    simp only at hv hv' hm
    have f1 : ((r.slV d).getD j (0, false)).2 = false := by rw [hVj j hj]; exact hv
    have f2 : ((r.slV d).getD j' (0, false)).2 = false := by rw [hVj j' hj']; exact hv'
    rcases Nat.lt_trichotomy j j' with h | rfl | h
    · exact absurd hm (Nat.ne_of_lt (slRegroupNodes_fresh_lt _ _ j j' h hj' f1 f2))
    · rfl
    · exact absurd hm (Nat.ne_of_gt (slRegroupNodes_fresh_lt _ _ j' j h hj f2 f1))
  · -- the items of the fresh keys
    intro it hit e he hk hs
    obtain ⟨j, hj, rfl⟩ := slRnEs_mem ops scale r R d N he
    simp only at hk ⊢
    unfold Record.allItems at hit
    obtain ⟨F, hF', hitF⟩ := List.mem_flatMap.mp hit
    have hF'' : F ∈ ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
        [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slBoxR ops scale d N).2.node)] := hF'
    have hV : ∀ j', j' < r.slNV₀ d → r.slBoxKf ops R d j' = r.slBoxKf ops R d j → j' = j := fun j' _ h => hkf _ _ h
    rcases List.mem_append.mp hF'' with hF₁ | hF₁
    · rcases List.mem_or_eq_of_mem_set hF₁ with hF₂ | rfl
      · exact absurd hk (hfK it (hfr F hF₂ it (mem_faceReading_rn.mpr hitF)) _ he)
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hitF
        rcases hitF with hitF | hitF
        · unfold slVNear at hitF
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hitF
          simp only at hk ⊢
          rw [hV j' (List.mem_range.mp hj') hk]
        · exact absurd hk (hfK it (hZk it (by simp at hitF ⊢; tauto)) _ he)
    · rw [List.mem_singleton] at hF₁
      subst hF₁
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hitF
      rcases hitF with hitF | hitF
      · exact absurd hk (hfK it (hZk it (by simp [hitF])) _ he)
      · unfold slVFar at hitF
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hitF
        simp only at hk ⊢
        rw [hV j' (List.mem_range.mp (List.mem_reverse.mp hj')) hk]
  · intro e he
    obtain ⟨j, hj, rfl⟩ := slRnEs_mem ops scale r R d N he
    exact hlo j hj
  · intro e he hv
    obtain ⟨j, hj, rfl⟩ := slRnEs_mem ops scale r R d N he
    rcases hent j hj with ⟨h1, -⟩ | ⟨-, h2, -⟩
    · rw [hVj j hj] at h1; simp only at hv; rw [hv] at h1; cases h1
    · exact h2
  · intro t ht
    rcases slRn_other ops scale r R d N ht with rfl | ht'
    · exact ⟨fun x hx => by simp [RTree.crossingsKN, RForest.crossingsKN] at hx,
        fun x hx => by simp [RTree.readoutsKND, RForest.readoutsKND] at hx⟩
    · exact hlow t ht'

/-- **The fresh crossings of `V` re-noded keep the runs of the diagram**: from the record with the box regrouped along
its output list to the record after the box with the expressions of the cups. -/
theorem slRegrouped_runLink (htu : r.slTuIdx d < (r.sbRrTrees d).length)
    (hkeys : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup)
    (hfk : ∀ j, j < (r.slTu₀ d).ritems.length → r.slBoxKf ops R d j ∉ (r.slTreeRec ops R d).trees.flatMap RTree.keys)
    (hfr : ∀ F ∈ (r.slPreBox ops R d).faces, ∀ it ∈ Record.faceReading F,
      it.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hZk : ∀ x ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, x.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) (hB : Backward R.program) (hF : Cat.FlatCat)
    (hlow : ∀ t ∈ (r.slTreeRec ops R d).trees, (∀ x ∈ t.crossingsKN, x.2 < (r.slBoxR ops scale d N).1.program.length) ∧
      ∀ x ∈ t.readoutsKND, x.2.1 < (r.slBoxR ops scale d N).1.program.length)
    (habs : ∀ q, (r.slBoxR ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slRegrouped ops scale R d N).faces.length, ∀ X, ¬ OccAt (Cat.plusProgram R.program)
        (Record.nodeTagged Cat K (r.slRegrouped ops scale R d N) (Record.faceContent (r.slRegrouped ops scale R d N) f))
        (Cat.flatAddr R.program q) X) :
    Record.RunLink Cat K (r.slRegrouped ops scale R d N) (r.slRenoded ops scale R d N) := by
  rw [slRenoded_eq_renoded ops scale r R d N hfr hZk]
  exact Record.renoded_runLink (slRn_spot ops scale r R d N htu hkeys hfk hfr hZk hNV hB hF hlow) habs

end Renode

end Record

end SymPlGH.Paper.Section14Record
