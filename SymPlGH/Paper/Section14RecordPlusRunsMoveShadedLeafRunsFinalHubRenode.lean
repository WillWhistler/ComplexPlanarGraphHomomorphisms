module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalReading
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenodeCrossings
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleSlotsConverse
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox

/-!
# The final digon: the fresh crossings of the hub re-noded (Lemma 14.39(d))

The closed tree of the hub put into its box (`Record.slHubBoxed`) has a fresh crossing for every item of the closed
tree, by the node of the item; `W` reads their near sides, item by item (`sl_final_reading`), and the box face their
far sides backwards. Re-noding the fresh crossings to the nodes of the regrouping of the box along the contour
(`Record.slHubEs`, `Record.renoded`) exchanges the sides: the result is the record before the last retirement
(`Record.slHubDone_eq_renoded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The index of an item of a tree with distinct keys, read back. -/
theorem tIdx_item_sl {t : RTree} (hk : t.keys.Nodup) {i : ℕ} (hi : i < t.ritems.length) :
    tIdx t (tItem t i).key (tItem t i).sideCode = i := by
  have hti : tItem t i = t.ritems[i] := by unfold tItem; exact List.getD_eq_getElem _ _ hi
  have hex : ∃ it ∈ t.ritems, decide (it.key = (tItem t i).key ∧ it.sideCode = (tItem t i).sideCode) = true :=
    ⟨tItem t i, by rw [hti]; exact List.getElem_mem _, by simp⟩
  have hlt : tIdx t (tItem t i).key (tItem t i).sideCode < t.ritems.length := List.findIdx_lt_length_of_exists hex
  have hs := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at hs
  have hnd := RTree.ritems_kc_nodup t hk
  refine (List.Nodup.getElem_inj_iff hnd (hi := by simpa using hlt) (hj := by simpa using hi)).mp ?_
  simp only [List.getElem_map, Prod.mk.injEq]
  rw [← hti]
  exact ⟨hs.1, hs.2⟩

theorem zip_range_map_sl (f : ℕ → ℕ) (l : List ℕ) :
    ((List.range l.length).map f).zip l = (List.range l.length).map fun j => (f j, l.getD j 0) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h₂)]

theorem list_eq_range_map_sl {α : Type} (l : List α) (x : α) : l = (List.range l.length).map fun j => l.getD j x := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h₁]

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

/-- **The fresh crossings of the hub to re-node**: for the item `j` of the closed tree of the hub, its fresh key, the
node of the item, whether its near side reads the dual, and the node of the regrouping of the box at the entry `j`. -/
def slHubEs : List (ℕ × ℕ × Bool × ℕ) :=
  (List.range (r.slTh₀ d).ritems.length).map fun j =>
    (r.slHubKf ops scale R d N j, (tItem (r.slTh₀ d) j).node,
      Record.sideDual (r.slHubRec ops scale R d N) (tItem (r.slTh₀ d) j).key (tItem (r.slTh₀ d) j).sideCode,
      (r.slNVH ops scale d N N').1.getD j 0)

end Record

section Eq

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

theorem slNVH_length : (r.slNVH ops scale d N N').1.length = (r.slTh₀ d).ritems.length := by
  simp only [Record.slNVH, slRetNV, slRegroupNodes_fst_length, RTree.contour_length]

/-- **The vertex trees of the boxed record**: the emptied vertex trees, then the fresh crossings to re-node. -/
theorem slHubBoxed_vt (hix : (r.sbParts d).ix < r.vertexTrees.length) :
    (r.slHubBoxed ops scale R d N N').vertexTrees =
      r.slHubV d ++ (r.slHubEs ops scale R d N N').map rnOldTree := by
  have hl : (r.sbParts d).ix < ((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, RTree.equality .nil)).length := by
    simpa [Record.sbRrTrees] using hix
  show (r.slHubRec ops scale R d N).vertexTrees.set (r.sbParts d).ix
      (((r.slHubRec ops scale R d N).vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1, .equality .nil) ++
      (r.slHubRec ops scale R d N).freshTrees (r.slTh₀ d) (r.slHubKf ops scale R d N) (r.slTh₀ d).ritems.length = _
  have hg : ((r.slHubRec ops scale R d N).vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 =
      (r.sbParts d).vx.1.1 := by
    show ((((r.sbRrTrees d).set (r.sbParts d).iy _).set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTh₀ d)).getD
      (r.sbParts d).ix (0, .equality .nil)).1 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_set_self]
  rw [hg]
  congr 1
  · show (((r.sbRrTrees d).set (r.sbParts d).iy _).set (r.sbParts d).ix _).set (r.sbParts d).ix _ = _
    rw [List.set_set]; rfl
  · unfold Record.freshTrees Record.slHubEs rnOldTree
    rw [List.map_map]; rfl

end Eq

theorem record_eq_sl {a b : Record} (h₁ : a.graph = b.graph) (h₂ : a.vertexTrees = b.vertexTrees)
    (h₃ : a.stretches = b.stretches) (h₄ : a.faces = b.faces) (h₅ : a.program = b.program) (h₆ : a.exprs = b.exprs)
    (h₇ : a.forms = b.forms) (h₈ : a.q = b.q) : a = b := by
  cases a; cases b; simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; rfl

section Renode

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

theorem slHubEs_keys : ((r.slHubEs ops scale R d N N').map Prod.fst).Nodup := by
  unfold Record.slHubEs Record.slHubKf
  rw [List.map_map]
  exact List.nodup_range.map_on fun a _ b _ h => by simpa using h

theorem slHubEs_lookup {j : ℕ} (hj : j < (r.slTh₀ d).ritems.length) :
    ((r.slHubEs ops scale R d N N').map fun e => (e.1, e.2.2.2)).lookup (r.slHubKf ops scale R d N j) =
      some ((r.slNVH ops scale d N N').1.getD j 0) := by
  refine lookup_some_rn ?_ ?_
  · simpa [Function.comp_def] using slHubEs_keys ops scale r R d N N'
  · unfold Record.slHubEs
    rw [List.map_map]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem renodeItem_hub {j : ℕ} (hj : j < (r.slTh₀ d).ritems.length) (b : Bool) (p : ℕ) :
    renodeItem (r.slHubEs ops scale R d N N') ⟨r.slHubKf ops scale R d N j, some b, p⟩ =
      ⟨r.slHubKf ops scale R d N j, some (!b), (r.slNVH ops scale d N N').1.getD j 0⟩ := by
  unfold renodeItem
  simp only
  rw [slHubEs_lookup ops scale r R d N N' hj]

theorem boxNear_hub (hk : (r.slTh₀ d).keys.Nodup) {j : ℕ} (hj : j < (r.slTh₀ d).ritems.length) :
    boxNear (r.slTh₀ d) (r.slHubKf ops scale R d N) (tItem (r.slTh₀ d) j) =
      ⟨r.slHubKf ops scale R d N j, some false, (tItem (r.slTh₀ d) j).node⟩ := by
  have hmem : tItem (r.slTh₀ d) j ∈ (r.slTh₀ d).ritems := by
    unfold tItem; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  unfold boxNear
  rw [if_pos (RTree.ritems_key_mem _ _ hmem), tIdx_item_sl hk hj]

/-- **The record before the last retirement is the boxed record with its fresh crossings re-noded** (see the head of
the file). -/
theorem Record.slHubDone_eq_renoded (hix : (r.sbParts d).ix < r.vertexTrees.length)
    (hZ : r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d = (r.slTh₀ d).ritems) (hk : (r.slTh₀ d).keys.Nodup) :
    (r.slHubBoxed ops scale R d N N').renoded (r.slHubV d) (r.slHubEs ops scale R d N N') =
      r.slHubDone ops scale R d N N' := by
  set n := (r.slTh₀ d).ritems.length with hn
  have hlen := slNVH_length ops scale r d N N'
  have hpsH : r.slPsH ops scale R d N N' = (List.range n).map fun j =>
      (r.slHubKf ops scale R d N j, (r.slNVH ops scale d N N').1.getD j 0) := by
    unfold Record.slPsH
    rw [zip_range_map_sl, hlen]; rfl
  have hZr : (r.slTh₀ d).ritems = (List.range n).map fun j => tItem (r.slTh₀ d) j :=
    list_eq_range_map_sl _ _
  refine record_eq_sl rfl ?_ rfl ?_ rfl rfl rfl rfl
  · show r.slHubV d ++ (r.slHubEs ops scale R d N N').map rnNewTree = r.slHubV d ++ _
    rw [hpsH]
    unfold Record.slHubEs rnNewTree
    simp only [List.map_map]; rfl
  · simp only [Record.renoded, Record.slHubBoxed, Record.treeBoxed, Record.slHubRec, Record.slFin₁,
      Record.slHubDone, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have hW' : ((r.slTh₀ d).ritems.map (boxNear (r.slTh₀ d) (r.slHubKf ops scale R d N))).map
        (renodeItem (r.slHubEs ops scale R d N N')) =
        ((List.range n).map fun j => (r.slHubKf ops scale R d N j, (r.slNVH ops scale d N N').1.getD j 0)).map
          (fun x => (⟨x.1, some true, x.2⟩ : RItem)) := by
      rw [hZr, List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      simp only [Function.comp_apply]
      rw [boxNear_hub ops scale r R d N hk hj', renodeItem_hub ops scale r R d N N' hj']; rfl
    have hB' : ((List.range n).reverse.map fun j =>
        (⟨r.slHubKf ops scale R d N j, some true, (tItem (r.slTh₀ d) j).node⟩ : RItem)).map
          (renodeItem (r.slHubEs ops scale R d N N')) =
        (((List.range n).map fun j => (r.slHubKf ops scale R d N j, (r.slNVH ops scale d N N').1.getD j 0)).map
          (fun x => (⟨x.1, some false, x.2⟩ : RItem))).reverse := by
      rw [List.map_map, List.map_map, List.map_reverse]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      simp only [Function.comp_apply]
      rw [renodeItem_hub ops scale r R d N N' hj']; rfl
    rw [hZ, hpsH]
    unfold slFarIts slNearIts
    rw [hW', hB']

end Renode

end SymPlGH.Paper.Section14Record
