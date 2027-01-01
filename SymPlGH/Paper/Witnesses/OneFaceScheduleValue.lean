module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleRead

/-!
# The stage as a graph code

The stage code keeps the edges off the deleted set in their order; numbering
them by their position among the kept edges relabels the deleted graph as the
stage code, its rows as the stage rows. Through this relabelling the stage
inherits connectivity, genus zero and the corners on the merged face, and its
pinned value is the sum over the colourings of the product over the kept edges.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian

variable (c : PlaneComponent) (k : ℕ)

theorem dartEquiv_mod_two {m : ℕ} (a : Dart (Fin m)) : decide ((dartEquiv m a).val % 2 = 1) =
    a.2 := by
  obtain ⟨e, b⟩ := a
  cases b
  · show decide ((2 * e.val + 0) % 2 = 1) = false
    simp
  · show decide ((2 * e.val + 1) % 2 = 1) = true
    simp [Nat.add_mod]

/-- The kept edges of the stage. -/
noncomputable abbrev kept : List ℕ := keptEdges c.raw (stageEdges c.raw k)

/-- The deleted edge set of the stage. -/
noncomputable abbrev stageSet : Finset (Fin c.graph.edges.length) := edgeSet c (stageCount c.raw k)

theorem mem_kept (e : ℕ) : e ∈ kept c k ↔ e < c.graph.edges.length ∧ e ∉ stageEdges c.raw k := by
  unfold kept keptEdges
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, of_decide_eq_true h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, decide_eq_true h2⟩

theorem kept_nodup : (kept c k).Nodup := List.nodup_range.filter _

theorem stageCode_edges : (stageCode c.raw k).edges =
    (kept c k).map fun e => c.graph.edges.getD e (0, 0) := rfl

theorem stageCode_length : (stageCode c.raw k).edges.length = (kept c k).length := by
  rw [stageCode_edges, List.length_map]

/-- **The renumbering of kept edges.** -/
noncomputable def keptEquiv : {f : Fin c.graph.edges.length // f ∉ stageSet c k} ≃
    Fin (stageCode c.raw k).edges.length where
  toFun f := ⟨(kept c k).idxOf f.1.val, by
    rw [stageCode_length]
    refine List.idxOf_lt_length_of_mem ((mem_kept c k _).mpr ⟨f.1.isLt, ?_⟩)
    rw [mem_stageEdges_iff]; exact f.2⟩
  invFun i := by
    have hi : i.val < (kept c k).length := by rw [← stageCode_length]; exact i.isLt
    have hm := (mem_kept c k _).mp (List.getElem_mem hi)
    exact ⟨⟨(kept c k)[i.val], hm.1⟩, fun h => hm.2 ((mem_stageEdges_iff c k _).mpr h)⟩
  left_inv f := by
    apply Subtype.ext; apply Fin.ext
    exact List.getElem_idxOf _
  right_inv i := by
    apply Fin.ext
    exact idxOf_getElem_of_nodup (kept_nodup c k) _ _

theorem keptEquiv_symm_val (i : Fin (stageCode c.raw k).edges.length) :
    ((keptEquiv c k).symm i).1.val = (kept c k)[i.val]'(by rw [← stageCode_length]; exact i.isLt) :=
      rfl

theorem stageCode_get (i : Fin (stageCode c.raw k).edges.length) :
    (stageCode c.raw k).edges.get i = c.graph.edges.get ((keptEquiv c k).symm i).1 := by
  have hi : i.val < (kept c k).length := by rw [← stageCode_length]; exact i.isLt
  have hm := ((mem_kept c k _).mp (List.getElem_mem hi)).1
  simp only [List.get_eq_getElem]
  show ((kept c k).map fun e => c.graph.edges.getD e (0, 0))[i.val]'(by simpa using hi) =
    c.graph.edges[(kept c k)[i.val]]'hm
  rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rfl

theorem stageCode_getElem (i : Fin (stageCode c.raw k).edges.length) :
    (stageCode c.raw k).edges[i.val] = c.graph.edges[((keptEquiv c k).symm i).1.val] :=
  stageCode_get c k i

theorem stageCode_getElem_kept (f : {f : Fin c.graph.edges.length // f ∉ stageSet c k}) :
    (stageCode c.raw k).edges[(keptEquiv c k f).val] = c.graph.edges[f.1.val] := by
  simp only [stageCode_getElem, Equiv.symm_apply_apply]

theorem stage_dartPair (h : (stageCode c.raw k).Valid)
    (b : Dart {f : Fin c.graph.edges.length // f ∉ stageSet c k}) :
    (((codeGraph (stageCode c.raw k) h).dartPair (keptEquiv c k b.1, b.2)).1).val =
      (((codeGraph c.graph c.valid).dartPair (liftSet b)).1).val := by
  obtain ⟨f, s⟩ := b
  cases s <;> simp [MultiGraph.dartPair, codeGraph, GraphCode.toGraph, liftSet,
      stageCode_getElem_kept]

theorem stageCode_valid : (stageCode c.raw k).Valid := by
  intro i
  rw [stageCode_get]
  exact c.valid _

theorem stageCode_vertices : (stageCode c.raw k).vertices = c.graph.vertices := rfl

/-! ### The rows -/

theorem rows_filterMap (l : List (Dart (Fin c.graph.edges.length))) :
    (((l.map fun a => (a.1.val, a.2)).filter fun a => decide (a.1 ∉ stageEdges c.raw k)).map
        (renumberDart c.raw (stageEdges c.raw k))).filterMap
            (typedDart (stageCode c.raw k).edges.length) =
      (l.filterMap (restrictSet (stageSet c k))).map fun a => (keptEquiv c k a.1, a.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 ∈ stageSet c k
    · have ha' : a.1.val ∈ stageEdges c.raw k := (mem_stageEdges_iff c k _).mpr ha
      simp only [List.map_cons, List.filter_cons, ha', not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false, List.filterMap_cons, restrictSet, ha, dite_true]
      exact ih
    · have ha' : a.1.val ∉ stageEdges c.raw k := fun h => ha ((mem_stageEdges_iff c k _).mp h)
      have hlt : (keptEdges c.raw (stageEdges c.raw k)).idxOf a.1.val <
          (stageCode c.raw k).edges.length :=
        (keptEquiv c k ⟨a.1, ha⟩).isLt
      have htd : typedDart (stageCode c.raw k).edges.length
          (renumberDart c.raw (stageEdges c.raw k) (a.1.val, a.2)) = some
              (keptEquiv c k ⟨a.1, ha⟩, a.2) := by
        unfold typedDart
        rw [dite_eq_left (show (renumberDart c.raw (stageEdges c.raw k) (a.1.val, a.2)).1 <
          (stageCode c.raw k).edges.length from hlt)]
        rfl
      have hrs : restrictSet (stageSet c k) a = some (⟨a.1, ha⟩, a.2) := by
        simp only [restrictSet, dite_eq_right ha]
      simp only [List.map_cons, List.filter_cons, ha', not_false_eq_true, decide_true, ite_true,
        List.filterMap_cons, htd, hrs, ih]

theorem erase_typed (X : List (ℕ × Bool)) (m : ℕ) (hX : ∀ a ∈ X, a.1 < m) :
    (X.filterMap (typedDart m)).map (fun a => (a.1.val, a.2)) = X := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have ha := hX a (by simp)
    simp only [List.filterMap_cons, typedDart, ha, dite_true, List.map_cons]
    rw [ih (fun b hb => hX b (by simp [hb]))]

theorem raw_getD_rows (v : Fin c.graph.vertices) :
    (stageRows c.raw k).getD v.val [] =
      (((c.rotation.row v).map fun a => (a.1.val, a.2)).filter fun a => decide
          (a.1 ∉ stageEdges c.raw k)).map
        (renumberDart c.raw (stageEdges c.raw k)) := by
  simp only [stageRows, raw_rows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
    dite_eq_left v.isLt, Option.map_some, Option.getD_some]

theorem stageRow_eq (v : Fin c.graph.vertices) :
    stageRow c.raw k v.val =
      ((deleteRows c.rotation (stageSet c k)).row v).map fun a => (keptEquiv c k a.1, a.2) := by
  rw [stageRow, raw_getD_rows, rows_filterMap]
  rfl

theorem stageRows_length : (stageRows c.raw k).length = c.graph.vertices := by
  simp [stageRows, raw_rows]

/-- **The stage rows form a rotation system.** -/
theorem stage_rows_spec : StageRowsSpec := by
  intro c k
  refine ⟨stageCode_valid c k, fun v => ?_, fun h v a => ?_, ?_⟩
  · by_cases hv : v < c.graph.vertices
    · have := stageRow_eq c k ⟨v, hv⟩
      simp only at this
      rw [this]
      exact List.Nodup.map (fun x y hxy => Prod.ext
          ((keptEquiv c k).injective (Prod.ext_iff.mp hxy).1)
        (Prod.ext_iff.mp hxy).2) ((deleteRows c.rotation (stageSet c k)).nodup ⟨v, hv⟩)
    · have : (stageRows c.raw k).getD v [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [stageRows_length]; omega)]
        rfl
      rw [stageRow, this]
      exact List.nodup_nil
  · have hv := stageRow_eq c k v
    change a ∈ stageRow c.raw k v.val ↔ _
    rw [hv, List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb' := ((deleteRows c.rotation (stageSet c k)).mem v b).mp hb
      apply Fin.ext
      rw [stage_dartPair c k h b]
      exact congrArg Fin.val ((congrArg Prod.fst (dartPair_deleteEdges b)).symm.trans hb')
    · intro ha
      refine ⟨((keptEquiv c k).symm a.1, a.2), ?_, by simp⟩
      refine ((deleteRows c.rotation (stageSet c k)).mem v _).mpr ?_
      refine (congrArg Prod.fst (dartPair_deleteEdges _)).trans ?_
      apply Fin.ext
      have := stage_dartPair c k h ((keptEquiv c k).symm a.1, a.2)
      simp only [Equiv.apply_symm_apply] at this
      rw [← this]
      exact congrArg Fin.val ha
  · apply List.ext_getElem (by rw [List.length_ofFn, stageRows_length]; rfl)
    intro v h1 h2
    rw [List.getElem_ofFn]
    have hv : v < c.graph.vertices := (by simpa using h1 : v < (stageCode c.raw k).vertices)
    have hg : (stageRows c.raw k)[v] = (stageRows c.raw k).getD v [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [hg, stageRow, erase_typed]
    intro a ha
    have := raw_getD_rows c k ⟨v, hv⟩
    simp only at this
    rw [this, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [List.mem_filter, decide_eq_true_eq, List.mem_map] at hb
    obtain ⟨⟨d, -, rfl⟩, hd⟩ := hb
    have hd' : d.1 ∉ stageSet c k := fun h => hd ((mem_stageEdges_iff c k _).mpr h)
    exact (keptEquiv c k ⟨d.1, hd'⟩).isLt

/-- **The relabelling of the deleted graph as the stage code.** -/
noncomputable def stageIso :
    RowsIso (deleteRows c.rotation (stageSet c k)) (stageRotation stage_rows_spec c k) where
  φ := keptEquiv c k
  src f := by
    apply Fin.ext
    simp only [codeGraph, GraphCode.toGraph, deleteEdges, stageCode_get, Equiv.symm_apply_apply]
  dst f := by
    apply Fin.ext
    simp only [codeGraph, GraphCode.toGraph, deleteEdges, stageCode_get, Equiv.symm_apply_apply]
  row v := stageRow_eq c k v

theorem stageSet_card :
    Fintype.card {f : Fin c.graph.edges.length // f ∉ stageSet c k} =
        (stageCode c.raw k).edges.length := by
  rw [← (stageIso c k).card_edges, Fintype.card_fin]

/-! ### The invariants of the stage -/

/-- **The invariants of the dual-tree schedule** at every stage. -/
theorem stage_face_spec : StageFaceSpec stage_rows_spec := by
  intro c k
  have hI := schedule_invariant c _ (stageCount_spec c k).1
  let I := stageIso c k
  refine ⟨fun u v => (I.componentSetoid_iff u v).mpr (hI.conn u v), ?_, ?_, ?_⟩
  · intro hm
    have h1 : Fintype.card (stageRotation stage_rows_spec c k).Face =
        Fintype.card (deleteRows c.rotation (edgeSet c (stageCount c.raw k))).Face := I.card_face
    have h3 : Fintype.card {f // f ∉ edgeSet c (stageCount c.raw k)} =
        (stageCode c.raw k).edges.length :=
      stageSet_card c k
    have h2 := hI.genus (by rw [h3]; exact hm)
    rw [Fintype.card_fin] at h2
    change c.graph.vertices + _ = _
    omega
  · intro hm
    have hpos : 0 < Fintype.card {f : Fin c.graph.edges.length // f ∉ stageSet c k} := by
      rw [stageSet_card]; exact hm
    obtain ⟨a, ha, haM⟩ := stageFaceNumber_spec c k hpos
    have hfd : stageFaceDart c.raw k = ((I.dartMap a).1.val, (I.dartMap a).2) := by
      rw [stageFaceDart, ha, dartEquiv_div_two, dartEquiv_mod_two]
      rfl
    have hfeq : ∀ hf : (stageFaceDart c.raw k).1 < (stageCode c.raw k).edges.length,
        ((⟨(stageFaceDart c.raw k).1, hf⟩, (stageFaceDart c.raw k).2) :
          Dart (Fin (stageCode c.raw k).edges.length)) = I.dartMap a := by
      intro hf
      apply Prod.ext
      · apply Fin.ext; exact congrArg Prod.fst hfd
      · show (stageFaceDart c.raw k).2 = (I.dartMap a).2
        rw [hfd]
    refine ⟨by rw [hfd]; exact (I.dartMap a).1.isLt, fun v hv => ?_⟩
    rw [hfeq]
    obtain ⟨g⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨b, hb⟩ := exists_dart_of_connected _ hI.conn g v
    obtain ⟨a', ha', ha'M⟩ := stage_corner c k v hv ⟨b, by rw [← dartPair_deleteEdges]; exact hb⟩
    refine ⟨I.dartMap a', ?_, ?_⟩
    · exact (congrArg Prod.fst (I.dartPair_dartMap a')).trans
          ((congrArg Prod.fst (dartPair_deleteEdges a')).trans ha')
    · exact (I.faceOf_dartMap_iff a' a).mpr ((hI.face a' a).mpr (Or.inr ⟨ha'M, haM⟩))
  · intro hm
    have h0 : Fintype.card {f : Fin c.graph.edges.length // f ∉ stageSet c k} = 0 := by
      rw [stageSet_card]; exact hm
    have hempty : IsEmpty {f : Fin c.graph.edges.length // f ∉ stageSet c k} :=
      Fintype.card_eq_zero_iff.mp h0
    have heq : ∀ u v : Fin c.graph.vertices, u = v := by
      intro u v
      have h := hI.conn u v
      induction h with
      | rel x y h => obtain ⟨e, -, -, -⟩ := h; exact hempty.elim e
      | refl => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Fintype.card_le_one_iff.mpr heq
    have h' : c.graph.vertices ≤ 1 := by simpa using this
    exact h'

/-! ### What is read -/

theorem treeRead_lt {v : ℕ} (hv : v ∈ treeRead c.raw) : v < c.graph.vertices := by
  rw [treeRead, readUpTo_mem, List.take_length] at hv
  obtain ⟨e, he, hve⟩ := hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hj' : j < schedLength c := by rw [← scheduleEdges_length]; exact hj
  rw [scheduleEdges_getElem c hj' hj, edgeEnds_eq] at hve
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
  rcases hve with rfl | rfl <;> exact Fin.isLt _

/-- **What the schedule reads.** -/
theorem schedule_read_spec : ScheduleReadSpec := by
  intro c
  refine ⟨?_, fun k => ⟨?_, fun e he => ⟨?_, fun v hv => stage_read c k he hv⟩⟩⟩
  · have hnd : (readingOrder c.raw).Nodup := by
      rw [readingOrder, List.nodup_append]
      refine ⟨firstOccurrences_nodup _, List.nodup_range.filter _, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_filter, decide_eq_true_eq] at hy
      exact hy.2 hx
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
    rw [readingOrder, List.mem_append, List.mem_filter, List.mem_range, List.mem_range,
        decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact treeRead_lt c h
      · simpa [PlaneComponent.raw] using h
    · intro h
      by_cases ht : x ∈ treeRead c.raw
      · exact Or.inl ht
      · exact Or.inr ⟨by simpa [PlaneComponent.raw] using h, ht⟩
  · exact (scheduleEdges_nodup c).sublist (List.take_sublist _ _)
  · have hs := (stageCount_spec c k).1
    obtain ⟨j, hj, rfl⟩ := (mem_take_scheduleEdges c hs e).mp he
    exact Fin.isLt _

/-! ### The value of a stage -/

open SymPlGH.GHStatement in
open scoped Classical in
/-- **The value of a stage.** -/
theorem stage_value_spec : StageValueSpec stage_rows_spec stage_face_spec := by
  intro q P c k pins hpins hm
  unfold pinnedValue
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine if_congr Iff.rfl ?_ rfl
  let σ' : Fin c.graph.vertices → Fin q := σ
  let F : Fin c.graph.edges.length → P.field.K := fun e =>
    P.interaction.table (σ' ((codeGraph c.graph c.valid).src e))
        (σ' ((codeGraph c.graph c.valid).dst e))
  have hsrc : ∀ i : Fin (stageCode c.raw k).edges.length,
      ((codeGraph (stageCode c.raw k) (stageCode_valid c k)).src i).val =
        ((codeGraph c.graph c.valid).src ((keptEquiv c k).symm i).1).val := by
    intro i
    simp [codeGraph, GraphCode.toGraph, stageCode_getElem]
  have hdst : ∀ i : Fin (stageCode c.raw k).edges.length,
      ((codeGraph (stageCode c.raw k) (stageCode_valid c k)).dst i).val =
        ((codeGraph c.graph c.valid).dst ((keptEquiv c k).symm i).1).val := by
    intro i
    simp [codeGraph, GraphCode.toGraph, stageCode_getElem]
  change ∏ e : Fin (stageCode c.raw k).edges.length,
      P.interaction.table (σ ((codeGraph (stageCode c.raw k) (stageCode_valid c k)).src e))
        (σ ((codeGraph (stageCode c.raw k) (stageCode_valid c k)).dst e)) = ∏ e ∈ _, F e
  refine (Finset.prod_congr rfl fun e _ => ?_).trans ((Fintype.prod_equiv (keptEquiv c k).symm
    (fun e => F ((keptEquiv c k).symm e).1) (fun f => F f.1) (fun _ => rfl)).trans
      (Finset.prod_subtype _ (fun e => ?_) F).symm)
  · exact congrArg₂ P.interaction.table (congrArg σ (Fin.ext (hsrc e)))
        (congrArg σ (Fin.ext (hdst e)))
  · simp [mem_stageEdges_iff]

end SymPlGH.Paper.Witnesses
