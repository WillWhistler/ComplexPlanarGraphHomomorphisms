module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleStages

/-!
# The stage after `k` read vertices

The stage deletes the scheduled edges whose endpoints, with those of all
earlier ones, are among the first `k` read. Their endpoints are read; the
other vertices among the first `k` are ends of the next scheduled edge, or,
once the schedule is complete, lie on the only face. Every vertex among the
first `k` read that keeps a dart thus keeps one on the merged face, and the
face dart of the stage is a dart of the merged face.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian

variable (c : PlaneComponent) (k : ℕ)

theorem stageCount_spec :
    stageCount c.raw k ≤ schedLength c ∧
      (∀ j < stageCount c.raw k, (readUpTo c.raw (j + 1)).length ≤ k) ∧
      (stageCount c.raw k < schedLength c → k <
          (readUpTo c.raw (stageCount c.raw k + 1)).length) := by
  have hsc : stageCount c.raw k = ((List.range (schedLength c)).filter
      fun j => decide ((readUpTo c.raw (j + 1)).length ≤ k)).length := by
    unfold stageCount; rw [scheduleEdges_length]
  rw [hsc]
  have h := filter_range_antitone (fun j => decide ((readUpTo c.raw (j + 1)).length ≤ k)) ?_
    (scheduleEdges c.raw).length
  · rw [scheduleEdges_length] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h3, fun j hj => by simpa using h1 j hj, fun hlt => ?_⟩
    have := h2 hlt
    simp only [decide_eq_false_iff_not, not_le] at this
    exact this
  · intro i j hij hj
    simp only [decide_eq_true_eq] at hj ⊢
    exact ((readUpTo_prefix c (by omega : i + 1 ≤ j + 1)).length_le).trans hj

theorem readUpTo_stage_le : (readUpTo c.raw (stageCount c.raw k)).length ≤ k := by
  obtain ⟨-, h2, -⟩ := stageCount_spec c k
  rcases h : stageCount c.raw k with _ | j
  · simp [readUpTo, firstOccurrences]
  · exact h2 j (by omega)

theorem mem_stageEdges_iff (e : Fin c.graph.edges.length) :
    e.val ∈ stageEdges c.raw k ↔ e ∈ edgeSet c (stageCount c.raw k) := by
  simp [stageEdges, edgeSet]

/-- **The deleted edges are read**: both endpoints of every deleted edge are among the first `k`
read. -/
theorem stage_read {e : ℕ} (he : e ∈ stageEdges c.raw k) {v : ℕ} (hv : v ∈ edgeEnds c.raw e) :
    v ∈ (readingOrder c.raw).take k := by
  have hmem : v ∈ readUpTo c.raw (stageCount c.raw k) := (readUpTo_mem c _ v).mpr ⟨e, he, hv⟩
  exact mem_take_of_prefix (readUpTo_prefix_order c (stageCount_spec c k).1)
      (readUpTo_stage_le c k) hmem

theorem stage_reads_next (hlt : stageCount c.raw k < schedLength c) (v : Fin c.graph.vertices)
    (hv : v.val ∈ (readingOrder c.raw).take k) : ReadAtStage c (stageCount c.raw k + 1) v :=
  take_subset_of_prefix (readUpTo_prefix_order c hlt) ((stageCount_spec c k).2.2 hlt).le hv

theorem all_merged (hm : 0 < c.graph.edges.length) (a : Dart (Fin c.graph.edges.length)) :
    faceName c a ∈ merged c (schedLength c) := by
  rw [merged, List.take_length]
  by_cases h : faceName c a = 0
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ ((faceName_mem_scheduleFaces c hm a).mpr h)

/-- The next parent dart, as a dart of the stage. -/
theorem next_dart (hlt : stageCount c.raw k < schedLength c) :
    ∃ p0 : Dart {f // f ∉ edgeSet c (stageCount c.raw k)}, liftSet p0 = parentDart c hlt := by
  have hpS : (parentDart c hlt).1 ∉ edgeSet c (stageCount c.raw k) := by
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_take_scheduleEdges c hlt.le]
    rintro ⟨j, hj, h⟩
    exact parentDart_fst_ne c hj hlt (Fin.ext h).symm
  exact ⟨(⟨_, hpS⟩, (parentDart c hlt).2), rfl⟩

/-- **Read vertices keep a corner on the merged face.** -/
theorem stage_corner (v : Fin c.graph.vertices) (hv : v.val ∈ (readingOrder c.raw).take k)
    (hex : ∃ a : Dart {f // f ∉ edgeSet c (stageCount c.raw k)},
      ((codeGraph c.graph c.valid).dartPair (liftSet a)).1 = v) :
    ∃ a : Dart {f // f ∉ edgeSet c (stageCount c.raw k)},
      ((codeGraph c.graph c.valid).dartPair (liftSet a)).1 = v ∧
        faceName c (liftSet a) ∈ merged c (stageCount c.raw k) := by
  have hI := schedule_invariant c _ (stageCount_spec c k).1
  rcases Nat.lt_or_ge (stageCount c.raw k) (schedLength c) with hlt | hge
  · have hr := stage_reads_next c k hlt v hv
    rw [readAtStage_succ c hlt] at hr
    obtain ⟨p0, hp0⟩ := next_dart c k hlt
    have hpM : faceName c (liftSet p0) ∈ merged c (stageCount c.raw k) := by
      rw [hp0]; exact (parentDart_spec c hlt).2.2
    rcases hr with hr | hr | hr
    · exact hI.corner v hr hex
    · exact ⟨p0, by rw [hp0, hr], hpM⟩
    · let R0 := deleteRows c.rotation (edgeSet c (stageCount c.raw k))
      refine ⟨R0.facePerm p0, ?_, ?_⟩
      · have h1 := tail_facePerm R0 p0
        rw [dartPair_deleteEdges, dartPair_deleteEdges, hp0] at h1
        rw [h1, hr]
      · have h2 : R0.faceOf (R0.facePerm p0) = R0.faceOf p0 := RotationRows.faceOf_facePerm _ _
        rcases (hI.face _ _).mp h2 with h | ⟨h, -⟩
        · rw [h]; exact hpM
        · exact h
  · have heq : stageCount c.raw k = schedLength c := le_antisymm (stageCount_spec c k).1 hge
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, ha, ?_⟩
    have := all_merged c (Fin.pos a.1.1) (liftSet a)
    rwa [← heq] at this

/-- The merged face has a dart once the stage has an edge. -/
theorem stage_merged_dart (hpos : 0 < Fintype.card {f // f ∉ edgeSet c (stageCount c.raw k)}) :
    ∃ a : Dart {f // f ∉ edgeSet c (stageCount c.raw k)},
      faceName c (liftSet a) ∈ merged c (stageCount c.raw k) := by
  rcases Nat.lt_or_ge (stageCount c.raw k) (schedLength c) with hlt | hge
  · obtain ⟨p0, hp0⟩ := next_dart c k hlt
    exact ⟨p0, by rw [hp0]; exact (parentDart_spec c hlt).2.2⟩
  · have heq : stageCount c.raw k = schedLength c := le_antisymm (stageCount_spec c k).1 hge
    obtain ⟨g⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨(g, true), ?_⟩
    have := all_merged c (Fin.pos g.1) (liftSet (g, true))
    rwa [← heq] at this

/-- **The face dart of the stage** is the number of a remaining dart on the merged face. -/
theorem stageFaceNumber_spec (hpos : 0 < Fintype.card {f // f ∉ edgeSet c (stageCount c.raw k)}) :
    ∃ a : Dart {f // f ∉ edgeSet c (stageCount c.raw k)},
      stageFaceNumber c.raw k = (dartEquiv _ (liftSet a)).val ∧
        faceName c (liftSet a) ∈ merged c (stageCount c.raw k) := by
  set Q : ℕ → Bool := fun d => decide (d / 2 ∉ stageEdges c.raw k ∧
      (faceIds c.raw).getD d 0 ∈ stageFaces c.raw k)
  have hQ : ∀ a : Dart (Fin c.graph.edges.length), Q (dartEquiv _ a).val = true ↔
      a.1 ∉ edgeSet c (stageCount c.raw k) ∧ faceName c a ∈ merged c (stageCount c.raw k) := by
    intro a
    simp only [Q, decide_eq_true_eq, dartEquiv_div_two, faceIds_getD, mem_stageEdges_iff]
    rfl
  obtain ⟨a0, ha0⟩ := stage_merged_dart c k hpos
  have hne : (dartNumbers c.raw).filter Q ≠ [] := by
    intro h
    have hmem : (dartEquiv _ (liftSet a0)).val ∈ (dartNumbers c.raw).filter Q := by
      rw [List.mem_filter, dartNumbers_eq]
      refine ⟨List.mem_ofFn.mpr ⟨_, rfl⟩, (hQ _).mpr ⟨a0.1.2, ha0⟩⟩
    rw [h] at hmem
    exact List.not_mem_nil hmem
  obtain ⟨d, t, hdt⟩ := List.exists_cons_of_ne_nil hne
  have hd : d ∈ (dartNumbers c.raw).filter Q := by rw [hdt]; exact List.mem_cons_self
  rw [List.mem_filter, dartNumbers_eq] at hd
  obtain ⟨⟨⟨d', hd'⟩, rfl⟩, hQd⟩ := And.intro (List.mem_ofFn.mp hd.1) hd.2
  obtain ⟨a, ha⟩ := (dartEquiv c.graph.edges.length).surjective ⟨d', hd'⟩
  have hQa := (hQ a).mp (by rw [ha]; exact hQd)
  refine ⟨(⟨a.1, hQa.1⟩, a.2), ?_, hQa.2⟩
  have : stageFaceNumber c.raw k = d' := by
    rw [stageFaceNumber, hdt]; rfl
  rw [this]
  exact congrArg Fin.val ha.symm

end SymPlGH.Paper.Witnesses
