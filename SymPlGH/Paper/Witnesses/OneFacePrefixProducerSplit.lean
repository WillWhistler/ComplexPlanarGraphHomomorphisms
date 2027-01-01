module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerStage

/-!
# The reading order of a plane input and the pins of its components

The reading order of a plane input reads its components one after another, in
the order of their records, each in the reading order of its schedule, on the
original vertex numbers (`globalOrder`); it reads every vertex once
(`isReadingOrder_globalOrder`). The pins of a component are the pins at its
vertices, on its local vertex numbers (`localPins`). When the pinned vertices
are the first vertices of the reading order, the pinned vertices of every
component are the first vertices of its own reading order
(`localPins_fst_eq_take`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **The reading order of a plane input**: the components in the order of
their records, each in the reading order of its schedule, read on the original
vertex numbers. -/
def globalOrder (recs : List ComponentRecord) : List ℕ :=
  recs.flatMap fun t => (readingOrder t.2).map fun i => t.1.getD i 0

/-- The pins at the vertices of `xs`, on the positions of these vertices in `xs`. -/
def localPins (xs : List ℕ) (pins : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (pins.filter fun p => decide (p.1 ∈ xs)).map fun p => (xs.idxOf p.1, p.2)

theorem map_getD_range (xs : List ℕ) : (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h2]

/-- The plane component of a record. -/
theorem exists_component (hE : ComponentSplit) (G : PlaneGraphInput) :
    ∃ Ks : List PlaneComponent, Ks.map PlaneComponent.raw = (componentRecords G).map Prod.snd :=
  (hE.components G).imp fun _ h => h.1

theorem exists_component_of_mem {Ks : List PlaneComponent} {recs : List ComponentRecord}
    (h : Ks.map PlaneComponent.raw = recs.map Prod.snd) {t : ComponentRecord} (ht : t ∈ recs) :
    ∃ K ∈ Ks, K.raw = t.2 := by
  have : t.2 ∈ Ks.map PlaneComponent.raw := by rw [h]; exact List.mem_map_of_mem ht
  simpa using this

theorem block_perm (hE : ComponentSplit) (hS : ScheduleReadSpec) (G : PlaneGraphInput)
    {t : ComponentRecord} (ht : t ∈ componentRecords G) :
    ((readingOrder t.2).map fun i => t.1.getD i 0).Perm t.1 := by
  obtain ⟨Ks, hKs⟩ := exists_component hE G
  obtain ⟨K, _, hK⟩ := exists_component_of_mem hKs ht
  have hperm := (hS K).1
  have hv : K.graph.vertices = t.1.length := by
    rw [← hE.vertices G t ht, ← hK]
    rfl
  rw [hK, hv] at hperm
  conv_rhs => rw [← map_getD_range t.1]
  exact hperm.map _

theorem isReadingOrder_globalOrder (hE : ComponentSplit) (hS : ScheduleReadSpec)
    (G : PlaneGraphInput) :
    IsReadingOrder G.val.vertices (globalOrder (componentRecords G)) := by
  unfold IsReadingOrder globalOrder
  refine List.Perm.trans ?_ (hE.perm G)
  exact List.Perm.flatMap_left _ fun t ht => block_perm hE hS G ht

/-- The blocks of the records of a reading order restricted to one record. -/
theorem take_flatMap_filter (recs : List ComponentRecord) (B : ComponentRecord → List ℕ)
    (hB : ∀ s ∈ recs, ∀ v ∈ B s, v ∈ s.1) (hpw : recs.Pairwise fun a b => List.Disjoint a.1 b.1)
    (K0 : ℕ) {t : ComponentRecord} (ht : t ∈ recs) :
    ∃ m, ((recs.flatMap B).take K0).filter (fun v => decide (v ∈ t.1)) = (B t).take m := by
  induction recs generalizing K0 with
  | nil => simp at ht
  | cons s rs ih =>
    rw [List.flatMap_cons, List.take_append, List.filter_append]
    have hpw' := List.pairwise_cons.1 hpw
    by_cases hts : t = s
    · subst hts
      refine ⟨K0, ?_⟩
      have h1 : ((B t).take K0).filter (fun v => decide (v ∈ t.1)) = (B t).take K0 := by
        rw [List.filter_eq_self]
        intro v hv
        simpa using hB t (by simp) v (List.mem_of_mem_take hv)
      have h2 : ((rs.flatMap B).take (K0 - (B t).length)).filter (fun v => decide (v ∈ t.1)) =
          [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        obtain ⟨r, hr, hvr⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hv)
        have hvr' := hB r (by simp [hr]) v hvr
        have := hpw'.1 r hr
        simp only [decide_eq_true_eq]
        exact fun hvt => this hvt hvr'
      rw [h1, h2, List.append_nil]
    · have htr : t ∈ rs := by
        rcases List.mem_cons.1 ht with h | h
        · exact absurd h hts
        · exact h
      have h1 : ((B s).take K0).filter (fun v => decide (v ∈ t.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        have hvs := hB s (by simp) v (List.mem_of_mem_take hv)
        have := hpw'.1 t htr
        simp only [decide_eq_true_eq]
        exact fun hvt => this hvs hvt
      rw [h1, List.nil_append]
      exact ih (fun r hr => hB r (by simp [hr])) hpw'.2 _ htr

theorem idxOf_getD_of_nodup {xs : List ℕ} (hnd : xs.Nodup) {i : ℕ} (hi : i < xs.length) :
    xs.idxOf (xs.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.Nodup.idxOf_getElem hnd i hi

/-- **The pins of a component are a prefix of its reading order** when the
pinned vertices are the first vertices of the reading order of the input. -/
theorem localPins_fst_eq_take (hE : ComponentSplit) (hS : ScheduleReadSpec) (G : PlaneGraphInput)
    (pins : List (ℕ × ℕ)) (K0 : ℕ)
    (hpins : pins.map Prod.fst = (globalOrder (componentRecords G)).take K0)
    {t : ComponentRecord} (ht : t ∈ componentRecords G) :
    ∃ m, (localPins t.1 pins).map Prod.fst = (readingOrder t.2).take m := by
  have hnd : ((componentRecords G).flatMap fun t => t.1).Nodup :=
    (hE.perm G).nodup_iff.2 List.nodup_range
  obtain ⟨_, hpw⟩ := List.nodup_flatMap.1 hnd
  let B : ComponentRecord → List ℕ := fun s => (readingOrder s.2).map fun i => s.1.getD i 0
  have hB : ∀ s ∈ componentRecords G, ∀ v ∈ B s, v ∈ s.1 := fun s hs v hv =>
    (block_perm hE hS G hs).subset hv
  obtain ⟨m, hm⟩ := take_flatMap_filter (componentRecords G) B hB hpw K0 ht
  refine ⟨m, ?_⟩
  have hnt : t.1.Nodup := hE.nodup G t ht
  unfold localPins
  rw [List.map_map]
  have e1 : (pins.filter fun p => decide (p.1 ∈ t.1)).map ((fun p : ℕ × ℕ => p.1) ∘
      fun p => (t.1.idxOf p.1, p.2)) =
      ((pins.map Prod.fst).filter fun v => decide (v ∈ t.1)).map (t.1.idxOf) := by
    rw [List.filter_map, List.map_map]
    rfl
  have hg : globalOrder (componentRecords G) = (componentRecords G).flatMap B := rfl
  rw [e1, hpins, hg, hm, List.map_take]
  refine congrArg (fun l => List.take m l) ?_
  show List.map t.1.idxOf (List.map (fun i => t.1.getD i 0) (readingOrder t.2)) = readingOrder t.2
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (readingOrder t.2)]
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨Ks, hKs⟩ := exists_component hE G
  obtain ⟨K, _, hK⟩ := exists_component_of_mem hKs ht
  have hperm := (hS K).1
  rw [hK] at hperm
  have hi' : i < t.1.length := by
    have := hperm.subset hi
    rw [List.mem_range] at this
    rw [← hE.vertices G t ht, ← hK]
    exact this
  exact idxOf_getD_of_nodup hnt hi'

theorem filter_range_lt (n r : ℕ) (h : r ≤ n) :
    ((List.range n).filter fun i => decide (i < r)).length = r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.length_append,
    List.filter_eq_self.2 (fun i hi => by simpa using hi),
    List.filter_eq_nil_iff.2 (fun i hi => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi
      simp)]
  simp

/-- On a prefix of a reading order without repetition, the stage reads that prefix. -/
theorem stageReads_of_take (x : RawComponent) (hnd : (readingOrder x).Nodup)
    (hlen : (readingOrder x).length = x.1) (lp : List (ℕ × ℕ)) (m : ℕ)
    (h : lp.map Prod.fst = (readingOrder x).take m) :
    stageReads x lp = min m x.1 := by
  unfold stageReads
  rw [← filter_range_lt x.1 (min m x.1) (min_le_right _ _)]
  congr 1
  refine List.filter_congr fun i _ => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, hi⟩
    have hv : p.1 ∈ (readingOrder x).take m := by
      rw [← h]; exact List.mem_map_of_mem hp
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 hv
    rw [List.length_take] at hj
    rw [List.getElem_take] at hjv
    rw [← hjv, List.Nodup.idxOf_getElem hnd j (by omega)] at hi
    simp only [decide_eq_true_eq] at hi
    omega
  · intro hi
    have hi' : i < min m (readingOrder x).length := by rw [hlen]; exact hi
    have hv : (readingOrder x)[i]'(by omega) ∈ (readingOrder x).take m := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
    rw [← h] at hv
    obtain ⟨p, hp, hpv⟩ := List.mem_map.1 hv
    refine ⟨p, hp, ?_⟩
    rw [hpv, List.Nodup.idxOf_getElem hnd i (by omega)]
    simp

end SymPlGH.Paper.Witnesses
