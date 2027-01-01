module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleFaces
public import SymPlGH.Paper.Witnesses.OneFaceScheduleStep

/-!
# The stages of the dual-tree schedule

Along the schedule of a plane component, the invariant of the dual tree
holds after every number of deletions: the deleted graph is connected and of
genus zero, two remaining darts lie on one face exactly when their original
faces agree or are both merged, and every read vertex keeping a dart has one
on the merged face. After `k` read vertices, the stage deletes the longest
initial part of the schedule whose endpoints are read; every vertex among the
first `k` read then has a corner on the merged face, and the face dart of the
stage is a dart of it.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian

/-! ### First occurrences -/

@[simp] theorem firstOccurrences_nil : firstOccurrences [] = [] := rfl

theorem firstOccurrences_concat (l : List ℕ) (v : ℕ) :
    firstOccurrences (l ++ [v]) = firstOccurrences l ++ if v ∈ l then [] else [v] := by
  unfold firstOccurrences
  rw [List.mapIdx_concat, List.flatten_append]
  congr 1
  · congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx]
    have hi : i < l.length := by simpa using h2
    rw [List.idxOf_append_of_mem (List.getElem_mem hi)]
  · by_cases hv : v ∈ l
    · rw [ite_eq_left hv, ite_eq_right]
      · rfl
      · rw [List.idxOf_append_of_mem hv]
        exact (List.idxOf_lt_length_of_mem hv).ne'
    · rw [ite_eq_right hv, ite_eq_left]
      · rfl
      · rw [List.idxOf_append_of_notMem hv]
        simp

theorem mem_firstOccurrences (l : List ℕ) (v : ℕ) : v ∈ firstOccurrences l ↔ v ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l w ih =>
    rw [firstOccurrences_concat]
    by_cases hw : w ∈ l
    · rw [ite_eq_left hw, List.append_nil, ih, List.mem_append, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact hw
    · rw [ite_eq_right hw, List.mem_append, List.mem_append, ih]

theorem firstOccurrences_nodup (l : List ℕ) : (firstOccurrences l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l w ih =>
    rw [firstOccurrences_concat]
    by_cases hw : w ∈ l
    · rw [ite_eq_left hw, List.append_nil]
      exact ih
    · rw [ite_eq_right hw, List.nodup_append]
      refine ⟨ih, List.nodup_singleton w, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rintro rfl
      exact hw ((mem_firstOccurrences l x).mp hx)

theorem firstOccurrences_prefix_append (l l' : List ℕ) :
    firstOccurrences l <+: firstOccurrences (l ++ l') := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' w ih =>
    rw [← List.append_assoc, firstOccurrences_concat]
    exact ih.trans (List.prefix_append _ _)

theorem firstOccurrences_prefix {l l' : List ℕ} (h : l <+: l') :
    firstOccurrences l <+: firstOccurrences l' := by
  obtain ⟨t, rfl⟩ := h
  exact firstOccurrences_prefix_append l t

theorem mem_take_of_prefix {l l' : List ℕ} (h : l <+: l') {k : ℕ} (hk : l.length ≤ k) {v : ℕ}
    (hv : v ∈ l) : v ∈ l'.take k := by
  rw [List.prefix_iff_eq_take] at h
  rw [h] at hv
  exact List.take_subset_take_left _ hk hv

theorem take_subset_of_prefix {l l' : List ℕ} (h : l <+: l') {k : ℕ} (hk : k ≤ l.length) {v : ℕ}
    (hv : v ∈ l'.take k) : v ∈ l := by
  rw [List.prefix_iff_eq_take] at h
  have : l'.take k = l.take k := by
    rw [h, List.take_take, min_eq_left hk]
  rw [this] at hv
  exact List.mem_of_mem_take hv

/-! ### Antitone counts -/

theorem filter_range_antitone (P : ℕ → Bool) (hP : ∀ i j, i ≤ j → P j = true → P i = true) (L : ℕ) :
    (∀ j < ((List.range L).filter P).length, P j = true) ∧
      (((List.range L).filter P).length < L → P ((List.range L).filter P).length = false) ∧
      ((List.range L).filter P).length ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hL : P L = true
    · have hall : ∀ j < L, P j = true := fun j hj => hP j L hj.le hL
      have hfil : (List.range L).filter P = List.range L :=
        List.filter_eq_self.mpr fun j hj => hall j (List.mem_range.mp hj)
      rw [hfil]
      simp only [List.filter_cons, hL, ite_true, List.filter_nil, List.length_append,
          List.length_range,
        List.length_singleton]
      refine ⟨fun j hj => ?_, fun h => absurd h (lt_irrefl _), le_refl _⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hall j hj
      · exact hL
    · have hL' : P L = false := by simpa using hL
      simp only [List.filter_cons, hL', Bool.false_eq_true, ite_false, List.filter_nil,
          List.append_nil]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨h1, fun _ => ?_, by omega⟩
      rcases Nat.lt_or_ge ((List.range L).filter P).length L with h | h
      · exact h2 h
      · have : ((List.range L).filter P).length = L := le_antisymm h3 h
        rw [this]; exact hL'

/-! ### The schedule of a component -/

variable (c : PlaneComponent)

/-- The number of scheduled faces. -/
noncomputable abbrev schedLength : ℕ := (scheduleFaces c.raw).length

theorem pos_of_schedLength {i : ℕ} (hi : i < schedLength c) : 0 < c.graph.edges.length := by
  by_contra h
  have h0 : c.graph.edges.length = 0 := by omega
  have := scheduleFaces_eq_nil c h0
  simp only [schedLength, this, List.length_nil] at hi
  omega

/-- The `j`-th parent dart. -/
noncomputable def parentDart {j : ℕ} (hj : j < schedLength c) : Dart (Fin c.graph.edges.length) :=
  ((scheduleDarts_spec c (pos_of_schedLength c hj)).2 j hj).choose

theorem parentDart_spec {j : ℕ} (hj : j < schedLength c) :
    (scheduleDarts c.raw)[j]? = some (dartEquiv _ (parentDart c hj)).val ∧
      faceName c (reversePerm _ (parentDart c hj)) = (scheduleFaces c.raw)[j] ∧
      faceName c (parentDart c hj) ∈ 0 :: (scheduleFaces c.raw).take j :=
  ((scheduleDarts_spec c (pos_of_schedLength c hj)).2 j hj).choose_spec

theorem dartEquiv_div_two {m : ℕ} (a : Dart (Fin m)) : (dartEquiv m a).val / 2 = a.1.val := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [dartEquiv, dartIndex]; omega

theorem scheduleDarts_eq_nil (hm : c.graph.edges.length = 0) : scheduleDarts c.raw = [] := by
  rw [scheduleDarts, scheduleFaces_eq_nil c hm]
  rfl

theorem scheduleEdges_length : (scheduleEdges c.raw).length = schedLength c := by
  rw [scheduleEdges, List.length_map]
  by_cases hm : 0 < c.graph.edges.length
  · exact (scheduleDarts_spec c hm).1
  · have hm0 : c.graph.edges.length = 0 := by omega
    rw [scheduleDarts_eq_nil c hm0, schedLength, scheduleFaces_eq_nil c hm0]

theorem scheduleEdges_getElem? {j : ℕ} (hj : j < schedLength c) :
    (scheduleEdges c.raw)[j]? = some (parentDart c hj).1.val := by
  rw [scheduleEdges, List.getElem?_map, (parentDart_spec c hj).1]
  simp only [Option.map_some, dartEquiv_div_two]

theorem scheduleEdges_getElem {j : ℕ} (hj : j < schedLength c)
    (h : j < (scheduleEdges c.raw).length) :
    (scheduleEdges c.raw)[j] = (parentDart c hj).1.val := by
  have := scheduleEdges_getElem? c hj
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

theorem mem_take_scheduleEdges {i : ℕ} (hi : i ≤ schedLength c) (x : ℕ) :
    x ∈ (scheduleEdges c.raw).take i ↔
      ∃ j, ∃ hj : j < i, x = (parentDart c (lt_of_lt_of_le hj hi)).1.val := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < i := lt_of_lt_of_le hj (min_le_left _ _)
    exact ⟨j, hj', scheduleEdges_getElem c _ _⟩
  · rintro ⟨j, hj, rfl⟩
    have hlen := scheduleEdges_length c
    refine ⟨j, by omega, scheduleEdges_getElem c _ _⟩

theorem edgeEnds_eq (e : Fin c.graph.edges.length) :
    edgeEnds c.raw e.val = [((codeGraph c.graph c.valid).src e).val,
        ((codeGraph c.graph c.valid).dst e).val] := by
  simp [edgeEnds, PlaneComponent.raw, codeGraph, GraphCode.toGraph, List.getD_eq_getElem?_getD]

theorem dart_eq_or_reverse {m : ℕ} {a b : Dart (Fin m)} (h : a.1 = b.1) : b = a ∨ b =
    reversePerm _ a := by
  obtain ⟨e, s⟩ := a
  obtain ⟨f, t⟩ := b
  simp only at h
  subst h
  cases s <;> cases t <;> simp [reversePerm]

/-- The merged faces after `i` deletions. -/
noncomputable def merged (i : ℕ) : List ℕ := 0 :: (scheduleFaces c.raw).take i

/-- The deleted edges after `i` deletions. -/
noncomputable def edgeSet (i : ℕ) : Finset (Fin c.graph.edges.length) :=
  Finset.univ.filter fun e => e.val ∈ (scheduleEdges c.raw).take i

/-- The vertices read after `i` deletions. -/
noncomputable def ReadAtStage (i : ℕ) (v : Fin c.graph.vertices) : Prop := v.val ∈ readUpTo c.raw i

theorem merged_mono {j i : ℕ} (h : j ≤ i) {x : ℕ} (hx : x ∈ merged c j) : x ∈ merged c i := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.take_subset_take_left _ h hx)

theorem not_mem_merged {i : ℕ} (hi : i < schedLength c) :
    (scheduleFaces c.raw)[i] ∉ merged c i := by
  intro h
  rcases List.mem_cons.mp h with h0 | h
  · exact (scheduleFaces_faceName c (List.getElem_mem hi)).2 h0
  · obtain ⟨j, hj, hji⟩ := List.mem_take_iff_getElem.mp h
    have hj' : j < schedLength c := lt_of_lt_of_le hj (min_le_right _ _)
    have := (scheduleFaces_nodup c).getElem_inj_iff.mp hji
    omega

theorem parentDart_fst_ne {j i : ℕ} (hji : j < i) (hi : i < schedLength c) :
    (parentDart c (hji.trans hi)).1 ≠ (parentDart c hi).1 := by
  intro h
  have hrM := not_mem_merged c hi
  obtain ⟨-, hri, -⟩ := parentDart_spec c hi
  obtain ⟨-, hrj, hpj⟩ := parentDart_spec c (hji.trans hi)
  rcases dart_eq_or_reverse h with h' | h'
  · rw [h', hrj] at hri
    have := (scheduleFaces_nodup c).getElem_inj_iff.mp hri
    omega
  · rw [h', show reversePerm _ (reversePerm _ (parentDart c (hji.trans hi))) = parentDart c
        (hji.trans hi) from
      (reversePerm _).symm_apply_apply _] at hri
    rw [← hri] at hrM
    exact hrM (merged_mono c hji.le hpj)

theorem scheduleEdges_nodup : (scheduleEdges c.raw).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨j, hj⟩ ⟨i, hi⟩ h
  simp only [List.get_eq_getElem] at h
  have hl := scheduleEdges_length c
  rw [scheduleEdges_getElem c (by omega), scheduleEdges_getElem c (by omega)] at h
  apply Fin.ext
  simp only
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact parentDart_fst_ne c hlt (by omega) (Fin.ext h)
  · exact parentDart_fst_ne c hlt (by omega) (Fin.ext h).symm

theorem readUpTo_mem (i : ℕ) (v : ℕ) :
    v ∈ readUpTo c.raw i ↔ ∃ e ∈ (scheduleEdges c.raw).take i, v ∈ edgeEnds c.raw e := by
  rw [readUpTo, mem_firstOccurrences, List.mem_flatMap]

theorem readUpTo_prefix {j i : ℕ} (h : j ≤ i) : readUpTo c.raw j <+: readUpTo c.raw i := by
  apply firstOccurrences_prefix
  have hp : (scheduleEdges c.raw).take j <+: (scheduleEdges c.raw).take i := by
    have := List.take_prefix j ((scheduleEdges c.raw).take i)
    rwa [List.take_take, min_eq_left h] at this
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.flatMap_append]
  exact List.prefix_append _ _

theorem readUpTo_prefix_order {i : ℕ} (h : i ≤ schedLength c) :
    readUpTo c.raw i <+: readingOrder c.raw := by
  refine (readUpTo_prefix c (j := i) (i := (scheduleEdges c.raw).length) ?_).trans
      (List.prefix_append _ _)
  rw [scheduleEdges_length]; exact h

/-! ### The invariant along the schedule -/

theorem edgeSet_zero : edgeSet c 0 = ∅ := by
  ext e
  simp [edgeSet]

theorem edgeSet_succ {i : ℕ} (hi : i < schedLength c) :
    edgeSet c (i + 1) = insert (parentDart c hi).1 (edgeSet c i) := by
  ext e
  simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [List.take_add_one, scheduleEdges_getElem? c hi, List.mem_append]
  simp only [Option.toList_some, List.mem_singleton, Fin.ext_iff]
  exact or_comm

theorem merged_succ {i : ℕ} (hi : i < schedLength c) :
    merged c (i + 1) = merged c i ++ [faceName c (reversePerm _ (parentDart c hi))] := by
  rw [merged, merged, List.take_add_one, List.getElem?_eq_getElem hi, (parentDart_spec c hi).2.1]
  rfl

theorem readAtStage_zero : ReadAtStage c 0 = fun _ => False := by
  funext v
  simp [ReadAtStage, readUpTo, firstOccurrences]

theorem readAtStage_succ {i : ℕ} (hi : i < schedLength c) :
    ReadAtStage c (i + 1) = fun v => ReadAtStage c i v ∨
      v = ((codeGraph c.graph c.valid).dartPair (parentDart c hi)).1 ∨
      v = ((codeGraph c.graph c.valid).dartPair (parentDart c hi)).2 := by
  funext v
  apply propext
  simp only [ReadAtStage, readUpTo_mem]
  rw [List.take_add_one, scheduleEdges_getElem? c hi]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton, or_and_right, exists_or,
    exists_eq_left, edgeEnds_eq]
  apply or_congr Iff.rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, MultiGraph.dartPair]
  split <;> simp only [or_comm]

/-- **The invariant holds along the whole schedule.** -/
theorem schedule_invariant : ∀ i, i ≤ schedLength c →
    ScheduleInvariant c.rotation (faceName c) (edgeSet c i) (merged c i) (ReadAtStage c i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [edgeSet_zero, readAtStage_zero]
    refine scheduleInvariant_empty (faceName_eq_iff c) 0 c.connected ?_
    intro h
    simpa using c.genusZero (by simpa using h)
  | succ i ih =>
    intro hi
    have hi' : i < schedLength c := by omega
    have hpS : (parentDart c hi').1 ∉ edgeSet c i := by
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_take_scheduleEdges c hi'.le]
      rintro ⟨j, hj, h⟩
      exact parentDart_fst_ne c hj hi' (Fin.ext h).symm
    have hpM := (parentDart_spec c hi').2.2
    have hrM : faceName c (reversePerm _ (parentDart c hi')) ∉ merged c i := by
      rw [(parentDart_spec c hi').2.1]
      exact not_mem_merged c hi'
    rw [edgeSet_succ c hi', merged_succ c hi', readAtStage_succ c hi']
    exact (ih hi'.le).step (faceName_eq_iff c) (parentDart c hi') hpS hpM hrM

end SymPlGH.Paper.Witnesses
