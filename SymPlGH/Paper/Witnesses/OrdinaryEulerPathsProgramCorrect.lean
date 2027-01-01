module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramRaw

/-!
# The list program computes the paths through the pin corners

The record of `PinnedFaceInput.pathInput` with the odd-degree marks is the
list record `PathsData.pathRecord` of the plain data of the input. The darts of
the walk around the face are the darts of the face orbit computed from the
rows; the pins at their first visits along the walk are the pins in the order
of the walk; the chords are the chosen chords; the new rows, edges and face
dart are those of the paths.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarCounting.Statement

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q)

/-! ### The walk around the face -/

/-- A dart as a pair of natural numbers. -/
def plainDart (a : Dart (Fin input.graph.edges.length)) : ℕ × Bool := (a.1.val, a.2)

theorem plainDart_injective : Function.Injective input.plainDart := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [plainDart, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

theorem mixedCode_edges_length : input.graph.toPlanarHomMixedCode.edges.length =
    input.graph.edges.length := by
  simp [GraphCode.toPlanarHomMixedCode]

theorem host_plainDart (a : Dart (Fin input.graph.edges.length)) :
    PlanarityRotationCode.host input.graph.toPlanarHomMixedCode (input.plainDart a) =
      ((G input).dartPair a).1.val := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [PlanarityRotationCode.host, plainDart, PlanarityLRRawConstraints.edge,
    dartPair, GraphCode.toPlanarHomMixedCode, codeGraph, GraphCode.toGraph,
        List.getD_eq_getElem?_getD,
    e.isLt, List.get_eq_getElem]

theorem rows_getD (v : Fin input.graph.vertices) :
    input.record.2.1.getD v.val [] = (input.rotation.row v).map input.plainDart := by
  simp [record, List.getD_eq_getElem?_getD, v.isLt, plainDart]

theorem plainDart_rotation (a : Dart (Fin input.graph.edges.length)) :
    input.plainDart (input.rotation.rotation a) =
      PlanarityRowFaceCode.rotation input.graph.toPlanarHomMixedCode input.record.2.1
          (input.plainDart a) := by
  rw [RotationRows.rotation_apply, PlanarityRowFaceCode.rotation, host_plainDart, rows_getD,
    PlanarityLRRealization.rowNext_eq_formPerm _
        ((input.rotation.nodup _).map input.plainDart_injective) _
      (List.mem_map.mpr ⟨a, (input.rotation.mem _ _).mpr rfl, rfl⟩)]
  exact (PlanarityLRRealization.map_formPerm_apply input.plainDart input.plainDart_injective _
    (input.rotation.nodup _) ((input.rotation.mem _ _).mpr rfl)).symm

theorem plainDart_facePerm (a : Dart (Fin input.graph.edges.length)) :
    input.plainDart (input.rotation.facePerm a) =
      PlanarityRowFaceCode.faceStep input.graph.toPlanarHomMixedCode input.record.2.1
          (input.plainDart a) :=
  input.plainDart_rotation (reversePerm _ a)

theorem plainDart_walk (t : ℕ) :
    input.plainDart (Star.walk input.rotation input.face t) =
      (PlanarityRowFaceCode.faceStep input.graph.toPlanarHomMixedCode input.record.2.1)^[t]
        (input.plainDart input.face) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih, ← plainDart_facePerm, Star.walk, Star.walk, pow_succ',
      Equiv.Perm.mul_apply]

theorem walkList_eq : input.pathsData.walkList =
    (List.range (2 * input.graph.edges.length)).map
      fun t => input.plainDart (Star.walk input.rotation input.face t) := by
  unfold PathsData.walkList PlanarityRowFaceCode.orbit PlanarityRowFaceCode.walk
  change List.map _ (List.range (2 * input.graph.toPlanarHomMixedCode.edges.length)) = _
  rw [mixedCode_edges_length]
  apply List.map_congr_left
  intro t _
  rw [plainDart_walk]
  rfl

theorem facePeriod_pos : 0 < Star.period input.rotation input.face :=
  Function.minimalPeriod_pos_of_mem_periodicPts
      (input.rotation.facePerm.injective.mem_periodicPts _)

theorem facePeriod_le : Star.period input.rotation input.face ≤ 2 * input.graph.edges.length := by
  have := Function.minimalPeriod_le_card (f := input.rotation.facePerm) (x := input.face)
  simpa [Star.period, Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      using this

theorem tails_length : input.pathsData.tails.length = 2 * input.graph.edges.length := by
  simp [PathsData.tails, walkList_eq]

theorem tails_getElem (t : ℕ) (h : t < input.pathsData.tails.length) :
    input.pathsData.tails[t] = ((G input).dartPair
        (Star.walk input.rotation input.face t)).1.val := by
  simp only [PathsData.tails, walkList_eq, List.getElem_map, List.getElem_range]
  exact input.host_plainDart _

theorem idxOf_tails {v : Fin input.graph.vertices} (hv : v ∈ input.pinnedVertices) :
    input.pathsData.tails.idxOf v.val = input.facePos v := by
  obtain ⟨hlt, hval⟩ := input.facePos_spec hv
  have hex : ∃ t, t < Star.period input.rotation input.face ∧
      ((G input).dartPair (Star.walk input.rotation input.face t)).1 = v := ⟨_, hlt, hval⟩
  have hfp : input.facePos v = Nat.find hex := by unfold facePos; rw [dite_eq_left hex]
  have hlen : input.facePos v < input.pathsData.tails.length := by
    rw [tails_length]; exact lt_of_lt_of_le hlt input.facePeriod_le
  rw [List.idxOf, List.findIdx_eq hlen]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [tails_getElem, hval]; simp
  · have hmin := Nat.find_min hex (hfp ▸ hj)
    rw [tails_getElem]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    exact hmin ⟨by omega, Fin.ext h⟩

theorem facePos_lt_tails {v : Fin input.graph.vertices} (hv : v ∈ input.pinnedVertices) :
    input.facePos v < input.pathsData.tails.length := by
  rw [tails_length]; exact lt_of_lt_of_le (input.facePos_spec hv).1 input.facePeriod_le

/-! ### The pins in the order of the walk -/

theorem pinnedList_contains (w : ℕ) :
    input.pathsData.pinnedList.contains w = true ↔ ∃ v ∈ input.pinnedVertices, v.val = w := by
  simp only [List.contains_iff_mem, PathsData.pinnedList, pathsData, pinPairs, List.map_map,
      List.mem_map,
    Function.comp_def, mem_pinnedVertices]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨p.2, hp⟩, rfl⟩
  · rintro ⟨v, ⟨c, hc⟩, rfl⟩; exact ⟨(v, c), hc, rfl⟩

theorem first_visit_iff (l : List ℕ) (a i : ℕ) :
    ((a, i) ∈ l.zipIdx ∧ a ∉ l.take i) ↔ (i < l.length ∧ l.idxOf a = i) := by
  rw [List.mem_zipIdx_iff_getElem?, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨hi, ?_⟩
    rw [List.idxOf, List.findIdx_eq hi]
    refine ⟨by simp [he], fun j hj => ?_⟩
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hj'
    exact hn ⟨j, by omega, hj'⟩
  · rintro ⟨hi, he⟩
    rw [List.idxOf, List.findIdx_eq hi] at he
    refine ⟨List.getElem?_eq_some_iff.mpr ⟨hi, by simpa using he.1⟩, ?_⟩
    rintro ⟨j, hj, hj'⟩
    have := he.2 j (by omega)
    simp [hj'] at this

theorem mem_visits (p : ℕ × ℕ) :
    p ∈ input.pathsData.visits ↔ ∃ v ∈ input.pinnedVertices, v.val = p.1 ∧ input.facePos v =
        p.2 := by
  rcases p with ⟨w, t⟩
  have key : (w, t) ∈ input.pathsData.visits ↔ ((∃ v ∈ input.pinnedVertices, v.val = w) ∧
      ((w, t) ∈ input.pathsData.tails.zipIdx ∧ w ∉ input.pathsData.tails.take t)) := by
    simp only [PathsData.visits, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      ← pinnedList_contains]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h1, fun h => ?_⟩
      rw [← List.contains_iff_mem] at h
      rw [h3] at h; exact absurd h (by simp)
    · rintro ⟨h2, h1, h3⟩
      refine ⟨h1, h2, ?_⟩
      cases hc : (List.take t input.pathsData.tails).contains w
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) h3
  rw [key, first_visit_iff]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, -, hi⟩
    exact ⟨v, hv, rfl, (input.idxOf_tails hv).symm.trans hi⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, input.facePos_lt_tails hv, input.idxOf_tails hv⟩

/-- The order of pairs by their second coordinates. -/
def SndLt (a b : ℕ × ℕ) : Prop := a.2 < b.2

instance : Std.Irrefl SndLt := ⟨fun _ h => lt_irrefl _ h⟩

instance : Std.Antisymm SndLt := ⟨fun _ _ h₁ h₂ => absurd (lt_trans h₁ h₂) (lt_irrefl _)⟩

theorem visits_pairwise : input.pathsData.visits.Pairwise SndLt := by
  refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_)
  simp [SndLt, List.getElem_zipIdx, hij]

theorem sortedPins_facePos_pairwise :
    input.sortedPins.Pairwise fun a b => input.facePos a < input.facePos b := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  have h := input.pinPos_strictMono hij hj
  unfold pinPos pinAt at h
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h

/-- **The pins at their first visits are the pins in the order of the walk.** -/
theorem visits_eq : input.pathsData.visits = input.sortedPins.map fun v =>
    (v.val, input.facePos v) := by
  refine List.Subset.antisymm_of_pairwise (r := SndLt) input.visits_pairwise ?_ ?_ ?_
  · exact List.pairwise_map.mpr (input.sortedPins_facePos_pairwise.imp fun h => h)
  · intro p hp
    obtain ⟨v, hv, h1, h2⟩ := (input.mem_visits p).mp hp
    exact List.mem_map.mpr ⟨v, (input.mem_sortedPins v).mpr hv, by rw [h1, h2]⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact (input.mem_visits _).mpr ⟨v, (input.mem_sortedPins v).mp hv, rfl, rfl⟩

theorem visits_length : input.pathsData.visits.length = input.sortedPins.length := by
  rw [visits_eq, List.length_map]

theorem visits_getD {j : ℕ} (hj : j < input.sortedPins.length) :
    input.pathsData.visits.getD j (0, 0) = ((input.pinAt j).val, input.pinPos j) := by
  rw [visits_eq, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  unfold pinPos pinAt
  rw [List.getD_eq_getElem _ _ hj]

theorem visits_map_fst : input.pathsData.visits.map Prod.fst = input.sortedPins.map Fin.val := by
  rw [visits_eq, List.map_map]; rfl

/-! ### The marks and the chords -/

theorem mixedDegree_eq (v : Fin input.graph.vertices) :
    GraphDegreeMachines.degree input.graph.toPlanarHomMixedCode v.val = (G input).degree v := by
  rw [GraphDegreeMachines.degree_sum, PlanarHom.MultiGraph.degree, Finset.card_filter,
      Finset.card_filter,
    ← Finset.sum_add_distrib]
  simp only [GraphCode.toPlanarHomMixedCode, List.map_map]
  rw [← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl
  intro e _
  simp [codeGraph, GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem]

theorem oddAt_eq (v : Fin input.graph.vertices) : input.pathsData.oddAt v.val =
    oddMarks input v := by
  unfold PathsData.oddAt oddMarks
  rw [show input.pathsData.1.1.1 = input.graph.toPlanarHomMixedCode from rfl, mixedDegree_eq]
  simp [Nat.odd_iff]

theorem range_map_pinAt {n : ℕ} (hn : n ≤ input.sortedPins.length) :
    (List.range n).map input.pinAt = input.sortedPins.take n := by
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  unfold pinAt
  rw [List.getD_eq_getElem _ _ (by simp at h₁; omega)]

theorem count_marked {n : ℕ} (hn : n ≤ input.sortedPins.length) :
    ((input.pathsData.visits.take n).filter fun p => input.pathsData.oddAt p.1).length =
      ((List.range n).filter fun i => oddMarks input (input.pinAt i)).length := by
  rw [visits_eq, ← List.map_take, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    List.countP_map]
  rw [show (List.range n).countP (fun i => oddMarks input (input.pinAt i)) =
      ((List.range n).map input.pinAt).countP (oddMarks input) by rw [List.countP_map]; rfl,
    range_map_pinAt _ hn]
  apply List.countP_congr
  intro v _
  simp [oddAt_eq]

/-- **The chords of the list program are the chords of the paths.** -/
theorem chords_eq : input.pathsData.chords = input.chordList (oddMarks input) := by
  unfold PathsData.chords chordList
  rw [visits_length]
  apply List.filter_congr
  intro j hj
  by_cases h : j + 1 < input.sortedPins.length
  · rw [count_marked _ (by omega)]
  · simp [h]

theorem filter_lt_getElem (l : List ℕ) (hl : l.Pairwise (· < ·)) (i : ℕ) (hi : i < l.length) :
    (l.filter fun a => decide (a < l[i])).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_irrefl, decide_false,
          Bool.false_eq_true,
        ite_false]
      rw [List.filter_eq_nil_iff.mpr (fun b hb => by simpa using le_of_lt (hl.1 b hb))]
      rfl
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      simp only [List.getElem_cons_succ, List.filter_cons]
      have ha : a < l[i] := hl.1 _ (List.getElem_mem _)
      simp only [ha, decide_true, ite_true, List.length_cons]
      rw [ih hl.2 i hi']

theorem chordList_pairwise (marked : Fin input.graph.vertices → Bool) :
    (input.chordList marked).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem chordEquiv_symm_eq (marked : Fin input.graph.vertices → Bool) (j : input.chords marked) :
    (((input.chordEquiv marked).symm j : Fin _) : ℕ) =
      ((input.chordList marked).filter fun i => decide (i < (j : ℕ))).length := by
  conv_rhs => rw [input.chordEquiv_symm_val marked j]
  exact (filter_lt_getElem _ (input.chordList_pairwise marked) _ (Fin.isLt _)).symm

theorem chordEdge_eq (j : input.chords (oddMarks input)) :
    input.pathsData.chordEdge j = input.graph.edges.length +
      (((input.chordEquiv (oddMarks input)).symm j : Fin _) : ℕ) := by
  rw [chordEquiv_symm_eq, PathsData.chordEdge, chords_eq]
  rw [show input.pathsData.1.1.1 = input.graph.toPlanarHomMixedCode from rfl,
      mixedCode_edges_length]

/-! ### The darts of the paths -/

theorem idxOf_map_of_injective {α β : Type} [BEq α] [LawfulBEq α] {_ : BEq β} [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (a : α) (l : List α) : (l.map f).idxOf (f a) =
        l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.idxOf_cons, hf.eq_iff, ih]

theorem walkList_getD {t : ℕ} (ht : t < 2 * input.graph.edges.length) :
    input.pathsData.walkList.getD t (0, false) = input.plainDart
        (Star.walk input.rotation input.face t) := by
  rw [walkList_eq, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
      List.getElem_range]

theorem pinPos_lt (j : ℕ) (hj : j < input.sortedPins.length) : input.pinPos j <
    2 * input.graph.edges.length :=
  lt_of_lt_of_le (input.pinPos_lt_period j hj) input.facePeriod_le

variable (marked : Fin input.graph.vertices → Bool)

theorem plainDart_old (a : Dart (Fin input.graph.edges.length)) :
    (input.pathInput marked).plainDart ((input.fullEquiv marked).darts (Chord.old a)) =
        input.plainDart a := rfl

theorem plainDart_fw (j : input.chords marked) :
    (input.pathInput marked).plainDart ((input.fullEquiv marked).darts (Chord.fw j)) =
      (input.graph.edges.length + (((input.chordEquiv marked).symm j : Fin _) : ℕ), true) := rfl

theorem plainDart_bw (j : input.chords marked) :
    (input.pathInput marked).plainDart ((input.fullEquiv marked).darts (Chord.bw j)) =
      (input.graph.edges.length + (((input.chordEquiv marked).symm j : Fin _) : ℕ), false) := rfl

theorem pathRow_map (v : Fin input.graph.vertices) :
    ((input.pathInput marked).rotation.row v).map (input.pathInput marked).plainDart =
      (Chord.row (J := input.chords marked) input.rotation
        (fun j => Star.walk input.rotation input.face (input.pinPos j)) input.sortedPins.length
            v).map
        (fun a => (input.pathInput marked).plainDart ((input.fullEquiv marked).darts a)) :=
  List.map_map

theorem preRow_eq (j : ℕ) :
    (Chord.pre (E := Fin input.graph.edges.length) (input.chords (oddMarks input)) j).map
        (fun a => (input.pathInput (oddMarks input)).plainDart
            ((input.fullEquiv (oddMarks input)).darts a)) =
      input.pathsData.preRow j := by
  unfold Chord.pre PathsData.preRow
  have hmem : ∀ i, i ∈ input.chords (oddMarks input) ↔ i ∈ input.pathsData.chords := by
    intro i; rw [chords_eq]; exact List.mem_toFinset
  rw [List.map_append]
  congr 1
  · by_cases h : 0 < j ∧ j - 1 ∈ input.chords (oddMarks input)
    · rw [dite_eq_left h, ite_eq_left ⟨h.1, (hmem _).mp h.2⟩, List.map_singleton, plainDart_bw,
          ← chordEdge_eq]
    · rw [dite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, (hmem _).mpr h'.2⟩)]; rfl
  · by_cases h : j ∈ input.chords (oddMarks input)
    · rw [dite_eq_left h, ite_eq_left ((hmem _).mp h), List.map_singleton, plainDart_fw,
          ← chordEdge_eq]
    · rw [dite_eq_right h, ite_eq_right (fun h' => h ((hmem _).mpr h'))]; rfl

theorem mem_visits_fst (v : Fin input.graph.vertices) :
    v.val ∈ input.pathsData.visits.map Prod.fst ↔ v ∈ input.sortedPins := by
  rw [visits_map_fst, List.mem_map_of_injective Fin.val_injective]

theorem newRow_eq (v : Fin input.graph.vertices) :
    ((input.pathInput (oddMarks input)).rotation.row v).map
        (input.pathInput (oddMarks input)).plainDart =
      input.pathsData.newRow v.val := by
  rw [pathRow_map]
  have hd := input.corner_tail_inj
  cases hc : Chord.cornerAt (G := G input)
      (fun j => Star.walk input.rotation input.face (input.pinPos j)) input.sortedPins.length v with
  | none =>
    rw [Chord.row_none _ _ hc, List.map_map]
    have hv : v ∉ input.sortedPins := by
      intro hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have := Chord.cornerAt_eq_none.mp hc j hj
      apply this
      rw [show Chord.tail (G := G input) (fun j => Star.walk input.rotation input.face
          (input.pinPos j)) j =
        input.pinAt j from input.tail_cornerDart hj]
      unfold pinAt; rw [List.getD_eq_getElem _ _ hj]
    unfold PathsData.newRow
    rw [ite_eq_right (fun h => hv ((input.mem_visits_fst v).mp h)),
      show input.pathsData.1.1.2 = input.record.2.1 from rfl, rows_getD]
    rfl
  | some j =>
    obtain ⟨hj, hjv⟩ := (Chord.cornerAt_eq_some hd).mp hc
    rw [show Chord.tail (G := G input) (fun j => Star.walk input.rotation input.face
        (input.pinPos j)) j =
      input.pinAt j from input.tail_cornerDart hj] at hjv
    rw [Chord.row_some _ _ hc, List.map_append, List.map_map]
    have hpin : input.pinAt j = input.sortedPins[j] := List.getD_eq_getElem _ _ hj
    have hv : v ∈ input.sortedPins := by rw [← hjv, hpin]; exact List.getElem_mem _
    have hidx : (input.pathsData.visits.map Prod.fst).idxOf v.val = j := by
      rw [visits_map_fst, ← hjv, hpin]
      have hn : (input.sortedPins.map Fin.val).Nodup := input.sortedPins_nodup.map Fin.val_injective
      have := hn.idxOf_getElem j (by simpa using hj)
      simpa using this
    unfold PathsData.newRow
    rw [ite_eq_left ((input.mem_visits_fst v).mpr hv), hidx, visits_getD _ hj, hjv,
      walkList_getD _ (input.pinPos_lt j hj), show input.pathsData.1.1.2 =
          input.record.2.1 from rfl,
      rows_getD, idxOf_map_of_injective _ input.plainDart_injective, ← List.map_drop,
          ← List.map_take,
      ← List.map_append, ← List.rotate_eq_drop_append_take List.idxOf_le_length, ← preRow_eq]
    rfl

/-! ### The record -/

theorem newRows_eq :
    (List.ofFn (input.pathInput (oddMarks input)).rotation.row).map
        (List.map fun a => (a.1.val, a.2)) =
      input.pathsData.newRows := by
  apply List.ext_getElem (by simp [PathsData.newRows, pathInput, pathCode]; rfl)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_ofFn, PathsData.newRows, List.getElem_range]
  exact input.newRow_eq ⟨i, by simpa [pathInput, pathCode] using h₁⟩

theorem facePos_baseVertex : input.facePos input.baseVertex = 0 := by
  have h : ∃ t, t < Star.period input.rotation input.face ∧
      ((G input).dartPair (Star.walk input.rotation input.face t)).1 = input.baseVertex :=
    ⟨0, input.facePeriod_pos, rfl⟩
  unfold facePos
  rw [dite_eq_left h]
  exact (Nat.find_eq_zero h).mpr ⟨input.facePeriod_pos, rfl⟩

theorem newFace_eq : (input.pathInput (oddMarks input)).plainDart
    (input.pathInput (oddMarks input)).face =
    input.pathsData.newFace := by
  change input.plainDart (Star.walk input.rotation input.face
      (input.pinPos (input.sortedPins.length - 1))) = _
  unfold PathsData.newFace
  rw [visits_length]
  rcases Nat.eq_zero_or_pos input.sortedPins.length with h | h
  · have hv : input.pathsData.visits = [] := by
      rw [visits_eq, List.map_eq_nil_iff]; exact List.length_eq_zero_iff.mp h
    have : input.pinPos 0 = 0 := by
      unfold pinPos pinAt
      rw [List.getD_eq_default _ _ (by omega)]
      exact input.facePos_baseVertex
    rw [hv, h, Nat.zero_sub, this, show ([] : List (ℕ × ℕ)).getD 0 (0, 0) = (0, 0) from rfl,
      walkList_getD _ (by have := input.edges_pos; omega)]
  · rw [visits_getD _ (by omega), walkList_getD _ (input.pinPos_lt _ (by omega))]

theorem newEdges_eq : (input.pathCode (oddMarks input)).edges = input.pathsData.newEdges := by
  unfold pathCode PathsData.newEdges
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [pathsData, GraphCode.toPlanarHomMixedCode, List.map_map]
    exact (List.map_id' _).symm
  · rw [chords_eq]
    apply List.map_congr_left
    intro j hj
    have hj' := ((input.mem_chordList _ j).mp hj).1
    rw [visits_getD _ (by omega), visits_getD _ hj']

/-- **The list program computes the paths through the pin corners**: the record
of the input with paths through the pin corners, marked at the vertices of odd
degree, is the list record of the plain data of the input. -/
theorem record_pathInput : (input.pathInput (oddMarks input)).record =
    input.pathsData.pathRecord := by
  unfold record PathsData.pathRecord
  have hg : (input.pathInput (oddMarks input)).graph =
      ⟨input.pathsData.1.1.1.vertices, input.pathsData.newEdges⟩ := by
    rw [pathInput_graph, ← newEdges_eq]; rfl
  exact Prod.ext hg (Prod.ext input.newRows_eq (Prod.ext input.newFace_eq rfl))

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
