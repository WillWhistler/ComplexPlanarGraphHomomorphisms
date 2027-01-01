module

public import SymPlGH.Paper.Witnesses.FaceSurgeryChordFaces
public import SymPlGH.Paper.Witnesses.FaceSurgeryStarInput
public import PlanarHom.RotationRowsEulerTransport
public import SymPlGH.Paper.Witnesses.IncidenceConnected

/-!
# Paths through the pin corners of one face

For a pinned plane input, list the pinned vertices in the order in which the
walk around the prescribed face first meets them, and let some of them be
marked (the pins of odd degree; their number is even). Pair consecutive marked
pins in this order, the first with the second, the third with the fourth, and so
on, and for each pair draw a path just inside the face through every pinned
vertex between them, one new edge between successive visits (for the one-face theorem of
Section 48). The result is again a pinned plane
input with the same pins: the new graph has a genus-zero rotation system whose
central face has a corner at every pin.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open PlanarCounting.Statement
open Equiv

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q)

/-- The multigraph of the input. -/
abbrev G := codeGraph input.graph input.valid

/-- The first position of the walk around the prescribed face at which it
leaves `v`. -/
def facePos (v : Fin input.graph.vertices) : ℕ :=
  if h : ∃ t, t < Star.period input.rotation input.face ∧
      ((G input).dartPair (Star.walk input.rotation input.face t)).1 = v then Nat.find h else 0

theorem facePos_spec {v : Fin input.graph.vertices} (hv : v ∈ input.pinnedVertices) :
    input.facePos v < Star.period input.rotation input.face ∧
      ((G input).dartPair (Star.walk input.rotation input.face (input.facePos v))).1 = v := by
  have h : ∃ t, t < Star.period input.rotation input.face ∧
      ((G input).dartPair (Star.walk input.rotation input.face t)).1 = v := by
    obtain ⟨c, hc⟩ := (input.mem_pinnedVertices v).mp hv
    obtain ⟨a, ha, hf⟩ := input.cofacial _ hc input.edges_pos
    obtain ⟨t, ht, hw⟩ := exists_walk_pos input.rotation input.face a hf
    exact ⟨t, ht, by rw [hw]; exact ha⟩
  unfold facePos
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- The pinned vertices in the order of the walk around the prescribed face. -/
def sortedPins : List (Fin input.graph.vertices) :=
  input.pinnedVertices.mergeSort (fun a b => decide (input.facePos a ≤ input.facePos b))

theorem sortedPins_perm : input.sortedPins.Perm input.pinnedVertices := List.mergeSort_perm _ _

theorem sortedPins_nodup : input.sortedPins.Nodup :=
  input.sortedPins_perm.nodup_iff.mpr input.pinnedVertices_nodup

theorem mem_sortedPins (v) : v ∈ input.sortedPins ↔ v ∈ input.pinnedVertices :=
  input.sortedPins_perm.mem_iff

/-- The base vertex of the prescribed face. -/
def baseVertex : Fin input.graph.vertices := ((G input).dartPair input.face).1

/-- The `j`-th pinned vertex along the face. -/
def pinAt (j : ℕ) : Fin input.graph.vertices := input.sortedPins.getD j input.baseVertex

/-- Its walk position. -/
def pinPos (j : ℕ) : ℕ := input.facePos (input.pinAt j)

theorem pinAt_mem {j : ℕ} (hj : j < input.sortedPins.length) :
    input.pinAt j ∈ input.pinnedVertices := by
  rw [← mem_sortedPins, pinAt, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem pinPos_strictMono {i j : ℕ} (hij : i < j) (hj : j < input.sortedPins.length) :
    input.pinPos i < input.pinPos j := by
  have hsorted := List.pairwise_mergeSort (le := fun a b => decide
      (input.facePos a ≤ input.facePos b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) input.pinnedVertices
  have hle : input.pinPos i ≤ input.pinPos j := by
    have hj' : j < (input.pinnedVertices.mergeSort
        fun a b => decide (input.facePos a ≤ input.facePos b)).length := hj
    have := List.pairwise_iff_getElem.mp hsorted i j (by omega) hj' hij
    simp only [decide_eq_true_eq] at this
    unfold pinPos pinAt
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    exact this
  have hne : input.pinAt i ≠ input.pinAt j := by
    unfold pinAt
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    intro h
    have := (List.Nodup.getElem_inj_iff input.sortedPins_nodup).mp h
    omega
  have hposne : input.pinPos i ≠ input.pinPos j := by
    intro h
    apply hne
    rw [← (input.facePos_spec (input.pinAt_mem (by omega : i < _))).2,
      ← (input.facePos_spec (input.pinAt_mem hj)).2]
    unfold pinPos at h
    rw [h]
  omega

/-- The chords: `j` is chosen when an odd number of marked pins lies among the
first `j + 1` pins along the face, and `j + 1` is a pin. -/
def chordList (marked : Fin input.graph.vertices → Bool) : List ℕ :=
  (List.range input.sortedPins.length).filter fun j =>
    decide (j + 1 < input.sortedPins.length) &&
      decide (((List.range (j + 1)).filter fun i => marked (input.pinAt i)).length % 2 = 1)

theorem chordList_nodup (marked) : (input.chordList marked).Nodup :=
  (List.nodup_range).filter _

theorem mem_chordList (marked) (j : ℕ) :
    j ∈ input.chordList marked ↔ j + 1 < input.sortedPins.length ∧
      ((List.range (j + 1)).filter fun i => marked (input.pinAt i)).length % 2 = 1 := by
  simp only [chordList, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro h; exact ⟨by omega, h⟩

/-- **The input with paths through the pin corners**: one new edge from the
`j`-th to the `(j+1)`-th pin along the face for each chosen `j`, listed after
the old edges. -/
def pathCode (marked : Fin input.graph.vertices → Bool) : GraphCode where
  vertices := input.graph.vertices
  edges := input.graph.edges ++
    (input.chordList marked).map fun j => ((input.pinAt j).val, (input.pinAt (j + 1)).val)

theorem pathCode_valid (marked) : (input.pathCode marked).Valid := by
  intro e
  have hm : (input.pathCode marked).edges.get e ∈ (input.pathCode marked).edges := List.get_mem _ _
  change ((input.pathCode marked).edges.get e).1 < input.graph.vertices ∧
    ((input.pathCode marked).edges.get e).2 < input.graph.vertices
  generalize (input.pathCode marked).edges.get e = p at hm ⊢
  simp only [pathCode, List.mem_append, List.mem_map] at hm
  rcases hm with hm | ⟨j, -, rfl⟩
  · obtain ⟨i, hi⟩ := List.get_of_mem hm
    have := input.valid i
    rw [hi] at this
    exact this
  · exact ⟨(input.pinAt _).isLt, (input.pinAt _).isLt⟩

variable (marked : Fin input.graph.vertices → Bool)

/-- The chosen chords, as a finite set. -/
def chords : Finset ℕ := (input.chordList marked).toFinset

/-- The chords listed in order. -/
def chordEquiv : Fin (input.chordList marked).length ≃ input.chords marked :=
  Equiv.ofBijective (fun i => ⟨(input.chordList marked)[i], by simp [chords]⟩)
    ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff (input.chordList_nodup marked)).mp
        (congrArg Subtype.val h)),
      fun ⟨j, hj⟩ => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hj)
        exact ⟨⟨i, hi⟩, rfl⟩⟩

theorem pathCode_length :
    input.graph.edges.length + (input.chordList marked).length =
        (input.pathCode marked).edges.length := by
  simp [pathCode]

/-- The corner darts along the face. -/
def cornerDart (j : ℕ) : Dart (Fin input.graph.edges.length) :=
  Star.walk input.rotation input.face (input.pinPos j)

theorem tail_cornerDart {j : ℕ} (hj : j < input.sortedPins.length) :
    Chord.tail (G := G input) input.cornerDart j = input.pinAt j :=
  (input.facePos_spec (input.pinAt_mem hj)).2

theorem pathCode_get_inl (e : Fin input.graph.edges.length)
    (h : (e : ℕ) < (input.pathCode marked).edges.length) :
    (input.pathCode marked).edges[(e : ℕ)]'h = input.graph.edges[(e : ℕ)] :=
  List.getElem_append_left e.isLt

theorem pathCode_get_inr (i : Fin (input.chordList marked).length)
    (h : input.graph.edges.length + (i : ℕ) < (input.pathCode marked).edges.length) :
    (input.pathCode marked).edges[input.graph.edges.length + (i : ℕ)]'h =
      ((input.pinAt (input.chordList marked)[(i : ℕ)]).val,
        (input.pinAt ((input.chordList marked)[(i : ℕ)] + 1)).val) := by
  simp only [pathCode]
  rw [List.getElem_append_right (by omega)]
  simp

theorem chordEquiv_symm_val (j : input.chords marked) :
    (j : ℕ) = (input.chordList marked)[(((input.chordEquiv marked).symm j : Fin _) : ℕ)] := by
  conv_lhs => rw [← (input.chordEquiv marked).apply_symm_apply j]
  rfl

/-- The code graph is the graph with chords. -/
def pathEquiv : IncidenceEquiv
    (chordGraph (G input) input.pinAt (input.chords marked))
    (codeGraph (input.pathCode marked) (input.pathCode_valid marked)) where
  vertex := Equiv.refl _
  edge := (Equiv.sumCongr (Equiv.refl _) (input.chordEquiv marked).symm).trans
    (finSumFinEquiv.trans (finCongr (pathCode_length input marked)))
  src_eq := by
    rintro (e | j) <;> apply Fin.ext
    · change ((input.pathCode marked).edges[(e : ℕ)]'(by
          have := e.isLt; simp [pathCode]; omega)).1 = (input.graph.edges[(e : ℕ)]).1
      rw [pathCode_get_inl]
    · change ((input.pathCode marked).edges[input.graph.edges.length +
          (((input.chordEquiv marked).symm j : Fin _) : ℕ)]'(by
          have := ((input.chordEquiv marked).symm j).isLt; simp [pathCode])).1 =
        (input.pinAt (j : ℕ)).val
      rw [pathCode_get_inr, ← chordEquiv_symm_val]
  dst_eq := by
    rintro (e | j) <;> apply Fin.ext
    · change ((input.pathCode marked).edges[(e : ℕ)]'(by
          have := e.isLt; simp [pathCode]; omega)).2 = (input.graph.edges[(e : ℕ)]).2
      rw [pathCode_get_inl]
    · change ((input.pathCode marked).edges[input.graph.edges.length +
          (((input.chordEquiv marked).symm j : Fin _) : ℕ)]'(by
          have := ((input.chordEquiv marked).symm j).isLt; simp [pathCode])).2 =
        (input.pinAt ((j : ℕ) + 1)).val
      rw [pathCode_get_inr, ← chordEquiv_symm_val]

theorem chords_lt (j : ℕ) (hj : j ∈ input.chords marked) : j + 1 < input.sortedPins.length :=
  ((input.mem_chordList marked j).mp (List.mem_toFinset.mp hj)).1

theorem corner_tail_inj : ∀ i j, i < input.sortedPins.length → j < input.sortedPins.length →
    Chord.tail (G := G input) (fun j => Star.walk input.rotation input.face (input.pinPos j)) i =
      Chord.tail (G := G input) (fun j => Star.walk input.rotation input.face (input.pinPos j)) j →
        i = j := by
  intro i j hi hj h
  have h' : input.pinAt i = input.pinAt j := by
    rw [← input.tail_cornerDart hi, ← input.tail_cornerDart hj]; exact h
  unfold pinAt at h'
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h'
  exact (List.Nodup.getElem_inj_iff input.sortedPins_nodup).mp h'

theorem pinPos_lt_period (j : ℕ) (hj : j < input.sortedPins.length) :
    input.pinPos j < Star.period input.rotation input.face :=
  (input.facePos_spec (input.pinAt_mem hj)).1

/-- The graph with chords drawn at the corner darts is the graph with chords
between consecutive pins. -/
def tailEquiv : IncidenceEquiv
    (chordGraph (G input) (Chord.tail (G := G input)
      (fun j => Star.walk input.rotation input.face (input.pinPos j))) (input.chords marked))
    (chordGraph (G input) input.pinAt (input.chords marked)) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  src_eq := by
    rintro (e | j)
    · rfl
    · exact (input.tail_cornerDart (by have := input.chords_lt marked j j.2; omega)).symm
  dst_eq := by
    rintro (e | j)
    · rfl
    · exact (input.tail_cornerDart (input.chords_lt marked j j.2)).symm

/-- The chord rotation system on the graph with chords. -/
def chordRows := Chord.rows input.rotation
    (fun j => Star.walk input.rotation input.face (input.pinPos j))
    input.corner_tail_inj (input.chords_lt marked)

/-- The identification of the graph with chords with the code graph. -/
def fullEquiv := (input.tailEquiv marked).trans (input.pathEquiv marked)

/-- The rotation system of the code with paths. -/
def pathRows : RotationRows (codeGraph (input.pathCode marked) (input.pathCode_valid marked)) :=
  (input.chordRows marked).transport (input.fullEquiv marked)

end PinnedFaceInput

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q) (marked : Fin input.graph.vertices → Bool)

theorem pathRows_face_step (x : Dart (Fin input.graph.edges.length ⊕ input.chords marked)) :
    (input.fullEquiv marked).darts ((input.chordRows marked).facePerm x) =
      (input.pathRows marked).facePerm ((input.fullEquiv marked).darts x) :=
  (RotationRows.transport_face_step (input.chordRows marked) (input.fullEquiv marked) x).symm

theorem pathRows_euler : (input.pathCode marked).vertices + Fintype.card
    (input.pathRows marked).Face =
    (input.pathCode marked).edges.length + 2 := by
  have e := Chord.euler_rows input.rotation input.face
    (fun _ _ hij hj => input.pinPos_strictMono hij hj) input.pinPos_lt_period
    input.corner_tail_inj (input.chords_lt marked) input.connected (by
      rw [Fintype.card_fin, Fintype.card_fin]
      change _ + Nat.card _ = _
      rw [Nat.card_eq_fintype_card]
      exact input.genusZero input.edges_pos)
  have hc : Fintype.card (input.pathRows marked).Face = count
      (input.chordRows marked).facePerm := by
    rw [← Nat.card_eq_fintype_card]
    exact RotationRows.transport_face_count (input.chordRows marked) (input.fullEquiv marked)
  rw [hc]
  change _ + count (input.chordRows marked).facePerm = _
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at e
  rw [← pathCode_length input marked]
  have hJ : (input.chords marked).card = (input.chordList marked).length :=
    List.toFinset_card_of_nodup (input.chordList_nodup marked)
  change input.graph.vertices + _ = _
  rw [← hJ]
  exact e

/-- **The input with paths through the pin corners** (Section 48): the
code with the new edges, its genus-zero rotation system, the central face as
prescribed face, and the same pins, each with a corner on the central face. -/
def pathInput : PinnedFaceInput q where
  graph := input.pathCode marked
  valid := input.pathCode_valid marked
  rotation := input.pathRows marked
  connected := connected_of_incidenceEquiv (input.fullEquiv marked)
    (chordGraph_connected (G input) _ _ input.connected)
  genusZero := fun _ => input.pathRows_euler marked
  face := (input.fullEquiv marked).darts (Chord.central
      (J := input.chords marked) input.rotation input.face
    input.pinPos input.sortedPins.length)
  pins := input.pins
  cofacial := by
    intro p hp _
    have hv : p.1 ∈ input.sortedPins := (input.mem_sortedPins _).mpr
      ((input.mem_pinnedVertices _).mpr ⟨p.2, hp⟩)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    refine ⟨(input.fullEquiv marked).darts (Chord.pinDart input.rotation input.face input.pinPos
      (input.chords marked) j), ?_, ?_⟩
    · rw [IncidenceEquiv.dart_host]
      have h₀ : ((chordGraph (G input) (Chord.tail (G := G input)
          (fun j => Star.walk input.rotation input.face (input.pinPos j)))
              (input.chords marked)).dartPair
            (Chord.pinDart input.rotation input.face input.pinPos (input.chords marked) j)).1 =
          input.pinAt j := by
        unfold Chord.pinDart
        split_ifs
        · rw [Chord.host_fw]; exact input.tail_cornerDart hj
        · rw [Chord.host_old]; exact input.tail_cornerDart hj
      rw [h₀]
      exact (List.getD_eq_getElem _ _ hj).trans hjv
    · apply Quotient.sound
      change (input.pathRows marked).facePerm.SameCycle _ _
      have hs := Chord.pinDart_central input.rotation input.face
          (fun _ _ hij hj => input.pinPos_strictMono hij hj) input.pinPos_lt_period
        input.corner_tail_inj (input.chords_lt marked) input.connected (by
          rw [Fintype.card_fin, Fintype.card_fin]
          change _ + Nat.card _ = _
          rw [Nat.card_eq_fintype_card]
          exact input.genusZero input.edges_pos) j hj
      exact (sameCycle_iff_of_step _ _ (input.fullEquiv marked).darts
          (input.pathRows_face_step marked) _ _).mp
        hs

theorem pathInput_pins : (input.pathInput marked).pins = input.pins := rfl

theorem pathInput_graph : (input.pathInput marked).graph = input.pathCode marked := rfl

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
