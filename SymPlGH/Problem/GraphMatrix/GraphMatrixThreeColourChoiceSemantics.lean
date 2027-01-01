module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.DSimpPercent

/-!
# Three colour choices as a maximum independent set

For every source vertex there are three choice vertices. The local
triangle permits at most one choice, and a same-colour conflict edge
forbids equal choices at the endpoints of each source edge occurrence.
The source edge list may contain loops and repetitions.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

/-- Proper colours of an ordered graph edge list. -/
def ProperThreeColouring {n : ℕ} (edges : List (Fin n × Fin n))
    (colour : Fin n → Fin 3) : Prop :=
  ∀ edge ∈ edges, colour edge.1 ≠ colour edge.2

/-- The choice-vertex independent-set predicate. Its first component
is the collection of local triangles; the second is the conflict-edge
collection. -/
def ThreeChoiceIndependent {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3)) : Prop :=
  (∀ vertex colour other,
      (vertex, colour) ∈ selected →
      (vertex, other) ∈ selected → colour = other) ∧
  (∀ edge ∈ edges, ∀ colour,
      ¬ ((edge.1, colour) ∈ selected ∧
         (edge.2, colour) ∈ selected))

/-- The selected choice vertices of a proper three-colouring. -/
def threeChoiceSelection {n : ℕ} (colour : Fin n → Fin 3) :
    Finset (Fin n × Fin 3) := by
  classical
  exact Finset.univ.image (fun vertex => (vertex, colour vertex))

/-- A choice belongs to the selection of a colouring exactly when it is the colour of its vertex. -/
theorem mem_threeChoiceSelection {n : ℕ}
    (colour : Fin n → Fin 3) (vertex : Fin n) (choice : Fin 3) :
    (vertex, choice) ∈ threeChoiceSelection colour ↔
      colour vertex = choice := by
  classical
  simp [threeChoiceSelection, Prod.mk.injEq]

/-- The selection of a colouring has one choice per vertex. -/
theorem threeChoiceSelection_card {n : ℕ}
    (colour : Fin n → Fin 3) :
    (threeChoiceSelection colour).card = n := by
  classical
  unfold threeChoiceSelection
  rw [Finset.card_image_of_injective]
  · simp
  · intro first second h
    exact congrArg Prod.fst h

/-- The selection of a proper colouring is independent in the choice graph. -/
theorem threeChoiceSelection_independent {n : ℕ}
    (edges : List (Fin n × Fin n))
    (colour : Fin n → Fin 3)
    (hproper : ProperThreeColouring edges colour) :
    ThreeChoiceIndependent edges (threeChoiceSelection colour) := by
  constructor
  · intro vertex first second hfirst hsecond
    rw [mem_threeChoiceSelection] at hfirst hsecond
    exact hfirst.symm.trans hsecond
  · intro edge hedge choice hboth
    have hleft := (mem_threeChoiceSelection colour edge.1 choice).mp hboth.1
    have hright := (mem_threeChoiceSelection colour edge.2 choice).mp hboth.2
    exact hproper edge hedge (hleft.trans hright.symm)

/-- Local triangles and a total of `n` selected vertices force exactly
one colour choice at every one of the `n` source vertices. -/
theorem threeChoiceIndependent_existsUnique {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3))
    (hcard : selected.card = n)
    (hind : ThreeChoiceIndependent edges selected) :
    ∀ vertex : Fin n, ∃! colour : Fin 3,
      (vertex, colour) ∈ selected := by
  classical
  have hinj : Set.InjOn Prod.fst (↑selected : Set (Fin n × Fin 3)) := by
    intro first hfirst second hsecond hsame
    cases first with
    | mk first_vertex firstColour =>
      cases second with
      | mk second_vertex secondColour =>
        dsimp at hsame
        subst second_vertex
        have hcolour := hind.1 first_vertex firstColour secondColour
          hfirst hsecond
        simp [hcolour]
  have hprojection : (selected.image Prod.fst).card = n := by
    rw [Finset.card_image_iff.mpr hinj, hcard]
  have hfull : selected.image Prod.fst =
      (Finset.univ : Finset (Fin n)) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa using hprojection.symm.le
  intro vertex
  have hmem : vertex ∈ selected.image Prod.fst := by
    rw [hfull]
    simp
  obtain ⟨pair, hpair, hpvertex⟩ := Finset.mem_image.mp hmem
  rcases pair with ⟨pairVertex, pairColour⟩
  dsimp at hpvertex
  subst pairVertex
  refine ⟨pairColour, ?_, ?_⟩
  · exact hpair
  · intro other hother
    exact (hind.1 vertex pairColour other hpair hother).symm

/-- Decode a size-`n` independent choice set by its unique choices. -/
noncomputable def threeChoiceDecode {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3))
    (hcard : selected.card = n)
    (hind : ThreeChoiceIndependent edges selected) : Fin n → Fin 3 :=
  fun vertex => Classical.choose
    (threeChoiceIndependent_existsUnique edges selected hcard hind vertex)

/-- The decoded colour of a vertex is selected. -/
theorem threeChoiceDecode_mem {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3))
    (hcard : selected.card = n)
    (hind : ThreeChoiceIndependent edges selected)
    (vertex : Fin n) :
    (vertex, threeChoiceDecode edges selected hcard hind vertex) ∈ selected :=
  (Classical.choose_spec
    (threeChoiceIndependent_existsUnique edges selected hcard hind vertex)).1

/-- Decoding an independent selection of the right size gives a proper colouring. -/
theorem threeChoiceDecode_proper {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3))
    (hcard : selected.card = n)
    (hind : ThreeChoiceIndependent edges selected) :
    ProperThreeColouring edges
      (threeChoiceDecode edges selected hcard hind) := by
  intro edge hedge heq
  exact hind.2 edge hedge
    (threeChoiceDecode edges selected hcard hind edge.1)
    ⟨threeChoiceDecode_mem edges selected hcard hind edge.1,
      by simpa [heq] using
        (threeChoiceDecode_mem edges selected hcard hind edge.2)⟩

/-- Decoding the selection of a colouring returns the colouring. -/
theorem threeChoiceDecode_selection {n : ℕ}
    (edges : List (Fin n × Fin n))
    (colour : Fin n → Fin 3)
    (hproper : ProperThreeColouring edges colour) :
    threeChoiceDecode edges (threeChoiceSelection colour)
      (threeChoiceSelection_card colour)
      (threeChoiceSelection_independent edges colour hproper) = colour := by
  funext vertex
  have hmem := threeChoiceDecode_mem edges (threeChoiceSelection colour)
    (threeChoiceSelection_card colour)
    (threeChoiceSelection_independent edges colour hproper) vertex
  exact ((mem_threeChoiceSelection colour vertex _).mp hmem).symm

/-- The selection of a decoded colouring is the original selection. -/
theorem threeChoiceSelection_decode {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3))
    (hcard : selected.card = n)
    (hind : ThreeChoiceIndependent edges selected) :
    threeChoiceSelection (threeChoiceDecode edges selected hcard hind) =
      selected := by
  classical
  ext pair
  constructor
  · intro hmem
    have hchoice :=
      (mem_threeChoiceSelection _ pair.1 pair.2).mp hmem
    simpa [hchoice] using
      (threeChoiceDecode_mem edges selected hcard hind pair.1)
  · intro hmem
    have hchoice := hind.1 pair.1 pair.2
      (threeChoiceDecode edges selected hcard hind pair.1)
      hmem (threeChoiceDecode_mem edges selected hcard hind pair.1)
    exact (mem_threeChoiceSelection _ pair.1 pair.2).mpr hchoice.symm

/-- Proper colourings and size-`n` independent choice sets correspond
bijectively, including for source loops and duplicate edge occurrences. -/
noncomputable def properThreeColouringChoiceEquiv {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    {colour : Fin n → Fin 3 // ProperThreeColouring edges colour} ≃
      {selected : Finset (Fin n × Fin 3) //
        selected.card = n ∧ ThreeChoiceIndependent edges selected} := by
  classical
  refine
    { toFun := fun colour =>
        ⟨threeChoiceSelection colour.val,
          threeChoiceSelection_card colour.val,
          threeChoiceSelection_independent edges colour.val colour.prop⟩
      invFun := fun selected =>
        ⟨threeChoiceDecode edges selected.val selected.prop.1 selected.prop.2,
          threeChoiceDecode_proper edges selected.val selected.prop.1 selected.prop.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro colour
    apply Subtype.ext
    exact threeChoiceDecode_selection edges colour.val colour.prop
  · intro selected
    apply Subtype.ext
    exact threeChoiceSelection_decode edges selected.val selected.prop.1
      selected.prop.2

/-- The three unordered edges of each local three-choice triangle,
oriented by the fixed colour order. -/
def threeChoiceTriangleEdges (n : ℕ) :
    List ((Fin n × Fin 3) × (Fin n × Fin 3)) :=
  (List.finRange n).flatMap fun vertex =>
    (List.finRange 3).flatMap fun first =>
      ((List.finRange 3).filter fun second => first < second).map
        fun second => ((vertex, first), (vertex, second))

/-- One same-colour conflict edge per source edge and colour. -/
def threeChoiceConflictEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List ((Fin n × Fin 3) × (Fin n × Fin 3)) :=
  edges.flatMap fun edge => List.ofFn fun colour : Fin 3 =>
    ((edge.1, colour), (edge.2, colour))

/-- The edges of the three-choice graph: triangles on the colour choices of each vertex and
    conflict edges for each edge. -/
def threeChoiceEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List ((Fin n × Fin 3) × (Fin n × Fin 3)) :=
  threeChoiceTriangleEdges n ++ threeChoiceConflictEdges edges

/-- There are three triangle edges per vertex. -/
@[simp] theorem threeChoiceTriangleEdges_length (n : ℕ) :
    (threeChoiceTriangleEdges n).length = n * 3 := by
  have hrow (vertex : Fin n) :
      ((List.finRange 3).flatMap fun first =>
        ((List.finRange 3).filter fun second => first < second).map
          fun second => ((vertex, first), (vertex, second))).length = 3 := by
    simp only [List.length_flatMap, List.length_map]
    decide
  simp [threeChoiceTriangleEdges, hrow]

/-- There are three conflict edges per source edge. -/
@[simp] theorem threeChoiceConflictEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (threeChoiceConflictEdges edges).length = edges.length * 3 := by
  simp [threeChoiceConflictEdges]

/-- The choice graph has three triangle edges per vertex and three conflict edges per source edge. -/
@[simp] theorem threeChoiceEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (threeChoiceEdges edges).length = n * 3 + edges.length * 3 := by
  simp [threeChoiceEdges]

/-- The triangle edges join two distinct choices at the same vertex. -/
theorem mem_threeChoiceTriangleEdges {n : ℕ}
    (edge : (Fin n × Fin 3) × (Fin n × Fin 3)) :
    edge ∈ threeChoiceTriangleEdges n ↔
      ∃ (vertex : Fin n) (first second : Fin 3),
        first < second ∧
        edge = ((vertex, first), (vertex, second)) := by
  simp only [threeChoiceTriangleEdges, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨vertex, first, second, hlt, hedge⟩
    exact ⟨vertex, first, second, of_decide_eq_true hlt, hedge.symm⟩
  · rintro ⟨vertex, first, second, hlt, rfl⟩
    exact ⟨vertex, first, second, decide_eq_true hlt, rfl⟩

/-- The conflict edges join the same colour at the two endpoints of a source edge. -/
theorem mem_threeChoiceConflictEdges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (edge : (Fin n × Fin 3) × (Fin n × Fin 3)) :
    edge ∈ threeChoiceConflictEdges edges ↔
      ∃ sourceEdge ∈ edges, ∃ colour : Fin 3,
        edge = ((sourceEdge.1, colour), (sourceEdge.2, colour)) := by
  simp only [threeChoiceConflictEdges, List.mem_flatMap, List.mem_ofFn]
  constructor
  · rintro ⟨sourceEdge, hsource, colour, hedge⟩
    exact ⟨sourceEdge, hsource, colour, hedge.symm⟩
  · rintro ⟨sourceEdge, hsource, colour, rfl⟩
    exact ⟨sourceEdge, hsource, colour, rfl⟩

/-- The explicit one-hot edge list implements exactly the abstract
triangle and conflict predicate used by the colouring equivalence. -/
theorem threeChoiceIndependent_iff_edges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3)) :
    ThreeChoiceIndependent edges selected ↔
      ∀ edge ∈ threeChoiceEdges edges,
        ¬ (edge.1 ∈ selected ∧ edge.2 ∈ selected) := by
  constructor
  · intro hind edge hedge
    rcases List.mem_append.mp hedge with htriangle | hconflict
    · obtain ⟨vertex, first, second, hlt, rfl⟩ :=
        (mem_threeChoiceTriangleEdges edge).mp htriangle
      rintro ⟨hfirst, hsecond⟩
      exact (ne_of_lt hlt) (hind.1 vertex first second hfirst hsecond)
    · obtain ⟨sourceEdge, hsource, colour, rfl⟩ :=
        (mem_threeChoiceConflictEdges edges edge).mp hconflict
      exact hind.2 sourceEdge hsource colour
  · intro hind
    constructor
    · intro vertex first second hfirst hsecond
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hind _
          (List.mem_append.mpr (Or.inl
            ((mem_threeChoiceTriangleEdges _).mpr
              ⟨vertex, first, second, hlt, rfl⟩)))
          ⟨hfirst, hsecond⟩
      · exact hind _
          (List.mem_append.mpr (Or.inl
            ((mem_threeChoiceTriangleEdges _).mpr
              ⟨vertex, second, first, hgt, rfl⟩)))
          ⟨hsecond, hfirst⟩
    · intro sourceEdge hsource colour
      exact hind _
        (List.mem_append.mpr (Or.inr
          ((mem_threeChoiceConflictEdges edges _).mpr
            ⟨sourceEdge, hsource, colour, rfl⟩)))

/-- The same ordered edge list with source vertex and colour flattened
to the public numeric vertex type. -/
def threeChoiceNumericEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (n * 3) × Fin (n * 3)) :=
  (threeChoiceEdges edges).map fun edge =>
    (finProdFinEquiv edge.1, finProdFinEquiv edge.2)

/-- The numeric choice graph has three triangle edges per vertex and three conflict edges per
    source edge. -/
@[simp] theorem threeChoiceNumericEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (threeChoiceNumericEdges edges).length =
      n * 3 + edges.length * 3 := by
  simp [threeChoiceNumericEdges]

/-- A checked graph-matrix source for the one-hot construction. -/
def threeChoiceGraphCode {n : ℕ}
    (edges : List (Fin n × Fin n)) : Code :=
  ofEdges (n * 3) (threeChoiceNumericEdges edges)

/-- Independence on the numeric graph decodes to the same triangle and
conflict conditions on the three-choice vertices. -/
theorem threeChoiceIndependent_iff_numericEdges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3)) :
    ThreeChoiceIndependent edges selected ↔
      ∀ edge ∈ threeChoiceNumericEdges edges,
        ¬ ((finProdFinEquiv.symm edge.1) ∈ selected ∧
           (finProdFinEquiv.symm edge.2) ∈ selected) := by
  rw [threeChoiceIndependent_iff_edges]
  constructor
  · intro hind edge hedge
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hedge
    simpa only [Equiv.symm_apply_apply] using hind original horiginal
  · intro hind original horiginal
    have hnumeric :
        (finProdFinEquiv original.1, finProdFinEquiv original.2) ∈
          threeChoiceNumericEdges edges :=
      List.mem_map.mpr ⟨original, horiginal, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hind _ hnumeric

/-- A numeric vertex set is independent in the explicit checked graph
edge list. -/
def ThreeChoiceNumericIndependent {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin (n * 3))) : Prop :=
  ∀ edge ∈ threeChoiceNumericEdges edges,
    ¬ (edge.1 ∈ selected ∧ edge.2 ∈ selected)

/-- An index lies in the numeric selection exactly when its pair lies in the selection. -/
theorem mem_threeChoiceNumericSelection_iff {n : ℕ}
    (selected : Finset (Fin n × Fin 3))
    (index : Fin (n * 3)) :
    index ∈ finProdFinEquiv.finsetCongr selected ↔
      finProdFinEquiv.symm index ∈ selected := by
  simp [Equiv.finsetCongr_apply]

/-- A selection is independent exactly when its numeric form is independent. -/
theorem threeChoiceIndependent_iff_numericSelection {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n × Fin 3)) :
    ThreeChoiceIndependent edges selected ↔
      ThreeChoiceNumericIndependent edges
        (finProdFinEquiv.finsetCongr selected) := by
  rw [threeChoiceIndependent_iff_numericEdges]
  simp only [ThreeChoiceNumericIndependent,
    mem_threeChoiceNumericSelection_iff]

/-- The one-hot bijection as actual numeric independent vertex sets
of the printed graph. -/
noncomputable def properThreeColouringNumericChoiceEquiv {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    {colour : Fin n → Fin 3 // ProperThreeColouring edges colour} ≃
      {selected : Finset (Fin (n * 3)) //
        selected.card = n ∧ ThreeChoiceNumericIndependent edges selected} := by
  classical
  let transport :
      {selected : Finset (Fin n × Fin 3) //
        selected.card = n ∧ ThreeChoiceIndependent edges selected} ≃
      {selected : Finset (Fin (n * 3)) //
        selected.card = n ∧ ThreeChoiceNumericIndependent edges selected} :=
    finProdFinEquiv.finsetCongr.subtypeEquiv (by
      intro selected
      simp only [Equiv.finsetCongr_apply, Finset.card_map]
      exact and_congr Iff.rfl
        (threeChoiceIndependent_iff_numericSelection edges selected))
  exact (properThreeColouringChoiceEquiv edges).trans transport

/-- The number of proper three-colourings equals the number of numeric choices. -/
theorem properThreeColouring_card_eq_numericChoice_card {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    Nat.card {colour : Fin n → Fin 3 //
      ProperThreeColouring edges colour} =
    Nat.card {selected : Finset (Fin (n * 3)) //
      selected.card = n ∧ ThreeChoiceNumericIndependent edges selected} :=
  Nat.card_congr (properThreeColouringNumericChoiceEquiv edges)

end SymPlGH.Problem.GraphMatrix
