module

public import SymPlGH.Problem.Matching.MatchingEdgeWeights

/-!
# From matching-palette ports to graph-edge flags

A right row is a graph edge with two ordered flags. Unit incidence on both
sides identifies its flags with the left vertex ports, even in the presence
of parallel edges. These equivalences use only well-formedness, not
planarity or edge weights.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge

noncomputable section

/-- Replace each right row's dependent port index by `Fin 2`. -/
def rightFlagPortEquiv {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (Fin code.right.length × Fin 2) ≃ RowPort code.right :=
  (Equiv.sigmaEquivProdOfEquiv (fun row =>
    finCongr (rightRow_arity_two degrees weights code hcode row))).symm

/-- A left vertex port is the unique flag of one right graph-edge row. -/
def leftPortFlagEquiv {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    RowPort code.left ≃ Fin code.right.length × Fin 2 :=
  ((sidePortEquiv code.left hcode.2.2.1).trans
    (sidePortEquiv code.right hcode.2.2.2).symm).trans
      (rightFlagPortEquiv degrees weights code hcode).symm

/-- The left vertex incident with one flag of a right graph edge. -/
def endpointVertex {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    Fin code.left.length :=
  ((leftPortFlagEquiv degrees weights code hcode).symm (row, flag)).1

/-- The endpoint vertex of the flag of a left port is the row of that port. -/
theorem endpointVertex_of_leftPort {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : RowPort code.left) :
    endpointVertex degrees weights code hcode
      ((leftPortFlagEquiv degrees weights code hcode) position).1
      ((leftPortFlagEquiv degrees weights code hcode) position).2 =
      position.1 := by
  simp [endpointVertex]

/-- The assignment induced by an edge selection gives a left port the selection bit of the row that
    the port belongs to. -/
theorem selectionAssignment_at_leftPort {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (position : RowPort code.left) :
    selectionAssignment degrees weights code hcode selection
      (edgeAt code.left position) =
        selection ((leftPortFlagEquiv degrees weights code hcode position).1) := by
  let rightPosition :=
    (sidePortEquiv code.right hcode.2.2.2).symm
      (edgeAt code.left position)
  have hleft :
      (sidePortEquiv code.left hcode.2.2.1) position =
        edgeAt code.left position := rfl
  have hright :
      (rightFlagPortEquiv degrees weights code hcode).symm
        rightPosition =
          leftPortFlagEquiv degrees weights code hcode position := by
    change (rightFlagPortEquiv degrees weights code hcode).symm
      ((sidePortEquiv code.right hcode.2.2.2).symm
        ((sidePortEquiv code.left hcode.2.2.1) position)) = _
    rfl
  have hfst (right : RowPort code.right) :
      ((rightFlagPortEquiv degrees weights code hcode).symm right).1 =
        right.1 := by
    rcases right with ⟨row, port⟩
    rfl
  change selection rightPosition.1 =
    selection ((leftPortFlagEquiv degrees weights code hcode position).1)
  rw [← hfst rightPosition, hright]

/-- The selected ports at one left vertex are exactly its selected edge
flags. This statement counts the two flags of a loop separately. -/
def selectedPortFlagEquiv {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (vertex : Fin code.left.length) :
    {port : Fin (code.left.get vertex).ports.length //
      selectionAssignment degrees weights code hcode selection
        ((code.left.get vertex).ports.get port) = 1} ≃
    {flag : Fin code.right.length × Fin 2 //
      endpointVertex degrees weights code hcode flag.1 flag.2 = vertex ∧
        selection flag.1 = 1} := by
  let flagEquiv := leftPortFlagEquiv degrees weights code hcode
  refine Equiv.ofBijective (fun port => ?_) ⟨?_, ?_⟩
  ·
    let position : RowPort code.left := ⟨vertex, port.val⟩
    let flag := flagEquiv position
    refine ⟨flag, ?_, ?_⟩
    · exact endpointVertex_of_leftPort degrees weights code hcode position
    · rw [← selectionAssignment_at_leftPort degrees weights code hcode
        selection position]
      exact port.property
  · intro first second heq
    apply Subtype.ext
    have hflag :
        flagEquiv ⟨vertex, first.val⟩ =
          flagEquiv ⟨vertex, second.val⟩ :=
      congrArg Subtype.val heq
    have hpos := flagEquiv.injective hflag
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpos).2
  · intro flag
    rcases hpos : flagEquiv.symm flag.val with ⟨row, port⟩
    have hvertex : row = vertex := by
      simpa [endpointVertex, flagEquiv, hpos] using flag.property.1
    subst row
    have hflag : flagEquiv ⟨vertex, port⟩ = flag.val := by
      simpa [hpos] using flagEquiv.apply_symm_apply flag.val
    have hselected :
        selectionAssignment degrees weights code hcode selection
          ((code.left.get vertex).ports.get port) = 1 := by
      calc
        selectionAssignment degrees weights code hcode selection
            ((code.left.get vertex).ports.get port) =
            selection (flagEquiv ⟨vertex, port⟩).1 :=
          selectionAssignment_at_leftPort degrees weights code hcode
            selection ⟨vertex, port⟩
        _ = 1 := by rw [hflag]; exact flag.property.2
    refine ⟨⟨port, hselected⟩, ?_⟩
    apply Subtype.ext
    exact hflag

/-- The two flags of each right graph-edge row reach different left
vertices. A loop violates this property. -/
def NoLoops {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) : Prop :=
  ∀ row : Fin code.right.length,
    endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1

/-- Only selected edge rows need to be loopless when interpreting a
particular matching assignment. -/
def AvoidsLoops {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2) : Prop :=
  ∀ row : Fin code.right.length, selection row = 1 →
    endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1

/-- The one-hot condition counts exactly one selected flag above a given
left vertex, without assuming the graph is loopless. -/
theorem selectedFlags_card_one_of_oneHot
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (vertex : Fin code.left.length)
    (hone : IsOneHot
      (rowColours
        (selectionAssignment degrees weights code hcode selection)
        (code.left.get vertex))) :
    Fintype.card {flag : Fin code.right.length × Fin 2 //
      endpointVertex degrees weights code hcode flag.1 flag.2 = vertex ∧
        selection flag.1 = 1} = 1 := by
  classical
  have hportCard :
      Fintype.card {port : Fin (code.left.get vertex).ports.length //
        selectionAssignment degrees weights code hcode selection
          ((code.left.get vertex).ports.get port) = 1} = 1 := by
    change (Finset.univ.filter (fun port : Fin (code.left.get vertex).ports.length =>
      selectionAssignment degrees weights code hcode selection
        ((code.left.get vertex).ports.get port) = 1)).card = 1 at hone
    exact (Fintype.card_subtype _).trans hone
  exact (Fintype.card_congr
    (selectedPortFlagEquiv degrees weights code hcode selection vertex)).symm.trans
      hportCard

/-- Even when the encoded graph has loops, a one-hot assignment never
selects one: the two flags would both be selected at the same vertex. -/
theorem leftOneHot_forbids_selected_loop
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (hleft : LeftOneHot code
      (selectionAssignment degrees weights code hcode selection))
    (row : Fin code.right.length)
    (hloop : endpointVertex degrees weights code hcode row 0 =
      endpointVertex degrees weights code hcode row 1) :
    selection row ≠ 1 := by
  classical
  intro hselected
  let vertex := endpointVertex degrees weights code hcode row 0
  have hone := hleft (code.left.get vertex) (List.get_mem code.left vertex)
  have hflagCard :
      Fintype.card {flag : Fin code.right.length × Fin 2 //
        endpointVertex degrees weights code hcode flag.1 flag.2 = vertex ∧
          selection flag.1 = 1} = 1 :=
    selectedFlags_card_one_of_oneHot degrees weights code hcode
      selection vertex hone
  obtain ⟨onlyFlag, hunique⟩ := Fintype.card_eq_one_iff.mp hflagCard
  let first : {flag : Fin code.right.length × Fin 2 //
      endpointVertex degrees weights code hcode flag.1 flag.2 = vertex ∧
        selection flag.1 = 1} :=
    ⟨(row, 0), rfl, hselected⟩
  let second : {flag : Fin code.right.length × Fin 2 //
      endpointVertex degrees weights code hcode flag.1 flag.2 = vertex ∧
        selection flag.1 = 1} :=
    ⟨(row, 1), hloop.symm, hselected⟩
  have hflags : first = second := (hunique first).trans (hunique second).symm
  have hbits : (0 : Fin 2) = 1 :=
    congrArg Prod.snd (congrArg Subtype.val hflags)
  exact Fin.zero_ne_one hbits

/-- Left one-hot rows avoid loops. -/
theorem leftOneHot_avoidsLoops
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (hleft : LeftOneHot code
      (selectionAssignment degrees weights code hcode selection)) :
    AvoidsLoops degrees weights code hcode selection := by
  intro row hselected hloop
  exact (leftOneHot_forbids_selected_loop degrees weights code hcode
    selection hleft row hloop) hselected

/-- Under the no-loop condition, a selected incident edge has exactly one
flag at a given left vertex. -/
def selectedFlagEdgeEquivOfAvoidsLoops {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection)
    (vertex : Fin code.left.length) :
    {flag : Fin code.right.length × Fin 2 //
      endpointVertex degrees weights code hcode flag.1 flag.2 = vertex ∧
        selection flag.1 = 1} ≃
    {row : Fin code.right.length //
      selection row = 1 ∧
        (vertex = endpointVertex degrees weights code hcode row 0 ∨
          vertex = endpointVertex degrees weights code hcode row 1)} := by
  refine Equiv.ofBijective (fun flag => ⟨flag.val.1, flag.property.2, ?_⟩)
    ⟨?_, ?_⟩
  · have hbit : flag.val.2 = 0 ∨ flag.val.2 = 1 := by
      have hval : flag.val.2.val = 0 ∨ flag.val.2.val = 1 := by
        omega
      rcases hval with hzero | hone
      · exact Or.inl (Fin.ext hzero)
      · exact Or.inr (Fin.ext hone)
    rcases hbit with hzero | hone
    · exact Or.inl (by simpa [hzero] using flag.property.1.symm)
    · exact Or.inr (by simpa [hone] using flag.property.1.symm)
  · intro first second heq
    have hrow : first.val.1 = second.val.1 := congrArg Subtype.val heq
    rcases first with ⟨⟨row, bit1⟩, hfirst⟩
    rcases second with ⟨⟨row2, bit2⟩, hsecond⟩
    dsimp at hrow
    subst row2
    apply Subtype.ext
    have hbits : bit1 = bit2 := by
      fin_cases bit1 <;> fin_cases bit2
      · rfl
      · exact False.elim (havoid row hfirst.2
          (hfirst.1.trans hsecond.1.symm))
      · exact False.elim (havoid row hfirst.2
          (hsecond.1.trans hfirst.1.symm))
      · rfl
    exact Prod.ext rfl hbits
  · intro row
    rcases row with ⟨row, hselection, hincident⟩
    rcases hincident with hzero | hone
    · refine ⟨⟨(row, 0), hzero.symm, hselection⟩, ?_⟩
      rfl
    · refine ⟨⟨(row, 1), hone.symm, hselection⟩, ?_⟩
      rfl

/-- Selected vertex ports correspond to selected incident edge rows. -/
def selectedPortEdgeEquivOfAvoidsLoops {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection)
    (vertex : Fin code.left.length) :
    {port : Fin (code.left.get vertex).ports.length //
      selectionAssignment degrees weights code hcode selection
        ((code.left.get vertex).ports.get port) = 1} ≃
    {row : Fin code.right.length //
      selection row = 1 ∧
        (vertex = endpointVertex degrees weights code hcode row 0 ∨
          vertex = endpointVertex degrees weights code hcode row 1)} :=
  (selectedPortFlagEquiv degrees weights code hcode selection vertex).trans
    (selectedFlagEdgeEquivOfAvoidsLoops degrees weights code hcode
      selection havoid vertex)

/-- One-hot at a given left vertex means that exactly one selected right
edge row is incident with it. -/
theorem oneHot_iff_uniqueIncidentRow_of_avoidsLoops
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection)
    (vertex : Fin code.left.length) :
    IsOneHot
      (rowColours
        (selectionAssignment degrees weights code hcode selection)
        (code.left.get vertex)) ↔
      ∃! row : Fin code.right.length,
        selection row = 1 ∧
          (vertex = endpointVertex degrees weights code hcode row 0 ∨
            vertex = endpointVertex degrees weights code hcode row 1) := by
  classical
  let portPredicate : Fin (code.left.get vertex).ports.length → Prop :=
    fun port =>
      selectionAssignment degrees weights code hcode selection
        ((code.left.get vertex).ports.get port) = 1
  let rowPredicate : Fin code.right.length → Prop :=
    fun row => selection row = 1 ∧
      (vertex = endpointVertex degrees weights code hcode row 0 ∨
        vertex = endpointVertex degrees weights code hcode row 1)
  have hcard :
      Fintype.card {port // portPredicate port} =
        Fintype.card {row // rowPredicate row} :=
    Fintype.card_congr
      (selectedPortEdgeEquivOfAvoidsLoops degrees weights code hcode
        selection havoid vertex)
  rw [Fintype.existsUnique_iff_card_one]
  change (Finset.univ.filter portPredicate).card = 1 ↔
    (Finset.univ.filter rowPredicate).card = 1
  rw [← Fintype.card_subtype portPredicate,
    ← Fintype.card_subtype rowPredicate, hcard]

/-- The concrete matching Holant constraint is exactly the
unique-incident-edge condition on the graph encoded by its rows. -/
theorem leftOneHot_iff_uniqueIncidentRows_of_avoidsLoops
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection) :
    LeftOneHot code
      (selectionAssignment degrees weights code hcode selection) ↔
      ∀ vertex : Fin code.left.length,
        ∃! row : Fin code.right.length,
          selection row = 1 ∧
            (vertex = endpointVertex degrees weights code hcode row 0 ∨
              vertex = endpointVertex degrees weights code hcode row 1) := by
  constructor
  · intro hleft vertex
    exact (oneHot_iff_uniqueIncidentRow_of_avoidsLoops degrees weights code
      hcode selection havoid vertex).mp
        (hleft (code.left.get vertex) (List.get_mem code.left vertex))
  · intro hperfect row hrow
    obtain ⟨vertex, rfl⟩ := List.mem_iff_get.mp hrow
    exact (oneHot_iff_uniqueIncidentRow_of_avoidsLoops degrees weights code
      hcode selection havoid vertex).mpr (hperfect vertex)

end
end SymPlGH.Problem.Matching
