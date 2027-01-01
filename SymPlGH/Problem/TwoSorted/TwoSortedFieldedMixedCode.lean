module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedMixed
public import SymPlGH.Problem.TwoSorted.TwoSortedEncodingProperties

/-!
# Mixed occurrence code for fielded two-sorted GH

Each input field mark becomes one unary occurrence on its specified
vertex. Its label is in the corresponding fixed shore palette. A
separate reserved occurrence retains the declared shore of every vertex.
The construction keeps edge occurrences and the underlying plane graph.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains

noncomputable section

/-- The unary occurrences of the left marks: a vertex and a label for each mark. -/
def FieldedInput.leftOccurrences
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : List (ℕ × ℕ) :=
  (List.ofFn (fun vertex : Fin input.graph.val.leftVertices => vertex)).flatMap
    (fun vertex =>
      (input.leftMarks vertex).map
        (fun label => (vertex.val, label.val)))

/-- The unary occurrences of the right marks: a vertex and a label for each mark. -/
def FieldedInput.rightOccurrences
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : List (ℕ × ℕ) :=
  (List.ofFn (fun vertex : Fin input.graph.val.rightVertices => vertex)).flatMap
    (fun vertex =>
      (input.rightMarks vertex).map
        (fun label =>
          (input.graph.val.leftVertices + vertex.val,
            P.leftFields.length + label.val)))

/-- The ordinary mixed code contains exactly the input's field marks.
The shore metadata are added separately by `withDomains`. -/
def FieldedInput.fieldBaseCode
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : MixedCode :=
  { input.graph.toOrdinaryInput.val.toPlanarHomMixedCode with
    unaries := input.leftOccurrences ++ input.rightOccurrences }

/-- The fixed unary language consists of the left and right field
palettes followed by two reserved shore indicators. -/
def FieldedInput.fieldedMixedCode
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : MixedCode :=
  withDomains (unaryTypes := P.leftFields.length + P.rightFields.length)
    input.fieldBaseCode input.graph.declaredTag

/-- There is one left occurrence per left mark. -/
@[simp] theorem FieldedInput.leftOccurrences_length
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.leftOccurrences.length =
      ∑ vertex : Fin input.graph.val.leftVertices,
        (input.leftMarks vertex).length := by
  simp only [FieldedInput.leftOccurrences, List.length_flatMap,
    List.length_map, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]

/-- There is one right occurrence per right mark. -/
@[simp] theorem FieldedInput.rightOccurrences_length
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.rightOccurrences.length =
      ∑ vertex : Fin input.graph.val.rightVertices,
        (input.rightMarks vertex).length := by
  simp only [FieldedInput.rightOccurrences, List.length_flatMap,
    List.length_map, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]

/-- Left occurrences have valid vertex and label. -/
theorem FieldedInput.leftOccurrences_valid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P)
    (entry : ℕ × ℕ) (hentry : entry ∈ input.leftOccurrences) :
    entry.1 < input.graph.val.leftVertices +
        input.graph.val.rightVertices ∧
      entry.2 < P.leftFields.length + P.rightFields.length := by
  obtain ⟨vertex, _, hmark⟩ := List.mem_flatMap.mp hentry
  obtain ⟨label, _, rfl⟩ := List.mem_map.mp hmark
  exact ⟨Nat.lt_add_right _ vertex.isLt,
    Nat.lt_add_right _ label.isLt⟩

/-- Right occurrences have valid vertex and label. -/
theorem FieldedInput.rightOccurrences_valid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P)
    (entry : ℕ × ℕ) (hentry : entry ∈ input.rightOccurrences) :
    entry.1 < input.graph.val.leftVertices +
        input.graph.val.rightVertices ∧
      entry.2 < P.leftFields.length + P.rightFields.length := by
  obtain ⟨vertex, _, hmark⟩ := List.mem_flatMap.mp hentry
  obtain ⟨label, _, rfl⟩ := List.mem_map.mp hmark
  exact ⟨Nat.add_lt_add_left vertex.isLt _,
    Nat.add_lt_add_left label.isLt _⟩

/-- The field base code of a fielded input is valid. -/
theorem FieldedInput.fieldBaseCode_valid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.fieldBaseCode.Valid 1
      (P.leftFields.length + P.rightFields.length) := by
  constructor
  · exact input.graph.toOrdinaryInput.val.toPlanarHomMixedCode_valid
      (Classical.choose input.graph.toOrdinaryInput.property) |>.1
  · intro entry hentry
    change entry ∈ input.leftOccurrences ++ input.rightOccurrences at hentry
    rcases List.mem_append.mp hentry with hleft | hright
    · exact input.leftOccurrences_valid entry hleft
    · exact input.rightOccurrences_valid entry hright

/-- The field base code is planar valid. -/
theorem FieldedInput.fieldBaseCode_planarValid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.fieldBaseCode.PlanarValid 1
      (P.leftFields.length + P.rightFields.length) := by
  exact ⟨input.fieldBaseCode_valid,
    input.graph.toOrdinaryInput.to_planar_hom_mixed_planar_valid.2⟩

/-- The fielded mixed code is valid. -/
theorem FieldedInput.fieldedMixedCode_valid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.fieldedMixedCode.Valid 1
      (P.leftFields.length + P.rightFields.length + 2) := by
  exact withDomains_valid input.fieldBaseCode
    input.fieldBaseCode_valid input.graph.declaredTag

/-- The fielded mixed code is plane valid. -/
theorem FieldedInput.fieldedMixedCode_planarValid
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    input.fieldedMixedCode.PlanarValid 1
      (P.leftFields.length + P.rightFields.length + 2) := by
  exact (withDomains_planar_iff input.fieldBaseCode
    input.fieldBaseCode_valid input.graph.declaredTag).2
      input.fieldBaseCode_planarValid

end
end SymPlGH.TwoSorted
