module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformActualRightInitialHost

/-!
# Split an ordered doubled right corolla

The appended right signature is two consecutive copies of one old
signature. A physical split retains every edge and every left row. It
replaces each appended right row by two consecutive rows with the old
label, preserving the two port blocks in their original order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The table of two consecutive copies of one right signature. -/
def caiFuRightDoubleSignature {K : Type} [CommSemiring K]
    (f : Statement.Signature K 2) : Statement.Signature K 2 where
  arity := f.arity + f.arity
  table := fun word =>
    f.table (word ∘ Fin.castAdd f.arity) *
      f.table (word ∘ Fin.natAdd f.arity)

/-- The doubled signature has twice the arity. -/
@[simp] theorem caiFuRightDoubleSignature_arity {K : Type} [CommSemiring K]
    (f : Statement.Signature K 2) :
    (caiFuRightDoubleSignature f).arity = f.arity + f.arity := rfl

/-- The doubled signature is the product of the signature on the two halves. -/
@[simp] theorem caiFuRightDoubleSignature_table {K : Type} [CommSemiring K]
    (f : Statement.Signature K 2)
    (word : Fin (f.arity + f.arity) → Fin 2) :
    (caiFuRightDoubleSignature f).table word =
      f.table (word ∘ Fin.castAdd f.arity) *
        f.table (word ∘ Fin.natAdd f.arity) := rfl

/-- Split one appended row at its physical midpoint. Old rows stay
literal singleton rows; a doubled row becomes two consecutive copies.
The finite type of edge names is unchanged. -/
def caiFuRightDoubleSplitRow {edgeCount : ℕ} {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (row : Row edgeCount) :
    List (Row edgeCount) :=
  if row.label = right.length then
    [{ label := label.val,
       ports := row.ports.take (right.get label).arity },
     { label := label.val,
       ports := row.ports.drop (right.get label).arity }]
  else [row]

/-- Splitting a row changes neither its ordered incidence word nor any
edge name. This remains true at arity zero. -/
theorem caiFuRightDoubleSplitRow_ports {edgeCount : ℕ} {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (row : Row edgeCount) :
    sidePorts (caiFuRightDoubleSplitRow right label row) =
      row.ports := by
  by_cases h : row.label = right.length
  · simp [caiFuRightDoubleSplitRow, h, sidePorts,
      List.take_append_drop]
  · simp [caiFuRightDoubleSplitRow, h, sidePorts]

private theorem caiFuRightDoubleRow_cases {edgeCount : ℕ} {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (row : Row edgeCount)
    (valid : row.Valid (right ++ [caiFuRightDoubleSignature
      (right.get label)])) :
    (row.label = right.length →
      row.ports.length = (right.get label).arity +
        (right.get label).arity) ∧
    (row.label ≠ right.length → row.Valid right) := by
  obtain ⟨bound, arity⟩ := valid
  constructor
  · intro marked
    have lookup : (right ++ [caiFuRightDoubleSignature
        (right.get label)]).get ⟨row.label, bound⟩ =
        caiFuRightDoubleSignature (right.get label) := by
      rw [List.get_eq_getElem, List.getElem_append_right marked.ge]
      simp [marked]
    rw [lookup] at arity
    simpa using arity
  · intro unmarked
    have existing : row.label < right.length := by
      simp at bound
      omega
    refine ⟨existing, ?_⟩
    simpa only [List.get_eq_getElem,
      List.getElem_append_left existing] using arity

/-- Both output rows are old-signature rows with exact declared
arity. Old non-appended rows retain their original validity. -/
theorem caiFuRightDoubleSplitRow_valid {edgeCount : ℕ} {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (row : Row edgeCount)
    (valid : row.Valid (right ++ [caiFuRightDoubleSignature
      (right.get label)])) :
    ∀ newRow ∈ caiFuRightDoubleSplitRow right label row,
      newRow.Valid right := by
  obtain ⟨markedLength, oldValid⟩ :=
    caiFuRightDoubleRow_cases right label row valid
  by_cases marked : row.label = right.length
  · have length := markedLength marked
    intro newRow hnew
    simp only [caiFuRightDoubleSplitRow, marked, ite_true,
      List.mem_cons, List.not_mem_nil, or_false] at hnew
    rcases hnew with rfl | rfl
    · refine ⟨label.isLt, ?_⟩
      simp [List.length_take, length]
    · refine ⟨label.isLt, ?_⟩
      simp [List.length_drop, length]
  · intro newRow hnew
    simp only [caiFuRightDoubleSplitRow, marked, ite_false,
      List.mem_singleton] at hnew
    rcases hnew with rfl
    exact oldValid marked

/-- Physical right-row split, with both shores and every edge name
unchanged. -/
def caiFuRightDoubleSplitCode {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode) : RawCode where
  edgeCount := code.edgeCount
  left := code.left
  right := code.right.flatMap (caiFuRightDoubleSplitRow right label)

/-- Splitting doubled right rows keeps the number of edges. -/
@[simp] theorem caiFuRightDoubleSplitCode_edgeCount {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode) :
    (caiFuRightDoubleSplitCode right label code).edgeCount = code.edgeCount := rfl

/-- Splitting doubled right rows keeps the left rows. -/
@[simp] theorem caiFuRightDoubleSplitCode_left {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode) :
    (caiFuRightDoubleSplitCode right label code).left = code.left := rfl

/-- The source and target have literally the same flattened ordered
right-edge list, even with parallel edges and zero-port rows. -/
theorem caiFuRightDoubleSplitCode_rightPorts {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode) :
    sidePorts (caiFuRightDoubleSplitCode right label code).right =
      sidePorts code.right := by
  simp only [caiFuRightDoubleSplitCode, sidePorts]
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro row _
  exact caiFuRightDoubleSplitRow_ports right label row

/-- Source validity transports through every selected physical right
row; the target's ordered complete incidence is unchanged. -/
theorem caiFuRightDoubleSplitCode_rightValid {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode)
    (hvalid : ∀ row ∈ code.right,
      row.Valid (right ++ [caiFuRightDoubleSignature
        (right.get label)])) :
    ∀ row ∈ (caiFuRightDoubleSplitCode right label code).right,
      row.Valid right := by
  intro row hrow
  obtain ⟨old, hold, hnew⟩ := List.mem_flatMap.mp hrow
  exact caiFuRightDoubleSplitRow_valid right label old
    (hvalid old hold) row hnew

/-- The right double split code uses each edge once on the right. -/
theorem caiFuRightDoubleSplitCode_rightOnce {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length) (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    ∀ edge : Fin (caiFuRightDoubleSplitCode right label code).edgeCount,
      (sidePorts (caiFuRightDoubleSplitCode right label code).right).count edge = 1 := by
  intro edge
  rw [caiFuRightDoubleSplitCode_rightPorts]
  exact hright edge

/-- At one doubled row, the physical two-corolla split has exactly the
old doubled table value for every edge assignment. -/
private theorem caiFuRightDoubleSplitRow_value_marked {edgeCount : ℕ}
    {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (marked : row.label = right.length)
    (hlen : row.ports.length =
      (right.get label).arity + (right.get label).arity) :
    ((caiFuRightDoubleSplitRow right label row).map
        (rowValue right assignment)).prod =
      rowValue (right ++ [caiFuRightDoubleSignature
        (right.get label)]) assignment row := by
  rcases row with ⟨index, ports⟩
  dsimp only [Row.label, Row.ports] at marked hlen ⊢
  subst index
  let f := right.get label
  let row : Row edgeCount := ⟨right.length, ports⟩
  have bound : row.label <
      (right ++ [caiFuRightDoubleSignature f]).length := by
    simp [row]
  have lookup : (right ++ [caiFuRightDoubleSignature f]).get
      ⟨row.label, bound⟩ = caiFuRightDoubleSignature f := by
    rw [List.get_eq_getElem, List.getElem_append_right (by simp [row])]
    simp [row]
  let evaluate (s : Statement.Signature K 2) : K :=
    if h : row.ports.length = s.arity then
      s.table (fun i => assignment
        (row.ports.get ⟨i.val, by simp [h, i.isLt]⟩))
    else 0
  have eval : rowValue (right ++ [caiFuRightDoubleSignature f])
      assignment row = evaluate (caiFuRightDoubleSignature f) := by
    rw [rowValue, dite_eq_left bound]
    exact congrArg evaluate lookup
  change ((caiFuRightDoubleSplitRow right label row).map
      (rowValue right assignment)).prod =
      rowValue (right ++ [caiFuRightDoubleSignature f]) assignment row
  rw [eval]
  simp [caiFuRightDoubleSplitRow, rowValue, evaluate,
    row, hlen, f, caiFuRightDoubleSignature,
    List.get_eq_getElem, List.getElem_take, List.getElem_drop,
    Function.comp_def, Fin.castAdd, Fin.natAdd]

/-- The exact local row-value identity, including an unchanged old
row and a zero-port doubled row. -/
theorem caiFuRightDoubleSplitRow_value {edgeCount : ℕ}
    {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (valid : row.Valid (right ++ [caiFuRightDoubleSignature
      (right.get label)])) :
    ((caiFuRightDoubleSplitRow right label row).map
      (rowValue right assignment)).prod =
      rowValue (right ++ [caiFuRightDoubleSignature
        (right.get label)]) assignment row := by
  obtain ⟨markedLength, oldValid⟩ :=
    caiFuRightDoubleRow_cases right label row valid
  by_cases marked : row.label = right.length
  · exact caiFuRightDoubleSplitRow_value_marked right label
      assignment row marked (markedLength marked)
  · simp only [caiFuRightDoubleSplitRow, marked, ite_false,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (rowValue_append right [caiFuRightDoubleSignature
      (right.get label)] assignment row (oldValid marked)).symm

/-- Every occurrence of the appended doubled signature is split
independently, so the full ordered right-row product is identical. -/
theorem caiFuRightDoubleSplitCode_rightProduct
    {K : Type} [CommSemiring K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (code : RawCode)
    (hvalid : ∀ row ∈ code.right,
      row.Valid (right ++ [caiFuRightDoubleSignature
        (right.get label)]))
    (assignment : Fin code.edgeCount → Fin 2) :
    (((caiFuRightDoubleSplitCode right label code).right).map
      (rowValue right assignment)).prod =
      (code.right.map (rowValue
        (right ++ [caiFuRightDoubleSignature
          (right.get label)]) assignment)).prod := by
  let source := right ++ [caiFuRightDoubleSignature (right.get label)]
  have product (rows : List (Row code.edgeCount))
      (hrows : ∀ row ∈ rows, row.Valid source) :
      ((rows.flatMap (caiFuRightDoubleSplitRow right label)).map
        (rowValue right assignment)).prod =
        (rows.map (rowValue source assignment)).prod := by
    induction rows with
    | nil => simp
    | cons row tail ih =>
      have hrow : row.Valid source := hrows row (by simp)
      have htail : ∀ item ∈ tail, item.Valid source := by
        intro item hitem
        exact hrows item (by simp [hitem])
      simp only [List.flatMap_cons, List.map_append,
        List.prod_append, List.map_cons, List.prod_cons]
      rw [caiFuRightDoubleSplitRow_value right label assignment row hrow,
        ih htail]
  exact product code.right hvalid

/-- The same unrestricted parity semantics on a raw incidence word,
before packaging its planar certificate. -/
def caiFuEQcRawCodeValue
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (code : RawCode) : K :=
  ∑ assignment : Fin code.edgeCount → Fin 2,
    (code.left.map (caiFuEvenParityRowValue assignment)).prod *
      (code.right.map (rowValue right assignment)).prod

/-- The raw code value of a source is its raw value. -/
@[simp] theorem caiFuEQcRawCodeValue_source
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (input : CaiFuEQcRawSource right) :
    caiFuEQcRawCodeValue right input.val =
      caiFuEQcRawValue right input := rfl

/-- The right-row split preserves the exact unrestricted EQᶜ sum,
including nullary rows, repeated right rows, and parallel edges.
The independent planar certificate is supplied at the source boundary. -/
theorem caiFuRightDoubleSplitCode_value
    {K : Type} [Field K]
    (right : List (Statement.Signature K 2))
    (label : Fin right.length)
    (code : RawCode)
    (hvalid : ∀ row ∈ code.right,
      row.Valid (right ++ [caiFuRightDoubleSignature
        (right.get label)])) :
    caiFuEQcRawCodeValue right
        (caiFuRightDoubleSplitCode right label code) =
      caiFuEQcRawCodeValue
        (right ++ [caiFuRightDoubleSignature
          (right.get label)]) code := by
  unfold caiFuEQcRawCodeValue
  apply Finset.sum_congr rfl
  intro assignment _
  change (code.left.map
      (caiFuEvenParityRowValue assignment)).prod *
      (((caiFuRightDoubleSplitCode right label code).right).map
        (rowValue right assignment)).prod = _
  exact congrArg
    (fun weight : K =>
      (code.left.map (caiFuEvenParityRowValue assignment)).prod * weight)
    (caiFuRightDoubleSplitCode_rightProduct right label code
      hvalid assignment)

end SymPlGH.Bridge
