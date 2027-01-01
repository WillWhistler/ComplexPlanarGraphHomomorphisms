module

public import SymPlGH.Algorithm.Pfaffian.NumericGraphIncidenceRowsProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanGramProgram
public import SymPlGH.Complexity.Structured.BooleanClearDiagonalProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisFreeParameters

@[expose] public section

attribute [local simp] Function.swap

/-!
# The numeric data of the evaluation with cofacial pins

The evaluation reads a graph with `n` vertices, its ordered edge occurrences and
its pins `(vertex, state)`, a state `s < 64` carrying the shore in bit 5, the
frequency `i` in bits 4 and 3, the label `x` in bits 2 and 1 and the twin bit in
bit 0. From these it writes:

* the pin table, one optional state per vertex;
* the shore system: one row per edge occurrence (opposite shores at its ends)
  and one per pin (its prescribed shore), on `n` unknowns;
* the label system on `2n` unknowns, the first bits of all vertices followed by
  their second bits: at a free vertex the mod-two adjacency row in each block
  with target zero, at a pin the prescribed label bit;
* the frequency bits of the pins, the degree parities and the twin data.
-/

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured

/-- The pin table: the state pinned at each of the `n` vertices, if any. -/
def pinTable (n : ℕ) (pins : List (ℕ × ℕ)) : List (Option ℕ) :=
  pins.foldl (fun table pin => table.set pin.1 (some pin.2)) (List.replicate n none)

/-- The unit word of width `w` at position `i`. -/
def unitWord (w i : ℕ) : List Bool := (List.range w).map fun j => decide (j = i)

/-- The sum of the unit words at `i` and `j`. -/
def xorUnitWord (w i j : ℕ) : List Bool :=
  (List.range w).map fun k => decide (k = i) ^^ decide (k = j)

/-- The shore system: the ends of an edge occurrence lie on opposite shores, and a
pin lies on its prescribed shore. -/
def shoreRows (n : ℕ) (edges pins : List (ℕ × ℕ)) : List BoolParityRow :=
  edges.map (fun e => (xorUnitWord n e.1 e.2, true)) ++
    pins.map fun pin => (unitWord n pin.1, pin.2.testBit 5)

/-- The mod-two adjacency rows: the Gram matrix of the endpoint-incidence rows
with its diagonal cleared. -/
def adjacencyRows (n : ℕ) (edges : List (ℕ × ℕ)) : List (List Bool) :=
  booleanClearDiagonal (booleanGramRows (numericGraphIncidenceRows n edges))

/-- The degree parities: the diagonal of the Gram matrix of the endpoint-incidence
rows. -/
def degreeParities (n : ℕ) (edges : List (ℕ × ℕ)) : List Bool :=
  (booleanGramRows (numericGraphIncidenceRows n edges)).mapIdx fun v row => row.getD v false

/-- The row of the label system for the bit `c` (false: first, true: second) at
the vertex `v`: the adjacency row in block `c` with target zero at a free vertex,
the prescribed label bit at a pin. -/
def labelRow (n : ℕ) (c : Bool) (v : ℕ) (adjacency : List Bool) (entry : Option ℕ) :
    BoolParityRow :=
  match entry with
  | none =>
      (if c then List.replicate n false ++ adjacency else adjacency ++ List.replicate n false,
        false)
  | some s => (unitWord (2 * n) (if c then n + v else v), s.testBit (if c then 1 else 2))

/-- The label system on `2n` unknowns. -/
def labelRows (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) : List BoolParityRow :=
  (List.range n).map (fun v =>
      labelRow n false v ((adjacencyRows n edges).getD v []) (table.getD v none)) ++
    (List.range n).map fun v =>
      labelRow n true v ((adjacencyRows n edges).getD v []) (table.getD v none)

/-- The frequency bits of the pins, `(false, false)` at a free vertex. -/
def pinFrequencyBits (table : List (Option ℕ)) : List (Bool × Bool) :=
  table.map fun entry => match entry with
    | none => (false, false)
    | some s => (s.testBit 4, s.testBit 3)

/-- The number of free vertices. -/
def freeVertexCount (table : List (Option ℕ)) : ℕ := table.countP fun entry => entry.isNone

/-- Every free vertex has even degree. -/
def freeDegreesEven (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) : Bool :=
  ((degreeParities n edges).zip table).all fun entry => entry.2.isSome || !entry.1

/-- The parity of the number of pins with twin bit one and odd degree. -/
def twinSignParity (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) : Bool :=
  ((degreeParities n edges).zip table).foldl (fun acc entry => acc ^^ match entry.2 with
    | none => false
    | some s => s.testBit 0 && entry.1) false

/-- The number of solutions of the shore system: `2^(free columns)` after
elimination, `0` when inconsistent. -/
def shoreSolutionCount (n : ℕ) (edges pins : List (ℕ × ℕ)) : ℕ :=
  match boolBasisAddRows (List.replicate n none) (shoreRows n edges pins) with
  | none => 0
  | some basis => 2 ^ boolBasisFreeCount basis

/-- The twin factor: `2^(free vertices)` if every free degree is even, else `0`,
times the sign of the pins. -/
def twinFactorValue (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) : ℤ :=
  (if freeDegreesEven n edges table then 2 ^ freeVertexCount table else 0) *
    if twinSignParity n edges table then -1 else 1

/-! ### Lengths and widths -/

/-- Setting pins keeps the length of the table. -/
theorem length_foldl_set : ∀ (pins : List (ℕ × ℕ)) (table : List (Option ℕ)),
    (pins.foldl (fun t pin => t.set pin.1 (some pin.2)) table).length = table.length
  | [], _ => rfl
  | pin :: rest, table => by
    rw [List.foldl_cons, length_foldl_set rest, List.length_set]

theorem pinTable_length (n : ℕ) (pins : List (ℕ × ℕ)) : (pinTable n pins).length = n := by
  rw [pinTable, length_foldl_set, List.length_replicate]

/-- Every row of the shore system has width `n`. -/
theorem shoreRows_width (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    ∀ row ∈ shoreRows n edges pins, row.1.length = n := by
  intro row hrow
  simp only [shoreRows, List.mem_append, List.mem_map] at hrow
  rcases hrow with ⟨e, _, rfl⟩ | ⟨pin, _, rfl⟩ <;> simp [xorUnitWord, unitWord]

/-- There is one adjacency row per vertex. -/
theorem adjacencyRows_length (n : ℕ) (edges : List (ℕ × ℕ)) :
    (adjacencyRows n edges).length = n := by
  simp [adjacencyRows, booleanClearDiagonal, booleanGramRows, numericGraphIncidenceRows_eq_ofFn]

/-- Every adjacency row has one entry per vertex. -/
theorem adjacencyRows_getD_length {n v : ℕ} (edges : List (ℕ × ℕ)) (hv : v < n) :
    ((adjacencyRows n edges).getD v []).length = n := by
  have hlen := adjacencyRows_length n edges
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp [adjacencyRows, booleanClearDiagonal, booleanGramRows, numericGraphIncidenceRows_eq_ofFn]

/-- A label row has width `2n`. -/
theorem labelRow_fst_length {n v : ℕ} (c : Bool) (adj : List Bool) (hadj : adj.length = n)
    (entry : Option ℕ) : (labelRow n c v adj entry).1.length = 2 * n := by
  cases c <;> cases entry <;> simp [labelRow, unitWord, hadj] <;> omega

/-- Every label row has width `2n`. -/
theorem length_of_mem_labelRows (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ)) :
    ∀ row ∈ labelRows n edges table, row.1.length = 2 * n := by
  intro row hrow
  simp only [labelRows, List.mem_append, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
    exact labelRow_fst_length _ _ (adjacencyRows_getD_length edges hv) _

end SymPlGH.Paper.RealHadamard
