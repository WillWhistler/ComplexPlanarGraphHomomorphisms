module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramDefs
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanFreeRows
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames

@[expose] public section

attribute [local simp] Function.swap

/-!
# The numeric data of the evaluation with cofacial pins as programs

The input is a numeric pinned graph: the vertex count `n` in unary, the ordered
edge occurrences, and the pins `(vertex, state)`, the first two in the graph
encoding of the endpoint-incidence rows. From it, standard polynomial-time
programs write the pin table, the shore system, the label system, the frequency
bits of the pins, the number of free vertices, the number of solutions of the
shore system (in binary) and the twin factor (an integer). Each program computes
the function of the same name on every input, promised or not.
-/

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
  (boolBasisFreeCountProgram boolBasisFreeCountProgram_run)

noncomputable section

abbrev N_cofacialPinsProgramWriters := natBitEncoding
abbrev U_cofacialPinsProgramWriters := unaryNatBitEncoding
abbrev B_cofacialPinsProgramWriters := boolBitEncoding
abbrev CofacialPinsProgramWriters.L {α : Type} (e : BitEncoding α) := listBitEncoding e
open CofacialPinsProgramWriters
abbrev CofacialPinsProgramWriters.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev E_cofacialPinsProgramWriters := P N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters
abbrev CofacialPinsProgramWriters.ON := optionBitEncoding N_cofacialPinsProgramWriters
abbrev R_cofacialPinsProgramWriters := P (L B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters
abbrev CofacialPinsProgramWriters.OR := optionBitEncoding R_cofacialPinsProgramWriters
abbrev OB_cofacialPinsProgramWriters := optionBitEncoding (L OR)

/-- A numeric pinned graph: the vertex count and the ordered edge occurrences,
then the pins `(vertex, state)`. -/
abbrev PinnedNumericGraph := (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ)

/-- The encoding of a numeric pinned graph: the vertex count in unary, the edge
occurrences and the pins as framed lists of binary pairs. -/
abbrev pinnedNumericGraphEncoding : BitEncoding PinnedNumericGraph :=
  P (P U_cofacialPinsProgramWriters (L E_cofacialPinsProgramWriters)) (L E_cofacialPinsProgramWriters)

abbrev CofacialPinsProgramWriters.GE := pinnedNumericGraphEncoding

/-! ### Reading the input -/

def graphPart : Program PinnedNumericGraph (ℕ × List (ℕ × ℕ)) GE (P U_cofacialPinsProgramWriters (L E_cofacialPinsProgramWriters)) :=
  projectFirst (P U_cofacialPinsProgramWriters (L E_cofacialPinsProgramWriters)) (L E_cofacialPinsProgramWriters)

@[simp] theorem graphPart_run (g : PinnedNumericGraph) : graphPart.run g = g.1 := rfl

/-- The vertex count of a numeric pinned graph, in unary. -/
def numericVertexCountProgram : Program PinnedNumericGraph ℕ GE U_cofacialPinsProgramWriters :=
  (projectFirst U_cofacialPinsProgramWriters (L E_cofacialPinsProgramWriters)).comp graphPart

@[simp] theorem numericVertexCountProgram_run (g : PinnedNumericGraph) :
    numericVertexCountProgram.run g = g.1.1 := rfl

def pinsPart : Program PinnedNumericGraph (List (ℕ × ℕ)) GE (L E_cofacialPinsProgramWriters) :=
  projectSecond (P U_cofacialPinsProgramWriters (L E_cofacialPinsProgramWriters)) (L E_cofacialPinsProgramWriters)

/-- The edge occurrences of a numeric pinned graph. -/
def numericEdgesProgram : Program PinnedNumericGraph (List (ℕ × ℕ)) GE (L E_cofacialPinsProgramWriters) :=
  (projectSecond U_cofacialPinsProgramWriters (L E_cofacialPinsProgramWriters)).comp graphPart

@[simp] theorem numericEdgesProgram_run (g : PinnedNumericGraph) :
    numericEdgesProgram.run g = g.1.2 := rfl

def rangePart : Program PinnedNumericGraph (List ℕ) GE (L N_cofacialPinsProgramWriters) :=
  unaryRange.comp numericVertexCountProgram

@[simp] theorem rangePart_run (g : PinnedNumericGraph) :
    rangePart.run g = List.range g.1.1 := by
  simp [rangePart, numericVertexCountProgram, graphPart]

def zerosPart : Program PinnedNumericGraph (List Bool) GE (L B_cofacialPinsProgramWriters) :=
  (mapFramedList (constant unitBitEncoding B_cofacialPinsProgramWriters false)).comp
    (unaryMarkers.comp numericVertexCountProgram)

@[simp] theorem zerosPart_run (g : PinnedNumericGraph) :
    zerosPart.run g = List.replicate g.1.1 false := by
  simp [zerosPart, numericVertexCountProgram, graphPart, unaryMarkers]

/-! ### Bits of a state -/

/-- Division by `2^k`. -/
def stateShiftProgram : ℕ → Program ℕ ℕ N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters
  | 0 => Program.identity N_cofacialPinsProgramWriters
  | k + 1 => divTwo.comp (stateShiftProgram k)

@[simp] theorem stateShiftProgram_run (k s : ℕ) :
    (stateShiftProgram k).run s = s / 2 ^ k := by
  induction k with
  | zero => simp [stateShiftProgram]
  | succ k ih =>
    simp only [stateShiftProgram, Program.comp_run, divTwo_run, ih, Nat.div_div_eq_div_mul,
      Nat.pow_succ]

/-- The bit `k` of a state. -/
def stateBitProgram (k : ℕ) : Program ℕ Bool N_cofacialPinsProgramWriters B_cofacialPinsProgramWriters :=
  parity.comp (stateShiftProgram k)

@[simp] theorem stateBitProgram_run (k s : ℕ) :
    (stateBitProgram k).run s = s.testBit k := by
  simp [stateBitProgram, Nat.testBit_eq_decide_div_mod_eq]

/-! ### The pin table -/

/-- One pin written into the table. -/
def pinTableStepProgram :
    Program (List (Option ℕ) × (ℕ × ℕ)) (List (Option ℕ)) (P (L ON) E_cofacialPinsProgramWriters) (L ON) := by
  let table := projectFirst (L ON) E_cofacialPinsProgramWriters
  let pin := projectSecond (L ON) E_cofacialPinsProgramWriters
  let index := (projectFirst N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters).comp pin
  let value := (optionSome N_cofacialPinsProgramWriters).comp ((projectSecond N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters).comp pin)
  exact ((setFramedList ON).comp ((index.fanout value).fanout table)).transport
    (fun p => p.1.set p.2.1 (some p.2.2)) (by
      rintro ⟨t, i, s⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, optionSome_run, setFramedList_run])

private theorem pinTable_foldl_mem (consumed : List (ℕ × ℕ)) :
    ∀ (t : List (Option ℕ)) (x : Option ℕ),
      x ∈ consumed.foldl (fun t p => t.set p.1 (some p.2)) t →
        x ∈ t ∨ ∃ p ∈ consumed, x = some p.2 := by
  induction consumed with
  | nil => intro t x hx; exact Or.inl hx
  | cons p rest ih =>
    intro t x hx
    rw [List.foldl_cons] at hx
    rcases ih _ x hx with h | ⟨q, hq, rfl⟩
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

theorem pinTableStep_prefixBound :
    IntermediateStateSizeBound (L ON) E_cofacialPinsProgramWriters pinTableStepProgram.run (monomialMajorant 2 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  change (L ON).size (consumed.foldl (fun t p => t.set p.1 (some p.2)) initial) ≤ _
  set X := (inputEncoding (L ON) E_cofacialPinsProgramWriters).size (initial, entries)
  have hX : X = 2 * (L ON).size initial + 1 + (L E_cofacialPinsProgramWriters).size entries := by
    simp only [X, prodBitEncoding_size]
  have hinit : (L ON).size initial ≤ X := by omega
  have hentry : ∀ x ∈ consumed.foldl (fun t p => t.set p.1 (some p.2)) initial, ON.size x ≤ X := by
    intro x hx
    rcases pinTable_foldl_mem consumed initial x hx with h | ⟨p, hp, rfl⟩
    · exact (elementSize_le_listBitEncodingSize ON h).trans hinit
    · have hmem : p ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hp
      have hle : E_cofacialPinsProgramWriters.size p ≤ (L E_cofacialPinsProgramWriters).size entries := elementSize_le_listBitEncodingSize E_cofacialPinsProgramWriters hmem
      have hp2 : N_cofacialPinsProgramWriters.size p.2 + 1 ≤ E_cofacialPinsProgramWriters.size p := by simp only [E_cofacialPinsProgramWriters, P, prodBitEncoding_size]; omega
      simp only [ON, optionBitEncoding_size_some]
      change N_cofacialPinsProgramWriters.size p.2 + 1 ≤ X
      omega
  have hlen : (consumed.foldl (fun t p => t.set p.1 (some p.2)) initial).length ≤ X := by
    rw [length_foldl_set]
    exact (length_le_listBitEncodingSize ON initial).trans hinit
  have htok := listEncodingTokenCount_le ON _ X hentry
  rw [listBitEncoding_size]
  have hmul := Nat.mul_le_mul_right (X + 1) hlen
  nlinarith

/-- The empty table of `n` free vertices. -/
def emptyTablePart : Program PinnedNumericGraph (List (Option ℕ)) GE (L ON) :=
  (mapFramedList (constant unitBitEncoding ON none)).comp
    (unaryMarkers.comp numericVertexCountProgram)

@[simp] theorem emptyTablePart_run (g : PinnedNumericGraph) :
    emptyTablePart.run g = List.replicate g.1.1 none := by
  simp [emptyTablePart, numericVertexCountProgram, graphPart, unaryMarkers]

/-- The pin table of a numeric pinned graph, written by a fold over the pins. -/
def pinTableProgram : Program PinnedNumericGraph (List (Option ℕ)) GE (L ON) :=
  ((threadedListFold (L ON) E_cofacialPinsProgramWriters pinTableStepProgram 2 2 pinTableStep_prefixBound).comp
    (emptyTablePart.fanout pinsPart)).transport (fun g => pinTable g.1.1 g.2) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [Program.comp_run, Program.fanout_run, threadedListFold_run, emptyTablePart_run]
      rfl)

@[simp] theorem pinTableProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    pinTableProgram.run ((n, edges), pins) = pinTable n pins := rfl

/-! ### The shore system -/

/-- The unit word at a position, over the list of positions `0, …, w-1`. -/
def rangeUnitWordProgram : Program (List ℕ × ℕ) (List Bool) (P (L N_cofacialPinsProgramWriters) N_cofacialPinsProgramWriters) (L B_cofacialPinsProgramWriters) :=
  (mapFramedList equal).comp (attachRetainedToFramedList N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters)

@[simp] theorem rangeUnitWordProgram_run (w i : ℕ) :
    rangeUnitWordProgram.run (List.range w, i) = unitWord w i := by
  simp [rangeUnitWordProgram, unitWord, Function.comp_def]

def xorEntryProgram : Program (ℕ × (ℕ × ℕ)) Bool (P N_cofacialPinsProgramWriters E_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters := by
  let j := projectFirst N_cofacialPinsProgramWriters E_cofacialPinsProgramWriters
  let e := projectSecond N_cofacialPinsProgramWriters E_cofacialPinsProgramWriters
  let a := equal.comp (j.fanout ((projectFirst N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters).comp e))
  let b := equal.comp (j.fanout ((projectSecond N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters).comp e))
  exact (ofFiniteDomain (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters fun p : Bool × Bool => p.1 ^^ p.2).comp (a.fanout b)

/-- The sum of two unit words, over the list of positions `0, …, w-1`. -/
def rangeXorUnitWordProgram : Program (List ℕ × (ℕ × ℕ)) (List Bool) (P (L N_cofacialPinsProgramWriters) E_cofacialPinsProgramWriters) (L B_cofacialPinsProgramWriters) :=
  (mapFramedList xorEntryProgram).comp (attachRetainedToFramedList N_cofacialPinsProgramWriters E_cofacialPinsProgramWriters)

@[simp] theorem rangeXorUnitWordProgram_run (w i j : ℕ) :
    rangeXorUnitWordProgram.run (List.range w, (i, j)) = xorUnitWord w i j := by
  simp [rangeXorUnitWordProgram, xorUnitWord, xorEntryProgram, Function.comp_def]

def edgeRowProgram : Program ((ℕ × ℕ) × List ℕ) BoolParityRow (P E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)) R_cofacialPinsProgramWriters :=
  (rangeXorUnitWordProgram.comp (swapProduct E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters))).fanout (constant (P E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)) B_cofacialPinsProgramWriters true)

@[simp] theorem edgeRowProgram_run (e : ℕ × ℕ) (w : ℕ) :
    edgeRowProgram.run (e, List.range w) = (xorUnitWord w e.1 e.2, true) := by
  rcases e with ⟨i, j⟩
  simp [edgeRowProgram]

def CofacialPinsProgramWriters.pinRowProgram : Program ((ℕ × ℕ) × List ℕ) BoolParityRow (P E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)) R_cofacialPinsProgramWriters := by
  let pin := projectFirst E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)
  let range := projectSecond E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)
  let word := rangeUnitWordProgram.comp (range.fanout ((projectFirst N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters).comp pin))
  exact word.fanout ((stateBitProgram 5).comp ((projectSecond N_cofacialPinsProgramWriters N_cofacialPinsProgramWriters).comp pin))

@[simp] theorem CofacialPinsProgramWriters.pinRowProgram_run (pin : ℕ × ℕ) (w : ℕ) :
    pinRowProgram.run (pin, List.range w) = (unitWord w pin.1, pin.2.testBit 5) := by
  simp [pinRowProgram]

/-- The shore system of a numeric pinned graph. -/
def shoreRowsProgram : Program PinnedNumericGraph (List BoolParityRow) GE (L R_cofacialPinsProgramWriters) := by
  let edgeRows := (mapFramedList edgeRowProgram).comp
    ((attachRetainedToFramedList E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)).comp (numericEdgesProgram.fanout rangePart))
  let pinRows := (mapFramedList pinRowProgram).comp
    ((attachRetainedToFramedList E_cofacialPinsProgramWriters (L N_cofacialPinsProgramWriters)).comp (pinsPart.fanout rangePart))
  exact ((appendFramedList R_cofacialPinsProgramWriters).comp (edgeRows.fanout pinRows)).transport
    (fun g => shoreRows g.1.1 g.1.2 g.2) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp +zetaDelta [shoreRows, numericEdgesProgram, pinsPart, graphPart, Function.comp_def])

@[simp] theorem shoreRowsProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    shoreRowsProgram.run ((n, edges), pins) = shoreRows n edges pins := rfl

/-! ### The label system -/

/-- The adjacency rows of a numeric pinned graph. -/
def adjacencyRowsProgram : Program PinnedNumericGraph (List (List Bool)) GE (L (L B_cofacialPinsProgramWriters)) :=
  booleanClearDiagonalProgram.comp (booleanGramRowsProgram.comp
    (numericGraphIncidenceRowsProgram.comp graphPart))

@[simp] theorem adjacencyRowsProgram_run (g : PinnedNumericGraph) :
    adjacencyRowsProgram.run g = adjacencyRows g.1.1 g.1.2 := rfl

private theorem range_mapIdx_getD {α : Type} (n : ℕ) (a : List α) (d : α) :
    (List.range n).mapIdx (fun i v => (v, a[i]?.getD d)) =
      (List.range n).map fun v => (v, a.getD v d) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD]

private theorem map_range_mapIdx_getD {α β : Type} (n : ℕ) (f : ℕ → α) (b : List β) (d : β) :
    ((List.range n).map f).mapIdx (fun i x => (x, b[i]?.getD d)) =
      (List.range n).map fun v => (f v, b.getD v d) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD]

/-- Every vertex with its adjacency row and its table entry. -/
def CofacialPinsProgramWriters.vertexDataPart :
    Program PinnedNumericGraph (List ((ℕ × List Bool) × Option ℕ)) GE (L (P (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON)) :=
  (zipFramedListsWithDefault (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON none).comp
    (((zipFramedListsWithDefault N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters) []).comp (rangePart.fanout adjacencyRowsProgram)).fanout
      pinTableProgram)

theorem vertexDataPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    vertexDataPart.run ((n, edges), pins) = (List.range n).map fun v =>
      ((v, (adjacencyRows n edges).getD v []), (pinTable n pins).getD v none) := by
  simp only [vertexDataPart, Program.comp_run, Program.fanout_run, zipFramedListsWithDefault_run,
    rangePart_run, adjacencyRowsProgram_run, pinTableProgram_run]
  rw [range_mapIdx_getD, map_range_mapIdx_getD]

private theorem unitWord_two_mul_low {n v : ℕ} (hv : v < n) :
    unitWord (2 * n) v = unitWord n v ++ List.replicate n false := by
  rw [unitWord, two_mul, List.range_add, List.map_append, List.map_map, unitWord]
  congr 1
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [List.mem_map, List.mem_range, Function.comp_apply] at hb
  obtain ⟨j, _, rfl⟩ := hb
  simp
  omega

private theorem unitWord_two_mul_high (n v : ℕ) :
    unitWord (2 * n) (n + v) = List.replicate n false ++ unitWord n v := by
  rw [unitWord, two_mul, List.range_add, List.map_append, List.map_map, unitWord]
  congr 1
  · apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    simp
    omega
  · apply List.map_congr_left
    intro j _
    simp

/-- The row of the label system in block `c` at one vertex, given the vertex, its
adjacency row and table entry, the zero word of width `n` and the positions
`0, …, n-1`. -/
def labelEntryProgram (c : Bool) :
    Program (((ℕ × List Bool) × Option ℕ) × (List Bool × List ℕ)) BoolParityRow
      (P (P (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON) (P (L B_cofacialPinsProgramWriters) (L N_cofacialPinsProgramWriters))) R_cofacialPinsProgramWriters := by
  let x := projectFirst (P (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON) (P (L B_cofacialPinsProgramWriters) (L N_cofacialPinsProgramWriters))
  let ctx := projectSecond (P (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON) (P (L B_cofacialPinsProgramWriters) (L N_cofacialPinsProgramWriters))
  let v := (projectFirst N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)).comp ((projectFirst (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON).comp x)
  let adj := (projectSecond N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)).comp ((projectFirst (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON).comp x)
  let entry := (projectSecond (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON).comp x
  let zeros := (projectFirst (L B_cofacialPinsProgramWriters) (L N_cofacialPinsProgramWriters)).comp ctx
  let range := (projectSecond (L B_cofacialPinsProgramWriters) (L N_cofacialPinsProgramWriters)).comp ctx
  let unit := rangeUnitWordProgram.comp (range.fanout v)
  let present := (optionIsSome N_cofacialPinsProgramWriters).comp entry
  let someWord := (appendFramedList B_cofacialPinsProgramWriters).comp (if c then zeros.fanout unit else unit.fanout zeros)
  let noneWord := (appendFramedList B_cofacialPinsProgramWriters).comp (if c then zeros.fanout adj else adj.fanout zeros)
  let word := (selectByBool (L B_cofacialPinsProgramWriters)).comp (present.fanout (someWord.fanout noneWord))
  let bit := (stateBitProgram (if c then 1 else 2)).comp ((optionGetD N_cofacialPinsProgramWriters 0).comp entry)
  let target := (selectByBool B_cofacialPinsProgramWriters).comp (present.fanout (bit.fanout (constant _ B_cofacialPinsProgramWriters false)))
  exact word.fanout target

theorem labelEntryProgram_run (c : Bool) {n v : ℕ} (hv : v < n) (adj : List Bool)
    (entry : Option ℕ) :
    (labelEntryProgram c).run (((v, adj), entry), (List.replicate n false, List.range n)) =
      labelRow n c v adj entry := by
  cases c <;> cases entry <;>
    simp [labelEntryProgram, labelRow, unitWord_two_mul_low hv, unitWord_two_mul_high]

/-- The label system of a numeric pinned graph, on `2n` unknowns. -/
def labelRowsProgram : Program PinnedNumericGraph (List BoolParityRow) GE (L R_cofacialPinsProgramWriters) := by
  let data := vertexDataPart.fanout (zerosPart.fanout rangePart)
  let half (c : Bool) := (mapFramedList (labelEntryProgram c)).comp
    ((attachRetainedToFramedList (P (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) ON) (P (L B_cofacialPinsProgramWriters) (L N_cofacialPinsProgramWriters))).comp data)
  exact ((appendFramedList R_cofacialPinsProgramWriters).comp ((half false).fanout (half true))).transport
    (fun g => labelRows g.1.1 g.1.2 (pinTable g.1.1 g.2)) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [half, data, Program.comp_run, Program.fanout_run, appendFramedList_run,
        attachRetainedToFramedList_run, mapFramedList_run, vertexDataPart_run, zerosPart_run,
        rangePart_run, List.map_map, labelRows]
      congr 1 <;>
      · apply List.map_congr_left
        intro v hv
        exact labelEntryProgram_run _ (List.mem_range.mp hv) _ _)

@[simp] theorem labelRowsProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    labelRowsProgram.run ((n, edges), pins) = labelRows n edges (pinTable n pins) := rfl

/-! ### The frequency bits and the free vertices -/

def frequencyEntryProgram : Program (Option ℕ) (Bool × Bool) ON (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) := by
  let s := optionGetD N_cofacialPinsProgramWriters 0
  let bits := ((stateBitProgram 4).comp s).fanout ((stateBitProgram 3).comp s)
  exact (selectByBool (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters)).comp
    ((optionIsSome N_cofacialPinsProgramWriters).fanout (bits.fanout (constant ON (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) (false, false))))

/-- The frequency bits of the pins of a numeric pinned graph. -/
def pinFrequencyBitsProgram : Program PinnedNumericGraph (List (Bool × Bool)) GE (L (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters)) :=
  ((mapFramedList frequencyEntryProgram).comp pinTableProgram).transport
    (fun g => pinFrequencyBits (pinTable g.1.1 g.2)) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [Program.comp_run, mapFramedList_run, pinTableProgram_run, pinFrequencyBits]
      apply List.map_congr_left
      intro entry _
      cases entry <;> simp [frequencyEntryProgram])

@[simp] theorem pinFrequencyBitsProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    pinFrequencyBitsProgram.run ((n, edges), pins) = pinFrequencyBits (pinTable n pins) := rfl

def isNoneProgram : Program (Option ℕ) Bool ON B_cofacialPinsProgramWriters :=
  (ofFiniteDomain B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters (!·)).comp (optionIsSome N_cofacialPinsProgramWriters)

private theorem isNoneProgram_run' : isNoneProgram.run = Option.isNone := by
  funext entry
  cases entry <;> rfl

def freeEntriesPart : Program PinnedNumericGraph (List (Option ℕ)) GE (L ON) :=
  (filterFramedList isNoneProgram).comp pinTableProgram

theorem freeEntriesPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    freeEntriesPart.run ((n, edges), pins) = (pinTable n pins).filter Option.isNone := by
  simp only [freeEntriesPart, Program.comp_run, filterFramedList_run, pinTableProgram_run,
    isNoneProgram_run']

/-- The number of free vertices of a numeric pinned graph, in binary. -/
def freeVertexCountProgram : Program PinnedNumericGraph ℕ GE N_cofacialPinsProgramWriters :=
  ((lengthFramedList ON).comp freeEntriesPart).transport
    (fun g => freeVertexCount (pinTable g.1.1 g.2)) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [Program.comp_run, lengthFramedList_run, freeEntriesPart_run, freeVertexCount,
        List.countP_eq_length_filter])

@[simp] theorem freeVertexCountProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    freeVertexCountProgram.run ((n, edges), pins) = freeVertexCount (pinTable n pins) := rfl

/-! ### The number of shore solutions -/

/-- The empty basis of any width is well shaped. -/
theorem boolBasisWellShaped_replicate_none (n : ℕ) :
    boolBasisWellShaped (List.replicate n none) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change boolBasisWellShaped (none :: List.replicate n none)
    exact ih

def initialBasisPart : Program PinnedNumericGraph (Option BoolParityBasis) GE OB_cofacialPinsProgramWriters :=
  (optionSome (L OR)).comp
    ((mapFramedList (constant unitBitEncoding OR none)).comp
      (unaryMarkers.comp numericVertexCountProgram))

@[simp] theorem initialBasisPart_run (g : PinnedNumericGraph) :
    initialBasisPart.run g = some (List.replicate g.1.1 none) := by
  simp [initialBasisPart, numericVertexCountProgram, graphPart, unaryMarkers]

def solutionCountOfBasisProgram : Program (Option BoolParityBasis) ℕ OB_cofacialPinsProgramWriters N_cofacialPinsProgramWriters := by
  let basis := (optionGetD (L OR) []).comp (Program.identity OB_cofacialPinsProgramWriters)
  let power := (geometricPowerFromFramedLength.comp unaryRange).comp
    (boolBasisFreeCountProgram.comp basis)
  exact (selectByBool N_cofacialPinsProgramWriters).comp
    ((optionIsSome (L OR)).fanout (power.fanout (constant OB_cofacialPinsProgramWriters N_cofacialPinsProgramWriters 0)))

theorem solutionCountOfBasisProgram_run (basis : Option BoolParityBasis) :
    solutionCountOfBasisProgram.run basis =
      match basis with
      | none => 0
      | some basis => 2 ^ boolBasisFreeCount basis := by
  cases basis <;> simp [solutionCountOfBasisProgram]

/-- The number of solutions of the shore system, in binary: elimination from the
empty basis of width `n`, then `2` to the number of free columns. -/
def shoreSolutionCountProgram : Program PinnedNumericGraph ℕ GE N_cofacialPinsProgramWriters :=
  (solutionCountOfBasisProgram.comp
    (boolAddRowsOptionProgram.comp (initialBasisPart.fanout shoreRowsProgram))).transport
    (fun g => shoreSolutionCount g.1.1 g.1.2 g.2) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [Program.comp_run, Program.fanout_run, initialBasisPart_run,
        shoreRowsProgram_run, boolAddRowsOptionProgram_run, solutionCountOfBasisProgram_run]
      rw [boolAddRowsOptionFold_eq_basisAddRows _ _ (boolBasisWellShaped_replicate_none n) (by
        intro row hrow
        rw [List.length_replicate]
        exact shoreRows_width n edges pins row hrow)]
      rfl)

@[simp] theorem shoreSolutionCountProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    shoreSolutionCountProgram.run ((n, edges), pins) = shoreSolutionCount n edges pins := rfl

/-! ### The twin factor -/

def diagonalEntryProgram : Program (ℕ × List Bool) Bool (P N_cofacialPinsProgramWriters (L B_cofacialPinsProgramWriters)) B_cofacialPinsProgramWriters :=
  selectFramedListGetD B_cofacialPinsProgramWriters false

/-- The degree parities of a numeric pinned graph. -/
def degreeParitiesPart : Program PinnedNumericGraph (List Bool) GE (L B_cofacialPinsProgramWriters) :=
  (mapFramedList diagonalEntryProgram).comp ((enumerateFramedList (L B_cofacialPinsProgramWriters)).comp
    (booleanGramRowsProgram.comp (numericGraphIncidenceRowsProgram.comp graphPart)))

private theorem degreeParitiesPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    degreeParitiesPart.run ((n, edges), pins) = degreeParities n edges := by
  simp only [degreeParitiesPart, Program.comp_run, mapFramedList_run, enumerateFramedList_run,
    booleanGramRowsProgram_run, graphPart_run, numericGraphIncidenceRowsProgram_run, degreeParities]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [diagonalEntryProgram, List.getD_eq_getElem?_getD]

private theorem degreeParities_length (n : ℕ) (edges : List (ℕ × ℕ)) :
    (degreeParities n edges).length = n := by
  simp [degreeParities, booleanGramRows_length, numericGraphIncidenceRows_eq_ofFn]

def vertexParityPart : Program PinnedNumericGraph (List (Bool × Option ℕ)) GE
    (L (P B_cofacialPinsProgramWriters ON)) :=
  (zipFramedListsWithDefault B_cofacialPinsProgramWriters ON none).comp (degreeParitiesPart.fanout pinTableProgram)

private theorem vertexParityPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    vertexParityPart.run ((n, edges), pins) = (degreeParities n edges).zip (pinTable n pins) := by
  have h := zipFramedListsWithDefault_eq_zip_of_length_eq B_cofacialPinsProgramWriters ON none
    (degreeParities n edges) (pinTable n pins)
    (by rw [degreeParities_length, pinTable_length])
  simp only [vertexParityPart, Program.comp_run, Program.fanout_run, degreeParitiesPart_run,
    pinTableProgram_run]
  exact h

def CofacialPinsProgramWriters.evenEntryProgram : Program (Bool × Option ℕ) Bool (P B_cofacialPinsProgramWriters ON) B_cofacialPinsProgramWriters :=
  (ofFiniteDomain (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters fun p : Bool × Bool => p.2 || !p.1).comp
    ((projectFirst B_cofacialPinsProgramWriters ON).fanout ((optionIsSome N_cofacialPinsProgramWriters).comp (projectSecond B_cofacialPinsProgramWriters ON)))

private theorem foldl_and_map {α : Type} (f : α → Bool) (l : List α) :
    ∀ acc : Bool, (l.map f).foldl (fun a b => a && b) acc = (acc && l.all f) := by
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; simp [ih, Bool.and_assoc]

def freeDegreesEvenPart : Program PinnedNumericGraph Bool GE B_cofacialPinsProgramWriters :=
  allBoolFramedListProgram.comp ((mapFramedList evenEntryProgram).comp vertexParityPart)

theorem freeDegreesEvenPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    freeDegreesEvenPart.run ((n, edges), pins) = freeDegreesEven n edges (pinTable n pins) := by
  simp only [freeDegreesEvenPart, Program.comp_run, allBoolFramedListProgram_run,
    mapFramedList_run, vertexParityPart_run, foldl_and_map, Bool.true_and, freeDegreesEven]
  congr 1

def signEntryProgram : Program (Bool × Option ℕ) Bool (P B_cofacialPinsProgramWriters ON) B_cofacialPinsProgramWriters := by
  let odd := projectFirst B_cofacialPinsProgramWriters ON
  let entry := projectSecond B_cofacialPinsProgramWriters ON
  let twin := (stateBitProgram 0).comp ((optionGetD N_cofacialPinsProgramWriters 0).comp entry)
  let both := (ofFiniteDomain (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters fun p : Bool × Bool => p.1 && p.2).comp (twin.fanout odd)
  exact (selectByBool B_cofacialPinsProgramWriters).comp
    (((optionIsSome N_cofacialPinsProgramWriters).comp entry).fanout (both.fanout (constant (P B_cofacialPinsProgramWriters ON) B_cofacialPinsProgramWriters false)))

theorem xorFold_prefixBound :
    IntermediateStateSizeBound B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters (ofFiniteDomain (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters fun p : Bool × Bool => p.1 ^^ p.2).run
      (monomialMajorant 1 0) := by
  intro initial entries consumed remaining _
  simp [boolBitEncoding_size]

def xorFoldProgram : Program (List Bool) Bool (L B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters :=
  (threadedListFold B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters (ofFiniteDomain (P B_cofacialPinsProgramWriters B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters fun p : Bool × Bool => p.1 ^^ p.2) 1 0
    xorFold_prefixBound).comp ((constant (L B_cofacialPinsProgramWriters) B_cofacialPinsProgramWriters false).fanout (Program.identity (L B_cofacialPinsProgramWriters)))

def twinSignParityPart : Program PinnedNumericGraph Bool GE B_cofacialPinsProgramWriters :=
  xorFoldProgram.comp ((mapFramedList signEntryProgram).comp vertexParityPart)

theorem twinSignParityPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    twinSignParityPart.run ((n, edges), pins) = twinSignParity n edges (pinTable n pins) := by
  simp only [twinSignParityPart, xorFoldProgram, Program.comp_run, Program.fanout_run,
    threadedListFold_run, constant_run, Program.identity_run, mapFramedList_run,
    vertexParityPart_run, twinSignParity, foldWords, List.foldl_map]
  congr 1
  funext acc entry
  rcases entry with ⟨b, _ | s⟩ <;> simp [signEntryProgram]

/-- `2` to the number of free vertices. -/
def freeVertexPowerProgram : Program PinnedNumericGraph ℕ GE N_cofacialPinsProgramWriters :=
  geometricPowerFromFramedLength.comp ((mapFramedList (constant ON N_cofacialPinsProgramWriters 0)).comp freeEntriesPart)

theorem freeVertexPowerProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    freeVertexPowerProgram.run ((n, edges), pins) = 2 ^ freeVertexCount (pinTable n pins) := by
  simp only [freeVertexPowerProgram, Program.comp_run, geometricPowerFromFramedLength_run,
    mapFramedList_run, List.length_map, freeEntriesPart_run, freeVertexCount,
    List.countP_eq_length_filter]

theorem integerOfSignedMagnitude_eq (b : Bool) (m : ℕ) :
    integerOfSignedMagnitude (b, m) = (m : ℤ) * if b then -1 else 1 := by
  cases b
  · simp
  · cases m
    · simp
    · rw [integerOfSignedMagnitude_negSucc]
      simp [Int.negSucc_eq]

/-- The twin factor of a numeric pinned graph, as an integer. -/
def twinFactorValueProgram : Program PinnedNumericGraph ℤ GE intBitEncoding := by
  let magnitude := (selectByBool N_cofacialPinsProgramWriters).comp
    (freeDegreesEvenPart.fanout (freeVertexPowerProgram.fanout (constant GE N_cofacialPinsProgramWriters 0)))
  exact (integerOfSignedMagnitudeProgram.comp (twinSignParityPart.fanout magnitude)).transport
    (fun g => twinFactorValue g.1.1 g.1.2 (pinTable g.1.1 g.2)) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [magnitude, Program.comp_run, Program.fanout_run,
        integerOfSignedMagnitudeProgram_run, twinSignParityPart_run, selectByBool_run,
        freeDegreesEvenPart_run, freeVertexPowerProgram_run, constant_run,
        integerOfSignedMagnitude_eq, twinFactorValue]
      split_ifs <;> simp)

@[simp] theorem twinFactorValueProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    twinFactorValueProgram.run ((n, edges), pins) = twinFactorValue n edges (pinTable n pins) :=
  rfl

/-! ### Polynomial time -/

/-- The pin table is computable in polynomial time. -/
theorem pinTable_polytime :
    PolytimeComputable pinnedNumericGraphEncoding
        (listBitEncoding (optionBitEncoding natBitEncoding))
      fun g => pinTable g.1.1 g.2 :=
  pinTableProgram.polytime

/-- The shore system is computable in polynomial time. -/
theorem shoreRows_polytime :
    PolytimeComputable pinnedNumericGraphEncoding
      (listBitEncoding (prodBitEncoding (listBitEncoding boolBitEncoding) boolBitEncoding))
      fun g => shoreRows g.1.1 g.1.2 g.2 :=
  shoreRowsProgram.polytime

/-- The label system is computable in polynomial time. -/
theorem labelRows_polytime :
    PolytimeComputable pinnedNumericGraphEncoding
      (listBitEncoding (prodBitEncoding (listBitEncoding boolBitEncoding) boolBitEncoding))
      fun g => labelRows g.1.1 g.1.2 (pinTable g.1.1 g.2) :=
  labelRowsProgram.polytime

/-- The frequency bits of the pins are computable in polynomial time. -/
theorem pinFrequencyBits_polytime :
    PolytimeComputable pinnedNumericGraphEncoding
      (listBitEncoding (prodBitEncoding boolBitEncoding boolBitEncoding))
      fun g => pinFrequencyBits (pinTable g.1.1 g.2) :=
  pinFrequencyBitsProgram.polytime

/-- The number of free vertices is computable in polynomial time. -/
theorem freeVertexCount_polytime :
    PolytimeComputable pinnedNumericGraphEncoding natBitEncoding
      fun g => freeVertexCount (pinTable g.1.1 g.2) :=
  freeVertexCountProgram.polytime

/-- The number of solutions of the shore system is computable in polynomial time. -/
theorem shoreSolutionCount_polytime :
    PolytimeComputable pinnedNumericGraphEncoding natBitEncoding
      fun g => shoreSolutionCount g.1.1 g.1.2 g.2 :=
  shoreSolutionCountProgram.polytime

/-- The twin factor is computable in polynomial time. -/
theorem twinFactorValue_polytime :
    PolytimeComputable pinnedNumericGraphEncoding intBitEncoding
      fun g => twinFactorValue g.1.1 g.1.2 (pinTable g.1.1 g.2) :=
  twinFactorValueProgram.polytime

end

end SymPlGH.Paper.RealHadamard
