module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPinnedDomains
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid port-pin checks on one local tuple row

The physical pin is a triple of natural numbers. A row is retained when
every pin on its occurrence matches the indexed label in the row. The
machine checks the port bound explicitly, so an out-of-range pin rejects
the row even when its label is zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkPortPinFilterProgram := natBitEncoding
abbrev Row_finiteNetworkPortPinFilterProgram := listBitEncoding N_finiteNetworkPortPinFilterProgram
abbrev FiniteNetworkPortPinFilterProgram.RawPin := ℕ × (ℕ × ℕ)
open FiniteNetworkPortPinFilterProgram
abbrev FiniteNetworkPortPinFilterProgram.Pin := prodBitEncoding N_finiteNetworkPortPinFilterProgram (prodBitEncoding N_finiteNetworkPortPinFilterProgram N_finiteNetworkPortPinFilterProgram)
abbrev FiniteNetworkPortPinFilterProgram.Context := prodBitEncoding N_finiteNetworkPortPinFilterProgram Row_finiteNetworkPortPinFilterProgram
abbrev Entry_finiteNetworkPortPinFilterProgram := prodBitEncoding Context Pin
abbrev FiniteNetworkPortPinFilterProgram.Pins := listBitEncoding Pin
abbrev FiniteNetworkPortPinFilterProgram.RowContext := prodBitEncoding N_finiteNetworkPortPinFilterProgram Pins
abbrev RowEntry := prodBitEncoding RowContext Row_finiteNetworkPortPinFilterProgram
abbrev RowInput_finiteNetworkPortPinFilterProgram := prodBitEncoding RowContext (listBitEncoding Row_finiteNetworkPortPinFilterProgram)

/-- Physical pin triples represented as the semantic pin structure. -/
def rawPortPins (pins : List RawPin) : List FiniteNetworkPortPin :=
  pins.map fun pin => ⟨pin.1, pin.2.1, pin.2.2⟩

/-- A physical triple list accepts a row exactly when its semantic pin
list accepts that row. -/
theorem rawPortPins_accept_iff
    (pins : List RawPin) (vertex : ℕ) (row : List ℕ) :
    (∀ pin ∈ pins, pin.1 = vertex →
      row[pin.2.1]? = some pin.2.2) ↔
      FiniteNetworkPortPinsAccept (rawPortPins pins) vertex row := by
  constructor
  · intro h pin hmem hvertex
    obtain ⟨source, hsource, heq⟩ := List.mem_map.mp hmem
    subst pin
    exact h source hsource hvertex
  · intro h pin hmem hvertex
    apply h ⟨pin.1, pin.2.1, pin.2.2⟩
    · exact List.mem_map.mpr ⟨pin, hmem, rfl⟩
    · exact hvertex

/-- One physical pin accepts a row at the supplied occurrence. -/
def rawPortPinAccept (vertex : ℕ) (row : List ℕ)
    (pin : RawPin) : Bool :=
  if pin.1 = vertex then
    decide (row[pin.2.1]? = some pin.2.2)
  else true

/-- Standard-TM2 check of one physical pin against one row. -/
noncomputable def rawPortPinAcceptProgram :
    Program ((ℕ × List ℕ) × RawPin) Bool Entry_finiteNetworkPortPinFilterProgram boolBitEncoding := by
  let N_finiteNetworkPortPinFilterProgram := N_finiteNetworkPortPinFilterProgram
  let R := Row_finiteNetworkPortPinFilterProgram
  let Pi := Pin
  let C := Context
  let E := Entry_finiteNetworkPortPinFilterProgram
  let context : Program _ (ℕ × List ℕ) E C :=
    projectFirst C Pi
  let pin : Program _ RawPin E Pi :=
    projectSecond C Pi
  let vertex : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (projectFirst N_finiteNetworkPortPinFilterProgram R).comp context
  let row : Program _ (List ℕ) E R :=
    (projectSecond N_finiteNetworkPortPinFilterProgram R).comp context
  let pinVertex : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (projectFirst N_finiteNetworkPortPinFilterProgram (prodBitEncoding N_finiteNetworkPortPinFilterProgram N_finiteNetworkPortPinFilterProgram)).comp pin
  let pinTail : Program _ (ℕ × ℕ) E
      (prodBitEncoding N_finiteNetworkPortPinFilterProgram N_finiteNetworkPortPinFilterProgram) :=
    (projectSecond N_finiteNetworkPortPinFilterProgram (prodBitEncoding N_finiteNetworkPortPinFilterProgram N_finiteNetworkPortPinFilterProgram)).comp pin
  let port : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (projectFirst N_finiteNetworkPortPinFilterProgram N_finiteNetworkPortPinFilterProgram).comp pinTail
  let label : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (projectSecond N_finiteNetworkPortPinFilterProgram N_finiteNetworkPortPinFilterProgram).comp pinTail
  let atVertex : Program _ Bool E boolBitEncoding :=
    equal.comp (pinVertex.fanout vertex)
  let rowLength : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (lengthFramedList N_finiteNetworkPortPinFilterProgram).comp row
  let inBounds : Program _ Bool E boolBitEncoding :=
    lessThan.comp (port.fanout rowLength)
  let rowValue : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (selectFramedListGetD N_finiteNetworkPortPinFilterProgram 0).comp (port.fanout row)
  let sameLabel : Program _ Bool E boolBitEncoding :=
    equal.comp (rowValue.fanout label)
  let presentMatch : Program _ Bool E boolBitEncoding :=
    andBoolProgram.comp (inBounds.fanout sameLabel)
  exact (selectByBool boolBitEncoding).comp
    (atVertex.fanout
      (presentMatch.fanout (constant E boolBitEncoding true)))

/-- The pin accept program tests whether a row is accepted by a pin. -/
@[simp] theorem rawPortPinAcceptProgram_run
    (vertex : ℕ) (row : List ℕ) (pin : RawPin) :
    rawPortPinAcceptProgram.run ((vertex, row), pin) =
      rawPortPinAccept vertex row pin := by
  simp [rawPortPinAcceptProgram, rawPortPinAccept]
  by_cases hvertex : pin.1 = vertex
  · simp [hvertex]
    by_cases hport : pin.2.1 < row.length
    · simp [hport]
    · simp [hport]
  · simp [hvertex]

/-- Check all physical pins against one local tuple row. -/
noncomputable def rawPortPinsAcceptRowProgram :
    Program ((ℕ × List RawPin) × List ℕ) Bool
      RowEntry boolBitEncoding := by
  let N_finiteNetworkPortPinFilterProgram := N_finiteNetworkPortPinFilterProgram
  let R := Row_finiteNetworkPortPinFilterProgram
  let Ps := Pins
  let C := RowContext
  let E := RowEntry
  let context : Program _ (ℕ × List RawPin) E C :=
    projectFirst C R
  let row : Program _ (List ℕ) E R :=
    projectSecond C R
  let vertex : Program _ ℕ E N_finiteNetworkPortPinFilterProgram :=
    (projectFirst N_finiteNetworkPortPinFilterProgram Ps).comp context
  let pins : Program _ (List RawPin) E Ps :=
    (projectSecond N_finiteNetworkPortPinFilterProgram Ps).comp context
  let pinContext : Program _ (ℕ × List ℕ) E Context :=
    vertex.fanout row
  let checks : Program _ (List Bool) E
      (listBitEncoding boolBitEncoding) :=
    (retainedWordRow rawPortPinAcceptProgram).comp
      (pinContext.fanout pins)
  exact allBoolFramedListProgram.comp checks

/-- The pins accept program tests whether a row is accepted by all pins of its vertex. -/
@[simp] theorem rawPortPinsAcceptRowProgram_run
    (vertex : ℕ) (pins : List RawPin) (row : List ℕ) :
    rawPortPinsAcceptRowProgram.run ((vertex, pins), row) =
      decide (∀ pin ∈ pins, pin.1 = vertex →
        row[pin.2.1]? = some pin.2.2) := by
  change allBoolFramedListProgram.run
      (pins.map fun pin => rawPortPinAcceptProgram.run
        ((vertex, row), pin)) = _
  apply Bool.eq_iff_iff.mpr
  rw [allBoolFramedListProgram_eq_true_iff, decide_eq_true_eq]
  simp [rawPortPinAccept]

/-- Source-paid filter of one occurrence's full tuple block by every
physical port pin. -/
noncomputable def rawPortPinsFilterRowsProgram :
    Program ((ℕ × List RawPin) × List (List ℕ))
      (List (List ℕ)) RowInput_finiteNetworkPortPinFilterProgram (listBitEncoding Row_finiteNetworkPortPinFilterProgram) := by
  let R := Row_finiteNetworkPortPinFilterProgram
  let Rs := listBitEncoding R
  let C := RowContext
  let E := RowEntry
  let enriched : Program _
      (List ((ℕ × List RawPin) × List ℕ)) RowInput_finiteNetworkPortPinFilterProgram
      (listBitEncoding E) :=
    retainedWordRow (Program.identity E)
  let accepted : Program _
      (List ((ℕ × List RawPin) × List ℕ)) RowInput_finiteNetworkPortPinFilterProgram
      (listBitEncoding E) :=
    (filterFramedList rawPortPinsAcceptRowProgram).comp
      enriched
  exact (mapFramedList (projectSecond C R)).comp accepted

/-- The pin filter program keeps the rows compatible with the pins at a vertex. -/
@[simp] theorem rawPortPinsFilterRowsProgram_run
    (vertex : ℕ) (pins : List RawPin)
    (rows : List (List ℕ)) :
    rawPortPinsFilterRowsProgram.run ((vertex, pins), rows) =
      rows.filter fun row =>
        decide (∀ pin ∈ pins, pin.1 = vertex →
          row[pin.2.1]? = some pin.2.2) := by
  have hproj : (projectSecond RowContext Row_finiteNetworkPortPinFilterProgram).run =
      (Prod.snd : ((ℕ × List RawPin) × List ℕ) → List ℕ) := by
    funext entry
    rfl
  have hid : (Program.identity RowEntry).run =
      (id : ((ℕ × List RawPin) × List ℕ) →
        ((ℕ × List RawPin) × List ℕ)) := rfl
  simp only [rawPortPinsFilterRowsProgram,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run, retainedWordRow_run,
    hproj, hid]
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp only [id_eq] at ih
      simp only [List.map_cons, List.filter_cons, id_eq]
      rw [rawPortPinsAcceptRowProgram_run]
      by_cases h : decide (∀ pin ∈ pins,
          pin.1 = vertex → row[pin.2.1]? = some pin.2.2) = true
      · simp [h, ih]
      · simp [h, ih]

end SymPlGH.Bridge
