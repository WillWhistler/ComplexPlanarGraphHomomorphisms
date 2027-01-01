module

public import SymPlGH.Problem.Matching.MatchingGraphNumericPortTable
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Certified first port lookup by edge label

A well-formed RawCode uses each edge label once on each side. The lookup
machine projects the labels from an ordered numeric port table, finds the
first matching index, then reads the full record at that index. Absent
labels return a fixed zero record; valid codes never take that branch.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingGraphNumericPortLookup.N := natBitEncoding
open MatchingGraphNumericPortLookup
abbrev MatchingGraphNumericPortLookup.pairN := prodBitEncoding N N
abbrev MatchingGraphNumericPortLookup.portRecordEncoding := prodBitEncoding N pairN
abbrev MatchingGraphNumericPortLookup.portTableEncoding := listBitEncoding portRecordEncoding
abbrev lookupInputEncoding :=
  prodBitEncoding N portTableEncoding

/-- A total ordered lookup of the record carrying one edge label. -/
def numericPortLookup
    (edge : ℕ) (table : List NumericPortRecord) :
    NumericPortRecord :=
  table[(table.map Prod.fst).idxOf edge]?.getD
    (0, (0, 0))

/-- Standard polynomial-time TM2 implementation of first edge-label
lookup in a physically framed numeric port table. -/
noncomputable def numericPortLookupProgram :
    Program (ℕ × List NumericPortRecord)
      NumericPortRecord
      lookupInputEncoding portRecordEncoding := by
  let edge : Program _ _ lookupInputEncoding N :=
    projectFirst N portTableEncoding
  let table : Program _ _ lookupInputEncoding
      portTableEncoding :=
    projectSecond N portTableEncoding
  let labels : Program _ _ lookupInputEncoding
      (listBitEncoding N) :=
    (mapFramedList (projectFirst N pairN)).comp table
  let index : Program _ _ lookupInputEncoding N :=
    (firstIndexFramedList N).comp
      (edge.fanout labels)
  exact (selectFramedListGetD portRecordEncoding
    (0, (0, 0))).comp (index.fanout table)

/-- The port lookup program finds the port record of an edge. -/
@[simp] theorem numericPortLookupProgram_run
    (edge : ℕ) (table : List NumericPortRecord) :
    numericPortLookupProgram.run (edge, table) =
      numericPortLookup edge table := by
  have hfirst :
      (projectFirst N pairN).run =
        (Prod.fst : NumericPortRecord → ℕ) := by
    funext record
    rfl
  simp [numericPortLookupProgram, numericPortLookup,
    hfirst]

/-- If a label has one record in the table, first-occurrence lookup returns
that record. This is independent of the numeric row encoding. -/
theorem numericPortLookup_eq_of_unique
    (edge : ℕ) (table : List NumericPortRecord)
    (expected : NumericPortRecord)
    (hexpected : expected ∈ table)
    (hlabel : expected.1 = edge)
    (hunique : ∀ record ∈ table,
      record.1 = edge → record = expected) :
    numericPortLookup edge table = expected := by
  have hlabels : edge ∈ table.map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨expected, hexpected, hlabel⟩
  have hget := List.getElem?_idxOf hlabels
  cases hrecord :
      table[(table.map Prod.fst).idxOf edge]? with
  | none =>
      have hnone :
          (table.map Prod.fst)[(table.map Prod.fst).idxOf edge]? =
            none := by
        simp only [List.getElem?_map,
          hrecord, Option.map_none]
      rw [hnone] at hget
      cases hget
  | some record =>
      have hmem : record ∈ table :=
        List.mem_of_getElem? hrecord
      have heq : record.1 = edge := by
        have hsome : some record.1 = some edge := by
          simpa only [List.getElem?_map,
            hrecord, Option.map_some] using hget
        exact Option.some.inj hsome
      simp [numericPortLookup, hrecord,
        hunique record hmem heq]

/-- Unit incidence makes the numeric first-match lookup exactly the
proof-side row-port position of an edge. -/
theorem numericPortLookup_rawRows
    {edges : ℕ} (rows : List (SymPlGH.Statement.Row edges))
    (hcount : ∀ edge : Fin edges,
      (SymPlGH.Statement.sidePorts rows).count edge = 1)
    (position : SymPlGH.Bridge.RowPort rows) :
    numericPortLookup
        (SymPlGH.Bridge.edgeAt rows position).val
        (numericPortTable (rows.map
          SymPlGH.Statement.Row.toNumeric)) =
      ((SymPlGH.Bridge.edgeAt rows position).val,
        (position.1.val, position.2.val)) := by
  let edge := SymPlGH.Bridge.edgeAt rows position
  let table := numericPortTable
    (rows.map SymPlGH.Statement.Row.toNumeric)
  let expected : NumericPortRecord :=
    (edge.val, (position.1.val, position.2.val))
  have hexpected : expected ∈ table := by
    change expected ∈ numericPortTable
      (rows.map SymPlGH.Statement.Row.toNumeric)
    rw [numericPortTable_rawRows]
    apply List.mem_map.mpr
    exact ⟨position,
      SymPlGH.Bridge.mem_rowPortCandidates rows position,
      rfl⟩
  have hunique (record : NumericPortRecord)
      (hrecord : record ∈ table)
      (hlabel : record.1 = edge.val) :
      record = expected := by
    change record ∈ numericPortTable
      (rows.map SymPlGH.Statement.Row.toNumeric) at hrecord
    rw [numericPortTable_rawRows] at hrecord
    obtain ⟨other, _, hrecordEq⟩ :=
      List.mem_map.mp hrecord
    have hsameEdge :
        SymPlGH.Bridge.edgeAt rows other = edge := by
      apply Fin.ext
      exact (congrArg Prod.fst hrecordEq).trans hlabel
    have hsame : other = position :=
      (SymPlGH.Bridge.edgeAt_bijective
        rows hcount).1 hsameEdge
    calc
      record =
          ((SymPlGH.Bridge.edgeAt rows other).val,
            (other.1.val, other.2.val)) :=
        hrecordEq.symm
      _ = expected := by
        rw [hsame]
  exact numericPortLookup_eq_of_unique
    edge.val table expected hexpected rfl hunique

end SymPlGH.Problem.Matching
