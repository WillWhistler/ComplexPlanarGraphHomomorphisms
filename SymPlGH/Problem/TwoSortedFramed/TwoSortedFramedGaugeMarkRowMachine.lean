module

public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceWriter
public import PlanarHom.FisherExpansionMachines
public import PlanarHom.ListIndexMachines

/-!
# Costed degree-dependent relabelling of field rows

The incidence writer supplies a row with one entry per incident edge.
This machine reads the length of that row at each vertex and applies a
supplied costed label selector to every occurrence of the original
field row. It preserves row order, repeated marks, and isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open PairProjectionMachines

abbrev TwoSortedFramedGaugeMarkRowMachine.N := BitEncoding.nat
open TwoSortedFramedGaugeMarkRowMachine
abbrev TwoSortedFramedGaugeMarkRowMachine.RowBits := N.list
abbrev TwoSortedFramedGaugeMarkRowMachine.RowsBits := RowBits.list

/-- Relabel each field occurrence according to its vertex degree, as
represented by the length of the corresponding incidence row. -/
def degreeMappedMarkRows (label : ℕ → ℕ → ℕ)
    (incidenceRows markRows : MarkRows) : MarkRows :=
  markRows.zipIdx.map fun item =>
    item.1.map (label (incidenceRows.getD item.2 []).length)

private theorem degreeMappedMarkRow_fp
    (label : ℕ → ℕ → ℕ)
    (hlabel : FP (N.prod N) N (fun p => label p.1 p.2)) :
    FP (RowsBits.prod (RowBits.prod N)) RowBits
      (fun p => p.2.1.map (label (p.1.getD p.2.2 []).length)) := by
  let incidence := fp_fst RowsBits (RowBits.prod N)
  let rowIndex := fp_snd RowsBits (RowBits.prod N)
  let index := rowIndex.comp (fp_snd RowBits N)
  let degreeRow := (incidence.pair index).comp
    (PlanarHom.FisherCodeMachines.fp_getD RowBits [])
  let degree := degreeRow.comp (ListCodecMachines.fp_length N)
  let marks := rowIndex.comp (fp_fst RowBits N)
  exact (degree.pair marks).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext N N N
      (fun p => label p.1 p.2) hlabel)

/-- A selector with a standard polynomial-time binary program gives a
standard polynomial-time program on the complete nested mark rows. -/
theorem degreeMappedMarkRows_fp
    (label : ℕ → ℕ → ℕ)
    (hlabel : FP (N.prod N) N (fun p => label p.1 p.2)) :
    FP (RowsBits.prod RowsBits) RowsBits
      (fun p => degreeMappedMarkRows label p.1 p.2) := by
  let incidence := fp_fst RowsBits RowsBits
  let marks := fp_snd RowsBits RowsBits
  let indexed := marks.comp (PlanarHom.ListIndexMachines.fp_zipIdx RowBits)
  exact (incidence.pair indexed).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext
      RowsBits (RowBits.prod N) RowBits
      (fun p => p.2.1.map (label (p.1.getD p.2.2 []).length))
      (degreeMappedMarkRow_fp label hlabel))

end SymPlGH.TwoSorted
