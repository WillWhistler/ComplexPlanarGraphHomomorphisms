module

public import SymPlGH.Problem.GeneratedBodyRoster
public import Mathlib.Data.List.Basic

/-!
# Read a complete component block from the current rim

Test each printed label by comparing all of its occurrences with the
interval beginning at its first occurrence. Save the first successful
cut in the original order of the remaining row.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines ListFlattenMachines

abbrev NumberedComponentBlockScan.N := BitEncoding.nat
open NumberedComponentBlockScan
abbrev NumberedComponentBlockScan.L := N.list
abbrev NumberedComponentBlockScan.Edit := N.prod (N.prod L)

def componentOccurrences (a : ℕ) (row : List ℕ) : List ℕ :=
  row.filter (fun b => decide (a = b))

def componentInterval (a : ℕ) (row : List ℕ) : List ℕ :=
  (row.drop (row.idxOf a)).take (componentOccurrences a row).length

/-- The entries of a rim row whose component interval is the complete block, in row order. -/
def numberedComponentBlockCandidates (row : List ℕ) : List ℕ :=
  row.filter (fun a => decide (componentInterval a row = componentOccurrences a row))

/-- The numeric instruction removes every occurrence of one component
in a single contiguous cut. An empty scan keeps the row unchanged. -/
def numberedNextComponentBlock (row : List ℕ) : BodyEdit :=
  let candidates := numberedComponentBlockCandidates row
  if candidates = [] then (0,0,[]) else
    let label := candidates.headD 0
    (row.idxOf label,(componentOccurrences label row).length,[])

private theorem fp_componentOccurrences :
    FP (N.prod L) L (fun p => componentOccurrences p.1 p.2) :=
  ListContextFilterMachines.fp_filterWithContext N N _ NatListSumMachines.fp_equal

private theorem fp_componentInterval :
    FP (N.prod L) L (fun p => componentInterval p.1 p.2) := by
  let start := GraphComponentMachines.fp_index
  let row := fp_snd N L
  let remaining := (start.pair row).comp (ListDropMachines.fp_drop N 0)
  let width := fp_componentOccurrences.comp (ListCodecMachines.fp_length N)
  exact (width.pair remaining).comp (PositiveBlockProgram.fp_take N 0)

private theorem fp_numberedComponentBlockCandidates : FP L L numberedComponentBlockCandidates := by
  let swap := (fp_snd L N).pair (fp_fst L N)
  let check := swap.comp
    ((fp_componentInterval.pair fp_componentOccurrences).comp NatWordComparisonMachines.fp_equal)
  exact ((fp_id L).pair (fp_id L)).comp (ListContextFilterMachines.fp_filterWithContext L N _ check)

/-- Computing the next component block edit is in polynomial time. -/
theorem fp_numberedNextComponentBlock : FP L Edit numberedNextComponentBlock := by
  let candidates := fp_numberedComponentBlockCandidates
  have empty : FP L BitEncoding.bool (fun row => decide (numberedComponentBlockCandidates row = [])) :=
    ((candidates.comp (ListCodecMachines.fp_length N)).comp RationalCircuits.fp_nat_isZero).congr
      (fun row => by simp)
  let first := candidates.comp (ListDecompositionMachines.fp_headD N 0)
  let input := first.pair (fp_id L)
  let start := input.comp GraphComponentMachines.fp_index
  let width := (input.comp fp_componentOccurrences).comp (ListCodecMachines.fp_length N)
  exact empty.ite (fp_const L Edit (0,0,[])) (start.pair (width.pair (fp_const L L [])))

/-- The next component block edit of a row has both positions at most the row length and an empty
    insertion. -/
theorem numberedNextComponentBlock_bounds (row : List ℕ) :
    let edit := numberedNextComponentBlock row
    edit.1 ≤ row.length ∧ edit.2.1 ≤ row.length ∧ edit.2.2 = [] := by
  dsimp only [numberedNextComponentBlock]
  split
  · simp
  · exact ⟨List.idxOf_le_length,List.length_filter_le _ _,rfl⟩

end SymPlGH
