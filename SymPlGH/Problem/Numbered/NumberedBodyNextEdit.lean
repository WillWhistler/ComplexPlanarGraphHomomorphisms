module

public import SymPlGH.Problem.Numbered.NumberedBodyGraft
public import PlanarHom.NatWordComparisonMachines
public import PlanarHom.ListCodecMachines
public import PlanarHom.ListMapMachines

/-!
# Select the next original forest graft or adjacent cap

A forest step scans the current boundary for a selected occurrence.
A cap step scans adjacent ports for both sides of a residual occurrence.
Each returns the numerical instruction for the same roster writer.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines ArithmeticCircuitPrimitives

abbrev NumberedBodyNextEdit.N := BitEncoding.nat
open NumberedBodyNextEdit
abbrev NumberedBodyNextEdit.L := N.list
abbrev NumberedBodyNextEdit.Rows := L.list
abbrev NumberedBodyNextEdit.Edit := N.prod (N.prod L)
private abbrev PortPair := N.prod N

private theorem fp_isEmpty {A : Type} (encoding : Complexity.BitEncoding A) :
    FP encoding.list BitEncoding.bool (fun xs => decide (xs = [])) :=
  ((ListCodecMachines.fp_length encoding).comp RationalCircuits.fp_nat_isZero).congr
    (fun xs => by simp)

/-- At each stage the selected forest and original rotation table
are unchanged. The current row identifies its next exposed branch. -/
def numberedNextBodyGraft (input : (List ℕ × List (List ℕ)) × List ℕ) : ℕ × (ℕ × List ℕ) :=
  let active := numberedBodyForestPorts (input.1.1,input.2)
  if active = [] then (0,0,[]) else numberedBodyGraft (input.2,input.1.2,active.headD 0)

/-- Computing the next body graft edit is in polynomial time. -/
theorem fp_numberedNextBodyGraft : FP ((L.prod Rows).prod L) Edit numberedNextBodyGraft := by
  let context := fp_fst (L.prod Rows) L
  let selected := context.comp (fp_fst L Rows)
  let rotations := context.comp (fp_snd L Rows)
  let current := fp_snd (L.prod Rows) L
  let active := (selected.pair current).comp fp_numberedBodyForestPorts
  let test := active.comp (fp_isEmpty N)
  let first := active.comp (ListDecompositionMachines.fp_headD N 0)
  let produce := (current.pair (rotations.pair first)).comp fp_numberedBodyGraft
  exact test.ite (fp_const _ Edit (0,0,[])) produce

/-- The only admitted cap starts are adjacent, matching original
sides of a named residual occurrence, with no wraparound. -/
def numberedBodyCapPorts (input : List ℕ × List ℕ) : List ℕ :=
  ((input.2.zip input.2.tail).filter (fun pair =>
    decide (pair.1 / 2 ∈ input.1) && decide (bodyDartMate pair.1 = pair.2))).map Prod.fst

/-- The body cap ports are polynomial-time computable. -/
theorem fp_numberedBodyCapPorts : FP (L.prod L) L numberedBodyCapPorts := by
  let active := fp_fst L L
  let row := fp_snd L L
  let consecutive := (row.pair (row.comp (ListDecompositionMachines.fp_tail N 0))).comp
    NatWordComparisonMachines.fp_zip
  let remaining := fp_fst L PortPair
  let ports := fp_snd L PortPair
  let first := ports.comp (fp_fst N N)
  let second := ports.comp (fp_snd N N)
  let edge := (first.pair (fp_const (L.prod PortPair) N 2)).comp
    (BinaryArithmetic.fp_division.comp (fp_fst N N))
  let isResidual := (edge.pair remaining).comp GraphComponentMachines.fp_mem
  let isMate := ((first.comp fp_bodyDartMate).pair second).comp NatListSumMachines.fp_equal
  let test := (isResidual.pair isMate).comp (fp_bool_gate (fun p => p.1 && p.2))
  let choices := (active.pair consecutive).comp (ListContextFilterMachines.fp_filterWithContext L PortPair _ test)
  exact choices.comp (ListMapMachines.fp_map PortPair N Prod.fst (fp_fst N N))

/-- Read the first available two-port cap as a numerical instruction. -/
def numberedNextBodyCap (input : List ℕ × List ℕ) : ℕ × (ℕ × List ℕ) :=
  let active := numberedBodyCapPorts input
  if active = [] then (0,0,[]) else (input.2.idxOf (active.headD 0),2,[])

/-- Computing the next body cap edit is in polynomial time. -/
theorem fp_numberedNextBodyCap : FP (L.prod L) Edit numberedNextBodyCap := by
  let row := fp_snd L L
  let active := fp_numberedBodyCapPorts
  let test := active.comp (fp_isEmpty N)
  let first := active.comp (ListDecompositionMachines.fp_headD N 0)
  let cut := (first.pair row).comp GraphComponentMachines.fp_index
  exact test.ite (fp_const _ Edit (0,0,[])) (cut.pair (fp_const _ (N.prod L) (2,[])))

end SymPlGH
