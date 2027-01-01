module

public import SymPlGH.Problem.Marked.MarkedEmptyJoinChart
public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# Read the exact occurrence graph of a rectangular product

The physical contour puts the two input intervals in reverse
order and the two output intervals in forward order. The
components keep their original edge occurrences and field words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.NativeRailPiece PlanarHom.MultiGraph

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R x y s t)

abbrev MarkedParallelOccurrenceChart.rotated := H.gadget.rotateMarkedBoundary (a := c) (b := d)
open MarkedParallelOccurrenceChart
private abbrev J := G.gadget.disjointMarkedJoin (rotated H)
abbrev MarkedParallelOccurrenceChart.A := G.gadget.emptyJoinChart (rotated H).reverseOrderedMarked

/-- The actual product is the disjoint sum of its original numbered inputs. -/
def parallelOccurrenceChart :
    FieldedOccurrenceChart (G.parallel H).gadget.input
      ((fieldedOccurrenceGraph G.gadget.input).disjointUnion (fieldedOccurrenceGraph H.gadget.input))
      (Sum.elim shoreSide shoreSide)
      (Sum.elim (leftFieldWord G.gadget.input) (leftFieldWord H.gadget.input))
      (Sum.elim (rightFieldWord G.gadget.input) (rightFieldWord H.gadget.input)) :=
  (A G H).castInput (G.parallel_input H).symm

private theorem chartRead {i : Fin ((a+c)+(b+d))} {j : Fin ((a+b)+(d+c))}
    (read : localSocketNumber ((G.parallel H).gadget.ports i) = localSocketNumber ((J G H).ports j)) :
    (G.parallelOccurrenceChart H).incidence.vertex ((G.parallel H).gadget.ports i) =
      (A G H).incidence.vertex ((J G H).ports j) :=
  (A G H).castInput_vertex (G.parallel_input H).symm _ _ read.symm

/-- The parallel occurrence chart at a left input. -/
theorem parallelOccurrenceChart_in_left (i : Fin a) :
    (G.parallelOccurrenceChart H).incidence.vertex
      ((G.parallel H).gadget.ports (Fin.castAdd (b+d) (Fin.castAdd c i).rev)) =
        .inl (G.gadget.ports (Fin.castAdd b i.rev)) :=
  (chartRead G H (G.parallel_entry_left_number H i)).trans
    (G.gadget.emptyJoinChart_port_left (rotated H).reverseOrderedMarked (Fin.castAdd b i.rev))

/-- The parallel occurrence chart sends the `i`-th output of the first operator to that output port
    of the first gadget. -/
theorem parallelOccurrenceChart_out_left (i : Fin b) :
    (G.parallelOccurrenceChart H).incidence.vertex
      ((G.parallel H).gadget.ports (Fin.natAdd (a+c) (Fin.castAdd d i))) =
        .inl (G.gadget.ports (Fin.natAdd a i)) :=
  (chartRead G H (G.parallel_exit_left_number H i)).trans
    (G.gadget.emptyJoinChart_port_left (rotated H).reverseOrderedMarked (Fin.natAdd a i))

/-- The parallel occurrence chart at a right input. -/
theorem parallelOccurrenceChart_in_right (i : Fin c) :
    (G.parallelOccurrenceChart H).incidence.vertex
      ((G.parallel H).gadget.ports (Fin.castAdd (b+d) (Fin.natAdd a i).rev)) =
        .inr (H.gadget.ports (Fin.castAdd d i.rev)) := by
  refine (chartRead G H (G.parallel_entry_right_number H i)).trans ?_
  refine (G.gadget.emptyJoinChart_port_right (rotated H).reverseOrderedMarked (Fin.natAdd d i.rev)).trans ?_
  change Sum.inr (H.gadget.ports ((finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm
    ((Fin.natAdd d i.rev).rev.rev))) = _
  rw [Fin.rev_rev,(Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd i.rev d).symm]

/-- The parallel occurrence chart sends the `i`-th output of the second operator to that output
    port of the second gadget. -/
theorem parallelOccurrenceChart_out_right (i : Fin d) :
    (G.parallelOccurrenceChart H).incidence.vertex
      ((G.parallel H).gadget.ports (Fin.natAdd (a+c) (Fin.natAdd b i))) =
        .inr (H.gadget.ports (Fin.natAdd c i)) := by
  refine (chartRead G H (G.parallel_exit_right_number H i)).trans ?_
  refine (G.gadget.emptyJoinChart_port_right (rotated H).reverseOrderedMarked (Fin.castAdd c i)).trans ?_
  change Sum.inr (H.gadget.ports ((finAddFlip : Fin (c+d) ≃ Fin (d+c)).symm
    ((Fin.castAdd c i).rev.rev))) = _
  rw [Fin.rev_rev,(Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i c).symm]

end SymPlGH.TwoSorted.MarkedRectangularOperator
