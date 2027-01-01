module

public import SymPlGH.Bridge.CanonicalRestrictedActionTableCell

/-!
# Distinct canonical bounded features

The physical count-vector grid is a Cartesian power of the
duplicate-free range `0,...,n`. Appending one coordinate preserves
distinctness within each prefix block, and distinct prefixes have
disjoint blocks. Filtering by total degree and decoding preserves
that property. This supports exact ordered finite sums in the
physical action-table evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Cartesian power of a duplicate-free physical value list prints
each positional tuple exactly once. -/
theorem fixedCartesianPowerFramedList_nodup
    {α : Type} (encoding : BitEncoding α)
    (dimension : ℕ) (values : List α)
    (hvalues : values.Nodup) :
    ((fixedCartesianPowerFramedList encoding dimension).run
      values).Nodup := by
  induction dimension with
  | zero => simp
  | succ dimension ih =>
      rw [fixedCartesianPowerFramedList_run_succ]
      apply List.nodup_flatMap.mpr
      constructor
      · intro initial _
        apply hvalues.map
        intro first second heq
        simpa using (List.append_inj heq rfl).2
      · rw [List.pairwise_iff_get]
        intro i j hij
        let initial :=
          (fixedCartesianPowerFramedList encoding dimension).run values
        let first := initial.get i
        let second := initial.get j
        apply List.disjoint_left.mpr
        intro row hfirst hsecond
        obtain ⟨x, _, hfirstEq⟩ := List.mem_map.mp hfirst
        obtain ⟨y, _, hsecondEq⟩ := List.mem_map.mp hsecond
        have hfirstlen : first.length = dimension :=
          fixedCartesianPowerFramedList_tuple_length
            encoding dimension values first
            (List.get_mem initial i)
        have hsecondlen : second.length = dimension :=
          fixedCartesianPowerFramedList_tuple_length
            encoding dimension values second
            (List.get_mem initial j)
        have heq : first = second :=
          (List.append_inj (hfirstEq.trans hsecondEq.symm)
            (hfirstlen.trans hsecondlen.symm)).1
        exact hij.ne ((ih.get_inj_iff).mp heq)

/-- The full source-paid positional exponent grid has no duplicate
rows. -/
theorem fixedCountVectorGrid_nodup
    (dimension n : ℕ) :
    ((fixedCountVectorGrid dimension).run n).Nodup := by
  rw [fixedCountVectorGrid_run]
  exact fixedCartesianPowerFramedList_nodup
    natBitEncoding dimension (List.range (n + 1))
    List.nodup_range

/-- The filtered physical bounded-feature rows are distinct. -/
theorem boundedFeatureCoordinateOrderProgram_nodup
    {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) :
    ((boundedFeatureCoordinateOrderProgram (C := C)).run n).Nodup := by
  rw [boundedFeatureCoordinateOrderProgram_run]
  exact (fixedCountVectorGrid_nodup (Fintype.card C) n).filter _

/-- The typed canonical bounded-feature order also lists each
feature exactly once. -/
theorem boundedFeatureCoordinateOrder_nodup
    {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) :
    (boundedFeatureCoordinateOrder (C := C) n).Nodup := by
  apply List.Nodup.of_map (boundedExponentBinaryCoordinates n)
  rw [boundedFeatureCoordinateOrder_binaryRows]
  exact boundedFeatureCoordinateOrderProgram_nodup n

end SymPlGH.Bridge
