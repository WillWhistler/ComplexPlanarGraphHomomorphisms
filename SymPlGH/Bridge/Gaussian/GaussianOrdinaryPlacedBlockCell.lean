module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlacedBlocksProgram
public import SymPlGH.Algorithm.Pfaffian.GaussianColorSupport

/-!
# Exact cells of a placed ordinary bordered chart

The physical compiler numbers the two modes of edge `e` by `2e` and
`2e+1`, then appends every chart's auxiliary modes. This file checks
one local block after that numeric placement. It uses the printed
record list, so the statement holds for zero coefficients and
parallel records without a generic matrix-placement assumption.

That distinct vertices occupy disjoint sets of surviving modes, and the
edge-major to vertex-major permutation sign, belong to the
complementary-principal argument.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Bridge.ClosedPortTableUniform

variable {P : Presentation 2}

/-- An injective list of numeric positions preserves every skew cell
of a local record list when the two queried modes and all record
endpoints lie in that list. This is the entrywise reason that
reordering the local modes does not change their coefficients. -/
theorem numericSkewCell_placed_of_nodup
    {K : Type} [AddCommGroup K]
    (indices : List ℕ)
    (records : List (NumericWeightedEdge K))
    (hindices : indices.Nodup)
    (hvalid : ∀ record ∈ records,
      record.1.1 < indices.length ∧
        record.1.2 < indices.length)
    (i j : Fin indices.length) :
    numericSkewCell (indices[i.val], indices[j.val])
      (records.map fun record =>
        ((indices[record.1.1]?.getD 0,
          indices[record.1.2]?.getD 0), record.2)) =
      numericSkewCell (i.val, j.val) records := by
  unfold numericSkewCell
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record hrecord
  obtain ⟨hfirst, hsecond⟩ := hvalid record hrecord
  have hifirst :
      (indices[i.val] = indices[record.1.1]) ↔
        i.val = record.1.1 := hindices.getElem_inj_iff
  have hjsecond :
      (indices[j.val] = indices[record.1.2]) ↔
        j.val = record.1.2 := hindices.getElem_inj_iff
  have hisecond :
      (indices[i.val] = indices[record.1.2]) ↔
        i.val = record.1.2 := hindices.getElem_inj_iff
  have hjfirst :
      (indices[j.val] = indices[record.1.1]) ↔
        j.val = record.1.1 := hindices.getElem_inj_iff
  dsimp only [Function.comp_apply]
  simp only [numericSkewEdgeTerm,
    List.getElem?_eq_getElem hfirst,
    List.getElem?_eq_getElem hsecond,
    Option.getD_some, hifirst, hjsecond,
    hisecond, hjfirst]

/-- A placed block has no matrix entry touching a numeric mode
outside that block's printed mode list. This is the cross-vertex
zero rule needed when the official unit-incidence theorem assigns
each surviving mode to a unique local chart. -/
theorem numericSkewCell_placed_zero_of_not_mem
    {K : Type} [AddCommGroup K]
    (indices : List ℕ)
    (records : List (NumericWeightedEdge K))
    (hvalid : ∀ record ∈ records,
      record.1.1 < indices.length ∧
        record.1.2 < indices.length)
    (row column : ℕ)
    (hrow : row ∉ indices) :
    numericSkewCell (row, column)
      (records.map fun record =>
        ((indices[record.1.1]?.getD 0,
          indices[record.1.2]?.getD 0), record.2)) = 0 := by
  apply numericSkewCell_eq_zero_of_not_support
  rintro ⟨edge, hedge, hfits⟩
  obtain ⟨record, hrecord, rfl⟩ :=
    List.mem_map.mp hedge
  obtain ⟨hfirst, hsecond⟩ :=
    hvalid record hrecord
  rcases hfits with hforward | hreverse
  · apply hrow
    have hfirstRow : row =
        indices[record.1.1]?.getD 0 := by
      simpa only [Prod.fst] using hforward.1
    rw [hfirstRow,
      List.getElem?_eq_getElem hfirst,
      Option.getD_some]
    exact List.getElem_mem hfirst
  · apply hrow
    have hsecondRow : row =
        indices[record.1.2]?.getD 0 := by
      simpa only [Prod.fst, Prod.snd] using hreverse.1
    rw [hsecondRow,
      List.getElem?_eq_getElem hsecond,
      Option.getD_some]
    exact List.getElem_mem hsecond

end SymPlGH.Bridge.Gaussian
