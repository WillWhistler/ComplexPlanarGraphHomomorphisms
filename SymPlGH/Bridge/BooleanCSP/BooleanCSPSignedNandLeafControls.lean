module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandLeafSchedule
public import SymPlGH.Bridge.MarkerLeafNumericFold

/-!
# Exact numeric controls of the signed-NAND unary-leaf surgery

The generic marker-leaf table fold reads a framed list of controls.
For the signed-NAND source, each control is literally the preceding
source port's even dart, or an isolated marker for the first port of a
new component. This identifies the full table produced by the
certified surgery with a deterministic numeric fold over source
occurrences. The final equality to the printed incidence RawCode is
still a separate rotation-table comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom.Complexity

/-- The schedule controls in physical unary-occurrence order have
exactly the source-derived attachment sites. -/
theorem caiFuSignedNandUnaryLeafSchedule_controls
    (g : MixedCode) (hg : g.Valid 1 1)
    (base : MapCode)
    (hbase : base.dartCount = 4 * g.edges.length) :
    markerLeafScheduleControls
      (caiFuSignedNandUnaryLeafSchedule g hg) base
        g.unaries.length =
      List.ofFn fun index : Fin g.unaries.length =>
        match caiFuSignedNandUnaryLeafSite g hg index with
        | none => (false, 0)
        | some site => (true, 2 * site) := by
  rw [markerLeafScheduleControls_eq_ofFn]
  congr 1
  funext index
  cases hsite : caiFuSignedNandUnaryLeafSite g hg index with
  | none =>
      rw [caiFuSignedNandUnaryLeafSchedule_isolated
        g hg base index hsite]
  | some site =>
      rw [caiFuSignedNandUnaryLeafSchedule_selected
        g hg base hbase index site hsite]

/-- The numeric rotation and pairing tables of the entire certified
unary surgery are exactly the generic physical table fold on those
explicit source controls. -/
theorem caiFuSignedNandUnaryLeafSchedule_numericFold
    (g : MixedCode) (hg : g.Valid 1 1)
    (base : MapCode)
    (hbase : base.dartCount = 4 * g.edges.length)
    (hplane : base.IsPlanar) :
    stateAfter markerLeafNumericThreadStep.run
      (markerMapNumericTables base)
      (List.ofFn fun index : Fin g.unaries.length =>
        match caiFuSignedNandUnaryLeafSite g hg index with
        | none => (false, 0)
        | some site => (true, 2 * site)) =
      markerMapNumericTables
        ((caiFuSignedNandUnaryLeafSchedule g hg).build
          g.unaries.length base) := by
  rw [← caiFuSignedNandUnaryLeafSchedule_controls g hg base hbase]
  exact markerLeafScheduleControls_numericFold_correct
    (caiFuSignedNandUnaryLeafSchedule g hg)
    base hplane g.unaries.length

end SymPlGH.Bridge
