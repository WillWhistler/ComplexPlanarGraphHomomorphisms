module

public import SymPlGH.Problem.TwoSorted.TwoSortedEmptyFieldWriter

/-!
The program printing one mark, for a fixed field label, on each row of a two-sorted projection
bundle, and its run equation.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured

abbrev U_twoSortedProjectionBundleMarkRows := unaryNatBitEncoding
abbrev TwoSortedProjectionBundleMarkRows.N := natBitEncoding
open TwoSortedProjectionBundleMarkRows
abbrev TwoSortedProjectionBundleMarkRows.rowsBits := listBitEncoding (listBitEncoding N)

theorem singleton_rows_to_local :
    FP BitEncoding.nat.list.list (BitEncoding.ofLocal rowsBits)
      (id : MarkRows → MarkRows) := by
  let localRow := BitEncoding.ofLocal (listBitEncoding N)
  let mapRows := PlanarHom.ListMapMachines.fp_map
    BitEncoding.nat.list localRow id
      (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  have h := mapRows.comp (PlanarHom.LocalListRecode.fp_recode localRow)
  exact h.congr (by intro rows; simp)

/-- For a fixed actual field label, print one mark on each of a
source-paid unary number of private centres. -/
noncomputable def singletonMarkRowsProgram (label : ℕ) :
    Program ℕ MarkRows U_twoSortedProjectionBundleMarkRows rowsBits := by
  have hunary : FP (BitEncoding.ofLocal U_twoSortedProjectionBundleMarkRows)
      BitEncoding.unaryNat id :=
    PlanarHom.SourceUnaryRecode.fp_recode
  have hpair : FP (BitEncoding.ofLocal U_twoSortedProjectionBundleMarkRows)
      (BitEncoding.unaryNat.prod BitEncoding.nat.list)
      (fun n => (n, [label])) :=
    hunary.pair (fp_const _ _ [label])
  have hrows : FP (BitEncoding.ofLocal U_twoSortedProjectionBundleMarkRows)
      (BitEncoding.ofLocal rowsBits)
      (fun n => List.replicate n [label]) :=
    (hpair.comp
      (PlanarHom.RuntimePolynomialEvaluationMachines.fp_replicate
        BitEncoding.nat.list)).comp singleton_rows_to_local
  exact hrows.toLocalProgram rowsBits (by intro _; rfl)

/-- Running `singletonMarkRowsProgram` on `count` returns `List.replicate count [label]`. -/
@[simp] theorem singletonMarkRowsProgram_run
    (label count : ℕ) :
    (singletonMarkRowsProgram label).run count =
      List.replicate count [label] := rfl

end SymPlGH.TwoSorted
