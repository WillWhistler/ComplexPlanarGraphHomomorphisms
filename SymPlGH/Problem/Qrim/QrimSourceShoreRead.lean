module

public import SymPlGH.Problem.Qrim.QrimTypedAssignments
public import SymPlGH.Problem.Qrim.QrimMixedInput
public import PlanarHom.PrescribedDomains
public import PlanarHom.ListPrefixMachines
public import PlanarHom.ListReverseMachines
public import PlanarHom.RadialPottsMachinePrimitives

/-!
# Read the original shores from the actual reserved unary suffix

The source writes exactly one intrinsic domain occurrence per
vertex in order. The costed Q-rim branch reads that literal suffix
and keeps the same mixed input code for the query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PrescribedDomains PlanarHom.RadialPotts.Numeric
open SymPlGH.Complexity.Structured
open scoped Classical

private abbrev Unary := BitEncoding.nat.prod BitEncoding.nat
abbrev Sides_qrimSourceShoreRead := BitEncoding.bool.list

/-- Keep the suffix of exactly the original unary vertex count.
Its order is the original site order, even if many ordinary marks
precede it. -/
def qrimSourceShoreRows (reserved : ℕ) (g : MixedCode) : List Bool :=
  (((g.unaries.reverse.take g.vertices).reverse).map (fun u => decide (u.2 = reserved)))

theorem qrimSourceShoreRows_withDomains {u : ℕ} (g : MixedCode) (δ : Fin g.vertices → Fin 2)
    (tag : Fin 2) :
    qrimSourceShoreRows (u+(1-tag).val) (withDomains (unaryTypes := u) g δ) =
      List.ofFn (fun v => decide (δ v = 1-tag)) := by
  unfold qrimSourceShoreRows withDomains
  rw [List.reverse_append,List.take_append_of_le_length (by simp [domainOccurrences]),
    show (domainOccurrences (unaryTypes := u) g δ).reverse.take g.vertices =
      (domainOccurrences (unaryTypes := u) g δ).reverse from
      List.take_of_length_le (by simp [domainOccurrences]),List.reverse_reverse]
  simp only [domainOccurrences,List.map_ofFn]
  apply congrArg List.ofFn
  funext v
  simp [Function.comp_apply,Fin.ext_iff]

theorem fp_qrimSourceShoreRows (reserved : ℕ) : FP MixedCode.encoding Sides_qrimSourceShoreRead (qrimSourceShoreRows reserved) := by
  let back := MixedCode.fp_unaries.comp (ListReverseMachines.fp_reverse Unary)
  let count := MixedCode.fp_vertices.comp UnaryNatConversionMachine.fp_conversion
  let tail := (back.pair count).comp (ListPrefixMachines.fp_take Unary)
  let original := tail.comp (ListReverseMachines.fp_reverse Unary)
  let same := fp_eq (fp_snd BitEncoding.nat BitEncoding.nat) (fp_const Unary BitEncoding.nat reserved)
  exact original.comp (ListMapMachines.fp_map Unary BitEncoding.bool _ same)

/-- Prepare the actual input pair of the costed Q-rim graph and
payment writers directly from one original encoded mixed code. -/
def numberedQrimSourceInputProgram (u : ℕ) (tag : Fin 2) :
    Program MixedCode (MixedCode × List Bool) MixedCode.encoding.toFinEncoding qrimMixedRowsBits :=
  ((fp_id MixedCode.encoding).pair (fp_qrimSourceShoreRows (u+(1-tag).val))).toLocalProgram
    qrimMixedRowsBits (fun _ => rfl)

theorem numberedQrimSourceInputProgram_run (u : ℕ) (tag : Fin 2) (g : MixedCode) :
    (numberedQrimSourceInputProgram u tag).run g = (g,qrimSourceShoreRows (u+(1-tag).val) g) := rfl

theorem qrimSourceShoreRows_marks {u : ℕ} (g : MixedCode) (δ : Fin g.vertices → Fin 2)
    (tag : Fin 2) :
    let w := withDomains (unaryTypes := u) g δ
    let sides := qrimSourceShoreRows (u+(1-tag).val) w
    QrimPlacedRows.HasOriginalQrimMarks (fun v : Fin w.vertices => sides.getD v.val false) tag u := by
  intro w sides v
  have eq : sides.getD v.val false = decide (δ v = 1-tag) := by
    have written : sides = List.ofFn (fun v => decide (δ v = 1-tag)) :=
      qrimSourceShoreRows_withDomains g δ tag
    have fits : v.val < (List.ofFn (fun i => decide (δ i = 1-tag))).length :=
      List.length_ofFn.symm ▸ v.isLt
    rw [written,List.getD_eq_getElem _ _ fits,List.getElem_ofFn]
    rfl
  have reads : QrimPlacedRows.qrimOldTag (fun v : Fin w.vertices => sides.getD v.val false) tag v = δ v := by
    simp only [QrimPlacedRows.qrimOldTag,eq,decide_eq_true_eq]
    generalize δ v = siteTag
    fin_cases tag <;> fin_cases siteTag <;> decide
  rw [reads]
  exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨v,rfl⟩)

end SymPlGH.TwoSorted
