module

public import SymPlGH.Paper.WireSystemRealisableLaws
public import SymPlGH.Paper.Section14BoxScalars
public import SymPlGH.Paper.Section14StepsBaseVectorMapWire
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Paper.TotalPiece
public import SymPlGH.Paper.Section14StepsNumberedStrings
public import SymPlGH.Paper.Section14StepsDualParts

/-!
# Printed statements of Section 14 on the wires of the system, each as one theorem

Each theorem below states one numbered statement of the paper in full, as the conjunction, in the
order of its clauses, of the theorems that state the clauses (each in its own setting, with all its
variables bound).

* `lemma_14_20_printed`: Lemma 14.20 (base-vector forms).
* `lemma_14_32_printed`: Lemma 14.32 (numbered parts).
* `lemma_14_33_printed`: Lemma 14.33 (strings and duals of numbered parts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

/-- **Lemma 14.20 (the base-vector form)**, as printed. (a) Every realisable vector on a string is a
nonzero multiple of one base-vector form, and the zero vector is the form with the zero map;
(b) every linear combination of realisable vectors on a string is a sum of at most `dim Y`
base-vector forms; (c) for a realisable vector `ψ` whose matrices lie in a displacement wire `𝕄`
and `𝕹 = 𝕄^*`, the map `j_ψ : 𝕹 → 𝕐` is realisable, sends the base vector of `𝕹` to `ψ`, commutes
with the passages of the colour, and, when `ψ` is transparent to the other colour, with the
passages of the other colour; and the same with the sides exchanged. -/
theorem lemma_14_20_printed_core :
    -- (a)
    type_of% @SymPlGH.Paper.WireSystemRoute.realisable_baseVectorForm ∧
    type_of% @SymPlGH.Paper.WireSystemRoute.realisable_baseVectorForm_zero ∧
    -- (b)
    type_of% @SymPlGH.Paper.WireSystemRoute.exists_systemForms_of_combination ∧
    -- (c)
    type_of% @SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map ∧
    type_of% @SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map_right :=
  ⟨@SymPlGH.Paper.WireSystemRoute.realisable_baseVectorForm,
    @SymPlGH.Paper.WireSystemRoute.realisable_baseVectorForm_zero,
    @SymPlGH.Paper.WireSystemRoute.exists_systemForms_of_combination,
    @SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map,
    @SymPlGH.Paper.StepsBaseVectorMap.baseVectorForm_map_right⟩

/-- **Lemma 14.32 (numbered parts)**, as printed. With a numbering adjoined, every range of the
squares and every displacement wire is the sum of single numbered parts, one for each number (the
multiplicities of the route lines are positive in every row and every column), and each numbered
part matches the simple summands on its left bijectively with those on its right (a total piece
carries the visible classes bijectively). -/
theorem lemma_14_32_printed_core :
    type_of% @SymPlGH.Record.Direct.routeML_col ∧
    type_of% @SymPlGH.Record.Direct.routeML_row ∧
    type_of% @SymPlGH.Paper.TotalPiece.classOf_letter_eq_iff ∧
    type_of% @SymPlGH.Paper.TotalPiece.exists_letterClassEquiv :=
  ⟨@SymPlGH.Record.Direct.routeML_col, @SymPlGH.Record.Direct.routeML_row,
    @SymPlGH.Paper.TotalPiece.classOf_letter_eq_iff, @SymPlGH.Paper.TotalPiece.exists_letterClassEquiv⟩

/-- **Lemma 14.33 (Step VI: strings and duals of numbered parts)**, as printed. A string of numbered parts is
a single numbered part, with the composed matching; and the dual of a numbered part with the
matching `λ` is single, with the inverse matching. -/
theorem lemma_14_33_printed :
    type_of% @SymPlGH.Paper.StepsNumberedStrings.string_matching ∧
    type_of% @SymPlGH.Paper.StepsDualParts.dual_matching :=
  ⟨@SymPlGH.Paper.StepsNumberedStrings.string_matching, @SymPlGH.Paper.StepsDualParts.dual_matching⟩

end SymPlGH.Paper.PrintedFirstB
