module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCappedSearch
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalCallTreeBound
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Source-built iteration markers for physical type discovery

The physical controller has a strict polynomial rank. Its root
value plus one supplies an action budget that proves empty-stack
completion directly from the checked controller transition. The
abstract call-tree bound also fits this larger budget. This
module prints the required physical unit markers from the source
variable-marker list using a fixed natural polynomial evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeSearchMarkers (d : ℕ) := finBitEncoding d
abbrev Rows_caiChenPhysicalTypeSearchMarkers (d : ℕ) :=
  listBitEncoding (listBitEncoding (F_caiChenPhysicalTypeSearchMarkers d))
abbrev CaiChenPhysicalTypeSearchMarkers.Source (d : ℕ) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (Rows_caiChenPhysicalTypeSearchMarkers d)
open CaiChenPhysicalTypeSearchMarkers
abbrev Input_caiChenPhysicalTypeSearchMarkers {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)

/-- Fixed-domain polynomial equal to the root search rank plus one.
The extra action rules out a nonempty stack at rank zero. -/
noncomputable def physicalTypeSearchActionBudgetPolynomial
    (d : ℕ) : Polynomial ℕ :=
  Polynomial.C 2 +
    Polynomial.C ((2 * d + 2) * (d + 1)) *
      (Polynomial.X + Polynomial.C 1)

/-- The budget polynomial evaluates to one more than the exact
root rank. Its coefficients are fixed with the finite domain. -/
theorem physicalTypeSearchActionBudgetPolynomial_eval
    (d n : ℕ) :
    (physicalTypeSearchActionBudgetPolynomial
      d).eval n =
      2 + (2 * d + 2) * ((n + 1) * (d + 1)) := by
  simp [physicalTypeSearchActionBudgetPolynomial]
  ring

/-- Print a sufficient number of physical unit markers directly
from the public context and its source variable-marker list. The
class-frame rows are retained as source input but do not affect the
iteration count. -/
noncomputable def physicalTypeSearchMarkersProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :
    Program
      (Context ×
        (List Unit × List (List (Fin d))))
      (List Unit)
      (Input_caiChenPhysicalTypeSearchMarkers contextEncoding d)
      (listBitEncoding unitBitEncoding) := by
  let In := Input_caiChenPhysicalTypeSearchMarkers contextEncoding d
  let S := Source d
  let M := listBitEncoding unitBitEncoding
  let source : Program _ _ In S :=
    projectSecond contextEncoding S
  let markers : Program _ (List Unit)
      In M :=
    (projectFirst M (Rows_caiChenPhysicalTypeSearchMarkers d)).comp source
  let count : Program _ ℕ In
      unaryNatBitEncoding :=
    (framedListLengthUnary unitBitEncoding).comp
      markers
  exact unaryMarkers.comp
    ((fixedNaturalPolynomialEval
      (physicalTypeSearchActionBudgetPolynomial
        d)).comp count)

/-- The type search markers program writes the search markers. -/
@[simp] theorem physicalTypeSearchMarkersProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (physicalTypeSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows)) =
      List.replicate
        (2 + (2 * d + 2) *
          ((markers.length + 1) * (d + 1))) () := by
  simp [physicalTypeSearchMarkersProgram,
    physicalTypeSearchActionBudgetPolynomial_eval,
    unaryMarkers]

end SymPlGH.Problem.CaiChen
