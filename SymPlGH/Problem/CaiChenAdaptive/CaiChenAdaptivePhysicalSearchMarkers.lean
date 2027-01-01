module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalSearchRankActions
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Source-generated adaptive search budget

The encoded public variable markers pay for a fixed-domain
polynomial number of physical controller actions. The multiplier
uses the capacity of complete weighted-ray type rows, not the
capacity of a stateless structural-label cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptivePhysicalSearchMarkers (d : ℕ) := finBitEncoding d
abbrev Rows_caiChenAdaptivePhysicalSearchMarkers (d : ℕ) :=
  listBitEncoding (listBitEncoding (F_caiChenAdaptivePhysicalSearchMarkers d))
abbrev CaiChenAdaptivePhysicalSearchMarkers.Source (d : ℕ) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (Rows_caiChenAdaptivePhysicalSearchMarkers d)
open CaiChenAdaptivePhysicalSearchMarkers
abbrev Input_caiChenAdaptivePhysicalSearchMarkers {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)

/-- One more than the root adaptive rank, expressed as a polynomial
whose coefficients depend only on the fixed finite domain. -/
noncomputable def adaptivePhysicalSearchActionBudgetPolynomial
    (d : ℕ) : Polynomial ℕ :=
  Polynomial.C 2 +
    Polynomial.C ((2 * d + 2) * (2 ^ d + 1)) *
      (Polynomial.X + Polynomial.C 1)

/-- The search action budget polynomial at `n` is `2 + (2d + 2)` times the reserve limit at `n`. -/
theorem adaptivePhysicalSearchActionBudgetPolynomial_eval
    (d n : ℕ) :
    (adaptivePhysicalSearchActionBudgetPolynomial d).eval n =
      2 + (2 * d + 2) *
        adaptivePhysicalSearchReserveLimit d n := by
  simp [adaptivePhysicalSearchActionBudgetPolynomial,
    adaptivePhysicalSearchReserveLimit]
  ring

/-- Print the action budget from the public variable-marker list.
No numeric ray query or complete ray table enters this program. -/
noncomputable def adaptivePhysicalSearchMarkersProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :
    Program
      (Context ×
        (List Unit × List (List (Fin d))))
      (List Unit)
      (Input_caiChenAdaptivePhysicalSearchMarkers contextEncoding d)
      (listBitEncoding unitBitEncoding) := by
  let In := Input_caiChenAdaptivePhysicalSearchMarkers contextEncoding d
  let S := Source d
  let M := listBitEncoding unitBitEncoding
  let source : Program _ _ In S :=
    projectSecond contextEncoding S
  let markers : Program _ (List Unit)
      In M :=
    (projectFirst M (Rows_caiChenAdaptivePhysicalSearchMarkers d)).comp source
  let count : Program _ ℕ In
      unaryNatBitEncoding :=
    (framedListLengthUnary unitBitEncoding).comp
      markers
  exact unaryMarkers.comp
    ((fixedNaturalPolynomialEval
      (adaptivePhysicalSearchActionBudgetPolynomial d)).comp count)

/-- The search markers program lists `2 + (2 * d + 2) * r` markers, where `r` is the search reserve
    limit for the number of input markers. -/
@[simp] theorem adaptivePhysicalSearchMarkersProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (adaptivePhysicalSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows)) =
      List.replicate
        (2 + (2 * d + 2) *
          adaptivePhysicalSearchReserveLimit
            d markers.length) () := by
  simp [adaptivePhysicalSearchMarkersProgram,
    adaptivePhysicalSearchActionBudgetPolynomial_eval,
    unaryMarkers]

/-- The source-generated marker row is exactly one action longer
than the rank of an empty-registry root state. -/
theorem adaptivePhysicalSearchMarkersProgram_root_length
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    ((adaptivePhysicalSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows))).length =
      adaptivePhysicalSearchRank d markers.length
        (([physicalTypeRootFrame d],
            emptyPhysicalTypeCache d markers.length), []) + 1 := by
  rw [adaptivePhysicalSearchMarkersProgram_run,
    List.length_replicate,
    adaptivePhysicalSearchRank_root]
  omega

end SymPlGH.Problem.CaiChen
