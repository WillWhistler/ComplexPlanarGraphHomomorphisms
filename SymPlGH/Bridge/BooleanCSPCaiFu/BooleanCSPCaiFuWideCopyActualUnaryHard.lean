module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyWidenQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProjectiveUnaryBoundedHostHard

/-!
# The projective-unary hard terminal at a wider copy bound

Run the degree-four hard seed, interpret its original printed code
in the wider palette, and pay the actual unary there.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Reduction.Exact

/-- A right unary whose ratio is not a fourth root of unity makes the bounded copy problem hard. -/
theorem caiFuBoundedCopy_actualNonFourthUnary_structuredHardAtBound
    (P : Presentation 2) {bound : ℕ} (wide : 4 ≤ bound)
    (index : Fin P.palette.right.length) (arity : 2 ≤ (P.palette.right.get index).arity)
    (actual : PaletteFormalBoundary (caiFuBoundedCopyPresentation P bound).palette
      (fun _ : Fin 1 => false))
    (scalar weight : P.K) (scalarNe : scalar ≠ 0) (weightNe : weight ≠ 0)
    (escape : weight ^ 4 ≠ 1)
    (table : ∀ bit : Fin 2, actual.sourceValue ![bit] = scalar * (if bit = 0 then 1 else weight))
    (nonproduct : ¬ FixedLanguageProductType P (caiFuOneTableLanguage (P.palette.right.get index).table)) :
    CaiFuStructuredPlanarHard (caiFuBoundedCopyPresentation P bound) := by
  let B := caiFuBoundedCopyPresentation P bound
  let host := caiFuBoundedCopy_oneUnary_nonproduct_host_structuredHard P index arity weight weightNe escape nonproduct
  let widen := caiFuBoundedCopyWidenRightExtensionFiniteQuery P [caiFuProjectiveUnarySignature weight] wide
  let paid := caiFuScaledRightUnaryStructuredFiniteQuery B actual scalar weight scalarNe table
  exact host.of_finite_query (paid.comp widen)

end SymPlGH.Bridge
