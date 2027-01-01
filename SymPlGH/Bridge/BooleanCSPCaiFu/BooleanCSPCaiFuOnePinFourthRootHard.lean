module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardPinHardTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWideCopyActualUnaryHard
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedNamedUnary
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauProjectiveTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardNonFourthHard

/-!
# The projective exit of the one-pin branch

An original unary outside the fourth roots gives the bounded
copy hard terminal directly. A nontrivial fourth root instead
supplies the Hadamard pinning resources. The resulting parity
hardness returns to the copy basis before the adjoined unary is paid.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- A projective one pin makes the copy problem hard. -/
theorem caiFuOnePinProjective_copyHard
    (P : Presentation 2) (bound : ℕ) (wide : 4 ≤ bound)
    (index : Fin P.palette.right.length) (large : 2 ≤ (P.palette.right.get index).arity)
    (nonproduct : ¬ FixedLanguageProductType P (caiFuOneTableLanguage (P.palette.right.get index).table))
    (projective : CaiFuPhysicalProjectiveTerminal (caiFuBoundedCopyPresentation P bound))
    {arity : ℕ}
    (source : PaletteFormalBoundary (caiFuFixedParityPresentation P P.palette.right bound).palette
      (fun _ : Fin arity => false))
    (outside : ¬ IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature (caiFuFixedParityPresentation P P.palette.right bound) source))
    (probe : PaletteFormalBoundary (caiFuFixedParityPresentation P P.palette.right bound).palette
      (fun _ : Fin 1 => false))
    (probeScale probeWeight : P.K) (probeNe : probeScale ≠ 0) (probeRoot : probeWeight ^ 4 = 1)
    (probeTable : ∀ bit : Fin 2, probe.sourceValue ![bit] =
      probeScale * (if bit = 0 then 1 else probeWeight)) :
    CaiFuStructuredPlanarHard (caiFuBoundedCopyPresentation P bound) := by
  obtain ⟨unary, scale, weight, paid, scaleNe, weightNe, nontrivial, read, _⟩ := projective
  by_cases root : weight ^ 4 = 1
  · let row := caiFuProjectiveUnarySignature weight
    let Q := P.extend [] [row]
    obtain ⟨label, size, bad⟩ := caiFuNamedNonproduct_after_rightExtension P [row] index large nonproduct
    obtain ⟨actual, s, w, scalarNe, ratioNe, fourth, table⟩ :=
      caiFuHadamardAppendFourthRoot_exists_nonFourthRightUnary P bound (by omega) weight root nontrivial
        source outside probe probeScale probeWeight probeNe probeRoot probeTable
    have parityHard : CaiFuStructuredPlanarHard (caiFuFixedParityPresentation Q Q.palette.right bound) :=
      caiFuHadamardActualNonFourthRightUnary_parityStructuredHard Q bound wide label size bad
        actual s w scalarNe ratioNe fourth table
    have copyHard := caiFuBoundedParityHard_to_copyHard Q bound parityHard
    have same := caiFuBoundedCopyPresentation_extendRight_eq P bound [row]
    have appended : CaiFuStructuredPlanarHard
        ((caiFuBoundedCopyPresentation P bound).extend [] [row]) := same.symm ▸ copyHard
    exact appended.of_finite_query paid
  · exact caiFuBoundedCopy_actualNonFourthUnary_structuredHardAtBound P wide index large unary
      scale weight scaleNe weightNe root read nonproduct

end SymPlGH.Bridge
