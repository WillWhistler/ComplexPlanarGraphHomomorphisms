module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardActualUnaryBoundedCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProjectiveUnaryBoundedHostHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyWidenQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedHatEQcReverseHardness

/-!
# A nonfourth right unary pays the mixed-parity hard terminal

The decoded hard host uses the original copy basis and the
projective inverse-Hadamard ratio. Its degree-four inputs widen
before the temporary unary is paid in the bounded parity palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- A right unary whose ratio is not a fourth root of unity makes the parity-structured problem
    hard. -/
theorem caiFuHadamardActualNonFourthRightUnary_parityStructuredHard
    (P : Presentation 2) (bound : ℕ) (wide : 4 ≤ bound)
    (index : Fin P.palette.right.length) (arity : 2 ≤ (P.palette.right.get index).arity)
    (nonproduct : ¬ FixedLanguageProductType P (caiFuOneTableLanguage (P.palette.right.get index).table))
    (actual : PaletteFormalBoundary (caiFuFixedParityPresentation P P.palette.right bound).palette
      (fun _ : Fin 1 => false))
    (scalar weight : P.K) (scalarNe : scalar ≠ 0) (weightNe : weight ≠ 0)
    (escape : weight ^ 4 ≠ 1)
    (table : ∀ bit : Fin 2, actual.sourceValue ![bit] = scalar * (if bit = 0 then 1 else weight)) :
    CaiFuStructuredPlanarHard (caiFuFixedParityPresentation P P.palette.right bound) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let ratio := (1 - weight) / (1 + weight)
  let row := caiFuProjectiveUnarySignature ratio
  have denominator : 1 + weight ≠ 0 := by
    intro zero
    have minusOne : weight = -1 := by linear_combination zero
    exact escape (by rw [minusOne]; norm_num)
  have h := caiFuActualRightUnary_hadamard_hardRatio scalar weight scalarNe weightNe escape
  let host := caiFuBoundedCopy_oneUnary_nonproduct_host_structuredHard P index arity ratio h.2.1 h.2.2 nonproduct
  let widen := caiFuBoundedCopyWidenRightExtensionFiniteQuery P [row] wide
  have hard : CaiFuStructuredPlanarHard ((caiFuBoundedCopyPresentation P bound).extend [] [row]) :=
    host.of_finite_query widen
  have same : (caiFuBoundedCopyPresentation P bound).extend [] [row] =
      P.withPalette (caiFuBoundedCopyPalette (P.palette.right ++ [row]) bound) :=
    caiFuFixedCopy_appendRight_eq_extend P P.palette.right bound row
  have before : CaiFuStructuredPlanarHard (P.withPalette
      (caiFuBoundedCopyPalette (P.palette.right ++ [row]) bound)) := same ▸ hard
  exact before.of_finite_query (caiFuHadamardActualUnaryToParityFiniteQuery P P.palette.right bound
    actual scalar weight scalarNe denominator table)

/-- A right unary whose ratio is not a fourth root of unity makes the raw incidence problem hard. -/
theorem caiFuHadamardActualNonFourthRightUnary_rawIncidenceHard
    (P : Presentation 2) (bound : ℕ) (wide : 4 ≤ bound)
    (index : Fin P.palette.right.length) (arity : 2 ≤ (P.palette.right.get index).arity)
    (nonproduct : ¬ FixedLanguageProductType P (caiFuOneTableLanguage (P.palette.right.get index).table))
    (actual : PaletteFormalBoundary (caiFuFixedParityPresentation P P.palette.right bound).palette
      (fun _ : Fin 1 => false))
    (scalar weight : P.K) (scalarNe : scalar ≠ 0) (weightNe : weight ≠ 0)
    (escape : weight ^ 4 ≠ 1)
    (table : ∀ bit : Fin 2, actual.sourceValue ![bit] = scalar * (if bit = 0 then 1 else weight)) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) :=
  caiFuBoundedHatEQcHard_to_rawIncidenceHard P bound
    (caiFuHadamardActualNonFourthRightUnary_parityStructuredHard P bound wide index arity nonproduct
      actual scalar weight scalarNe weightNe escape table)

end SymPlGH.Bridge
