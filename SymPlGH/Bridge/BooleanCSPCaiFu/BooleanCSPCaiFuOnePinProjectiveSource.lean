module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinRatioTwoWideCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinOneFaceQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreeZeroRightReturn
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSingleZeroPinQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSingleOnePinQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualIndicatorDescent

/-!
# One actual pin and a named outside-affine right row

The source uses one actual pin on the right shore and an actual right
equality wire. The bounded-copy palette supplies the left equality
fan. Both distinct-value and scaled-Boolean support branches produce
an actual projective right unary with a paid one-query elimination.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport IsCFGWBinaryAffine BinaryAffineSupport)

/-- A scaled-Boolean table with affine support has constant phase and
therefore belongs to the CFGW affine class after exact field embedding. -/
theorem caiFuScaledBoolean_affineSupport_complexAffine
    (P : Presentation 2) (arity : ℕ)
    (table : (Fin arity → Fin 2) → P.K)
    (hscaled : CaiFuScaledBooleanTable table)
    (hsupport : IsBinaryAffineSupport ⟨arity, table⟩) :
    IsCFGWBinaryAffine Complex.I
      ⟨arity, fun bits => presentationComplexEmbedding P (table bits)⟩ := by
  obtain ⟨scalar, _hscalar, hrange⟩ := hscaled
  obtain ⟨rows, hexact⟩ := hsupport
  refine ⟨presentationComplexEmbedding P scalar, rows, [], ?_⟩
  intro bits
  by_cases hs : BinaryAffineSupport rows bits
  · have hnonzero : table bits ≠ 0 := (hexact bits).mpr hs
    have hvalue : table bits = scalar := (hrange bits).resolve_left hnonzero
    simp [hs, hvalue, SymPlGH.Core.fourthPhase,
      SymPlGH.Core.affineCoefficientRawExponent]
  · have hzero : table bits = 0 := by
      by_contra hnonzero
      exact hs ((hexact bits).mp hnonzero)
    simp [hs, hzero]

/-- Forget the extra ratio-two and fourth-power facts while retaining
the actual unary and its source-paid one-query elimination. -/
theorem CaiFuPhysicalRatioTwoTerminal.projective
    (P : Presentation 2)
    (terminal : CaiFuPhysicalRatioTwoTerminal P) :
    CaiFuPhysicalProjectiveTerminal P := by
  obtain ⟨unary, a, w, query, ha, hwzero, hwone,
    _hfourth, _hratio, htable, hqueries⟩ := terminal
  exact ⟨unary, a, w, query, ha, hwzero, hwone,
    htable, hqueries⟩

/-- One actual left zero pin suffices at every source arity. A
vanishing zero vacuum constructs the opposite pin; a supported zero
vacuum uses the one-face paid readout. -/
theorem caiFuBoundedCopy_actualLeftZeroPin_projectiveTerminal
    (P : Presentation 2) (arity : ℕ)
    (source : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin arity => false))
    (zero_pin : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (rightEquality : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (houtside : ¬ IsCFGWBinaryAffine Complex.I
      ⟨arity, fun bits => presentationComplexEmbedding P
        (source.sourceValue bits)⟩) :
    CaiFuPhysicalProjectiveTerminal
      (caiFuBoundedCopyPresentation P (max 4 arity)) := by
  let bound := max 4 arity
  let Q := caiFuBoundedCopyPresentation P bound
  let copyOne := caiFuBoundedCopyNamedOneAtBound P.palette.right bound
  let copyTwo := caiFuBoundedCopyNamedTwoAtBound
    P.palette.right bound (by dsimp [bound]; omega)
  by_cases hscaled : CaiFuScaledBooleanTable source.sourceValue
  · have hsupport : ¬ IsBinaryAffineSupport
        ⟨arity, source.sourceValue⟩ := by
      intro h
      exact houtside
        (caiFuScaledBoolean_affineSupport_complexAffine
          P arity source.sourceValue hscaled h)
    exact (caiFuBoundedCopy_actualZeroPin_onePinRatioTwoTerminal
      P arity source zero_pin zeroScalar hzeroScalar hzeroPin
      rightEquality hequality hscaled hsupport).projective Q
  · have hpair : DistinctNonzeroValueSupport source.sourceValue :=
      (caiFu_not_scaledBooleanTable_iff source.sourceValue).mp hscaled
    by_cases hvacuum : source.sourceValue (fun _ => 0) = 0
    · simpa only [CaiFuPhysicalProjectiveTerminal] using
        (caiFuActualSingleZeroPin_distinctValues_originalQuery
          Q zero_pin zeroScalar hzeroScalar hzeroPin
          copyOne copyTwo arity source hpair hvacuum)
    · obtain ⟨point, _hpositive, _hpoint, _hdiff,
        unary, a, query, ha, hwzero, hwone,
        htable, hqueries⟩ :=
        caiFuActualFree_distinctValues_rightUnary_originalQuery
          Q zero_pin zeroScalar hzeroScalar hzeroPin
          arity source
          (caiFuBoundedCopyReadoutGateAtEveryPoint
            P.palette.right bound arity (by dsimp [bound]; omega))
          rightEquality hequality hvacuum hpair
      exact ⟨unary, a,
        source.sourceValue point /
          source.sourceValue (fun _ => 0),
        query, ha, hwzero, hwone, htable, hqueries⟩

/-- The all-ones dual of the one-pin source theorem. -/
theorem caiFuBoundedCopy_actualLeftOnePin_projectiveTerminal
    (P : Presentation 2) (arity : ℕ)
    (source : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin arity => false))
    (onePin : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (rightEquality : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (houtside : ¬ IsCFGWBinaryAffine Complex.I
      ⟨arity, fun bits => presentationComplexEmbedding P
        (source.sourceValue bits)⟩) :
    CaiFuPhysicalProjectiveTerminal
      (caiFuBoundedCopyPresentation P (max 4 arity)) := by
  let bound := max 4 arity
  let Q := caiFuBoundedCopyPresentation P bound
  let copyOne := caiFuBoundedCopyNamedOneAtBound P.palette.right bound
  let copyTwo := caiFuBoundedCopyNamedTwoAtBound
    P.palette.right bound (by dsimp [bound]; omega)
  by_cases hscaled : CaiFuScaledBooleanTable source.sourceValue
  · have hsupport : ¬ IsBinaryAffineSupport
        ⟨arity, source.sourceValue⟩ := by
      intro h
      exact houtside
        (caiFuScaledBoolean_affineSupport_complexAffine
          P arity source.sourceValue hscaled h)
    exact (caiFuBoundedCopy_actualOnePin_onePinRatioTwoTerminal
      P arity source onePin oneScalar honeScalar honePin
      rightEquality hequality hscaled hsupport).projective Q
  · have hpair : DistinctNonzeroValueSupport source.sourceValue :=
      (caiFu_not_scaledBooleanTable_iff source.sourceValue).mp hscaled
    by_cases hvacuum : source.sourceValue (fun _ => 1) = 0
    · simpa only [CaiFuPhysicalProjectiveTerminal] using
        (caiFuActualSingleOnePin_distinctValues_originalQuery
          Q onePin oneScalar honeScalar honePin
          copyOne copyTwo arity source hpair hvacuum)
    · exact caiFuActualFree_oneFace_distinctValues_projectiveTerminal
        Q onePin oneScalar honeScalar honePin arity source
        (fun width hwidth =>
          caiFuBoundedCopyReadoutGate P.palette.right bound
            width (hwidth.trans (by dsimp [bound]; omega)))
        rightEquality hequality hvacuum hpair

end SymPlGH.Bridge
