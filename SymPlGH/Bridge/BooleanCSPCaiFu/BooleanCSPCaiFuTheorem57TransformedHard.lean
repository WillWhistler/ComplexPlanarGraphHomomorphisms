module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57ResourceHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57NormalizedQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTriggeredSignCap
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightLanguageAppend
public import SymPlGH.Statement.SignatureEncoding

/-!
# Dispatch Theorem 5.7 with a hard transformed right language

The actual crossover supplies the planar routing in alternative C.
Every added label is handled by a checked right-language inclusion
or a paid planar substitution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordOfSupport)

private theorem hadamard_right_append_hard (P : Presentation 2)
    (suffix : List (SymPlGH.Statement.Signature P.K 2))
    (hard : CheckedRawCSPStructuredTuringHard
      (Holographic.presentation P (caiFuHadamardMatrix (F := P.K)))
      (languageOfList (Holographic.palette (caiFuHadamardMatrix (F := P.K)) P.palette).right)) :
    CheckedRawCSPStructuredTuringHard
      (Holographic.presentation (P.extend [] suffix) (caiFuHadamardMatrix (F := P.K)))
      (languageOfList (Holographic.palette (caiFuHadamardMatrix (F := P.K))
        (P.palette.extend [] suffix)).right) := by
  let H := caiFuHadamardMatrix (F := P.K)
  let Q := Holographic.presentation (P.extend [] suffix) H
  let transform : SymPlGH.Statement.Signature Q.K 2 → SymPlGH.Statement.Signature Q.K 2 :=
    Holographic.rightSignature H
  let old := P.palette.right.map transform
  let extra := suffix.map transform
  have right_eq : (P.palette.right ++ suffix).map transform = old ++ extra := List.map_append
  change CheckedRawCSPStructuredTuringHard Q
    (languageOfList ((P.palette.right ++ suffix).map transform))
  exact Eq.mpr (congrArg (fun roster => CheckedRawCSPStructuredTuringHard Q (languageOfList roster)) right_eq)
    (checkedRawCSPStructuredTuringHard_rightAppend Q old extra hard)

/-- At the paid unit-vacuum four-port, give the nonplanar hardness
endpoint on the original transformed roster. All four physical
alternatives then give structured hardness on the original palette. -/
theorem caiFuTheorem57_normalizedFour_structuredHard_of_transformedCSP
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outsideMatchgate : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (m : ℕ) (nonaffine : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → nonaffine.sourceValue word = 0)
    (outsideAffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P nonaffine))
    (hard : CheckedRawCSPStructuredTuringHard
      (Holographic.presentation P (caiFuHadamardMatrix (F := P.K)))
      (languageOfList (Holographic.palette (caiFuHadamardMatrix (F := P.K)) P.palette).right)) :
    CaiFuStructuredPlanarHard P := by
  rcases caiFuTheorem57_normalizedFour_structuredHardOrCrossing P pin binary ternary
    source even vacuum outsideMatchgate m nonaffine parityClass supported outsideAffine with
    hardOriginal | ⟨crossing, scale, scaleNonzero, read⟩
  · exact hardOriginal
  · let _ : CharZero P.K := algebraRat.charZero P.K
    have crossingValue (word : Fin 4 → Fin 2) : crossing.sourceValue word =
        scale * (caiFuSparseCrossingSignature (K := P.K)).table word := by
      change crossing.sourceValue word = scale * caiFuSparseCrossTopTable 1 word
      rw [caiFuSparseCrossTopTable_one_crossing]
      exact read word
    exact caiFuHadamardAppendedPalette_originalStructuredHard_of_actualCrossing P binary ternary
      crossing scale scaleNonzero crossingValue P.signatureTableBitEncoding
      (hadamard_right_append_hard P [caiFuSparseCrossingSignature] hard)

/-- Pay the vacuum normalization of an actual even four-port and
then apply the original transformed right-language hard source. -/
theorem caiFuTheorem57_actualFour_structuredHard_of_transformedCSP
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] ≠ 0)
    (outsideMatchgate : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (m : ℕ) (nonaffine : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → nonaffine.sourceValue word = 0)
    (outsideAffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P nonaffine))
    (hard : CheckedRawCSPStructuredTuringHard
      (Holographic.presentation P (caiFuHadamardMatrix (F := P.K)))
      (languageOfList (Holographic.palette (caiFuHadamardMatrix (F := P.K)) P.palette).right)) :
    CaiFuStructuredPlanarHard P := by
  obtain ⟨table, normalizedEven, normalizedVacuum, normalizedOutside, _, ⟨pay⟩⟩ :=
    caiFuTheorem57Resources_of_actualFour P pin binary ternary source even vacuum outsideMatchgate
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨4, table⟩
  let Q := P.extend [] [sig]
  let witness := nonaffine.extend [] [sig]
  have witnessValue (word : Fin m → Fin 2) :
      witness.sourceValue word = nonaffine.sourceValue word := by
    rw [show witness = nonaffine.extend [] [sig] by rfl, PaletteFormalBoundary.extend_sourceValue]
  have witnessSupported (word : Fin m → Fin 2) (outside : booleanHammingWeight word % 2 ≠ parityClass.val) :
      witness.sourceValue word = 0 := (witnessValue word).trans (supported word outside)
  have witnessTable : caiFuComplexBoundarySignature Q witness = caiFuComplexBoundarySignature P nonaffine :=
    congrArg (fun table => (⟨m, table⟩ : SymPlGH.Statement.Signature ℂ 2))
      (funext fun word => congrArg (presentationComplexEmbedding P) (witnessValue word))
  have witnessOutside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature Q witness) := by
    rw [witnessTable]
    exact outsideAffine
  exact (caiFuTheorem57_normalizedFour_structuredHard_of_transformedCSP Q
    (pin.extendRight [sig]) (binary.extendRight [sig]) (ternary.extendRight [sig])
    (caiFuAppendedNamedRightTable P sig).boundary normalizedEven normalizedVacuum normalizedOutside
    m witness parityClass witnessSupported witnessOutside (hadamard_right_append_hard P [sig] hard)).of_finite_query pay

/-- An actual even nonmatchgate with nonzero vacuum and a parity
nonaffine witness give the four alternatives using the three named
left gates and the original transformed hard language. -/
theorem caiFuTheorem57_evenVacuum_structuredHard_of_transformedCSP
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (n : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin n => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : caiFuActualMatchgateCoefficients source ∅ ≠ 0)
    (outsideMatchgate : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (m : ℕ) (nonaffine : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → nonaffine.sourceValue word = 0)
    (outsideAffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P nonaffine))
    (hard : CheckedRawCSPStructuredTuringHard
      (Holographic.presentation P (caiFuHadamardMatrix (F := P.K)))
      (languageOfList (Holographic.palette (caiFuHadamardMatrix (F := P.K)) P.palette).right)) :
    CaiFuStructuredPlanarHard P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have arity := caiFuActualParityNonmatchgate_arity_ge_four P source (Or.inl even) outsideMatchgate
  obtain ⟨four, fourEven, fourVacuum, fourOutside⟩ :=
    caiFuActualFourNonmatchgate_of_namedEQcTwo pin binary n arity source even vacuum outsideMatchgate
  change four.sourceValue (binaryWordOfSupport ∅) ≠ 0 at fourVacuum
  rw [show binaryWordOfSupport (∅ : Finset (Fin 4)) = ![0,0,0,0] by decide] at fourVacuum
  exact caiFuTheorem57_actualFour_structuredHard_of_transformedCSP P pin binary ternary four
    fourEven fourVacuum fourOutside m nonaffine parityClass supported outsideAffine hard

end SymPlGH.Bridge
