module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseEQcFiniteQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryFinalValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalActualCopyHardness
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceResponseBound
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# From a bounded parity plane source to original planar CSP incidence

The unrestricted reverse-Hadamard incidence query already accepts every
ordered parity raw code, including nullary left rows and repeated right
ports. A bounded canonical parity plane input can be erased to precisely
that source at zero bit cost. The two checked programs compose to transfer
encoded plane hardness to the original finite-language CSP incidence source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The source presentation has only the fixed transformed right list;
its left parity rows are supplied by the canonical finite truncation. -/
noncomputable def caiFuHadamardRightOnlyPresentation
    (P : Presentation 2) : Presentation 2 :=
  P.withPalette
    ⟨[], P.palette.right.map
      (Holographic.rightSignature
        (caiFuHadamardMatrix (F := P.K)))⟩

/-- The right signatures of the Hadamard right-only presentation are the Hadamard transforms of the
    original ones. -/
@[simp] theorem caiFuHadamardRightOnlyPresentation_right
    (P : Presentation 2) :
    (caiFuHadamardRightOnlyPresentation P).palette.right =
      P.palette.right.map
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))) := rfl

/-- Erase only the fixed finite left-parity bound. The output bytes are
the original ordered physical raw code. -/
noncomputable def caiFuBoundedHatEQcPlaneRawProgram
    (P : Presentation 2) (bound : ℕ) :
    Program
      (PlaneInput (caiFuBoundedEQcPresentation
        (caiFuHadamardRightOnlyPresentation P) bound))
      (CaiFuEQcRawSource
        (P.palette.right.map
          (Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)))))
      (planeInputBitEncoding (caiFuBoundedEQcPresentation
        (caiFuHadamardRightOnlyPresentation P) bound))
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right.map
          (Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K))))) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let B := caiFuBoundedEQcPresentation Q bound
  exact (erasePlaneInputProgram B).certifyOutput (by
    intro input
    exact (caiFuBoundedEQcPlaneToRawSource Q bound input).property)

/-- The plane-to-raw program for the transformed presentation computes the corresponding raw
    source. -/
@[simp] theorem caiFuBoundedHatEQcPlaneRawProgram_run
    (P : Presentation 2) (bound : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (caiFuHadamardRightOnlyPresentation P) bound)) :
    (caiFuBoundedHatEQcPlaneRawProgram P bound).run input =
      caiFuBoundedEQcPlaneToRawSource
        (caiFuHadamardRightOnlyPresentation P) bound input := by
  apply Subtype.ext
  rfl

/-- One exact paid query from the bounded canonical parity plane source
to the original-language planar CSP incidence source. It reuses the
unbounded right-major reverse converter and its `2^leftRows` scalar. -/
noncomputable def caiFuBoundedHatEQcToRawIncidenceFiniteQuery
    (P : Presentation 2) (bound : ℕ) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuBoundedEQcPresentation
        (caiFuHadamardRightOnlyPresentation P) bound))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      (valueBitEncoding (caiFuBoundedEQcPresentation
        (caiFuHadamardRightOnlyPresentation P) bound))
      (valueBitEncoding P)
      (planarHolantTarget (caiFuBoundedEQcPresentation
        (caiFuHadamardRightOnlyPresentation P) bound))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let B := caiFuBoundedEQcPresentation Q bound
  let initial : ProgramParsimonious
      (planeInputBitEncoding B)
      (caiFuEQcRawSourceBitEncoding Q.palette.right)
      (planarHolantTarget B)
      (caiFuEQcRawValue Q.palette.right) :=
    { transformProgram := caiFuBoundedHatEQcPlaneRawProgram P bound
      correct := by
        intro input
        exact (caiFuBoundedEQcPlane_value_eq_raw Q bound input).symm }
  exact (caiFuEQcToRawPlanarIncidenceFiniteQuery P).comp
    ((ProgramRecovery.ofParsimonious (valueBitEncoding P) initial).toStructuredFiniteQuery 0)

/-- Encoded hardness of any fixed canonical parity truncation transfers
to the complete original-language planar CSP incidence source. The
polynomial final-answer bound is the exact-field CSP bound. -/
theorem caiFuBoundedHatEQcHard_to_rawIncidenceHard
    (P : Presentation 2) (bound : ℕ)
    (hard : CaiFuStructuredPlanarHard
      (caiFuBoundedEQcPresentation
        (caiFuHadamardRightOnlyPresentation P) bound)) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P
      (languageOfList P.palette.right) := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  exact ⟨outer.compOfOracleOutputSize
    (caiFuBoundedHatEQcToRawIncidenceFiniteQuery P bound) []
    (fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize
      P (languageOfList P.palette.right))⟩

end SymPlGH.Bridge
