module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedDegreeDirectCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution

/-!
# Fixed-degree source through an actual binary boundary

The source incidence printer uses only bounded left equality corollas
when the source variable degrees have a fixed bound. We compose that
printer with the scaled actual binary substitution. This
route uses no right equality connector or unit marker. The source
language is the complete fixed right list after adjoining the one
binary row; an earlier source adapter selects its binary and unary
labels and certifies the degree bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Appending one right binary symbol commutes with replacing the
left palette by the fixed bounded-copy list. -/
theorem caiFuBoundedCopyPresentation_extendRight
    (P : Presentation 2) (bound : ℕ)
    (sig : Statement.Signature P.K 2) :
    caiFuBoundedCopyPresentation (P.extend [] [sig]) bound =
      (caiFuBoundedCopyPresentation P bound).extend [] [sig] := by
  dsimp [caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette,
    Presentation.extend, Palette.extend]
  simp only [List.append_nil]

/-- A degree-bounded encoded source over the original right language
plus one binary row has one costed query into the bounded-copy palette
with that binary physically substituted. -/
noncomputable def caiFuBoundedActualBinaryFiniteQuery
    (P : Presentation 2) (bound : ℕ)
    (M : Fin 2 → Fin 2 → P.K)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hactual :
      (fun ports : Fin 2 → Fin 2 =>
        scalar * M (ports 0) (ports 1)) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPresentation P bound).palette
        2 (fun _ => false)) :
    StructuredFiniteQuery
      (caiFuFixedDegreeIncidenceSourceBitEncoding
        (P.extend []
          [caiFuBinaryCoreSignature
            (fun ports : Fin 2 → Fin 2 =>
              M (ports 0) (ports 1))]) bound)
      (planeInputBitEncoding
        (caiFuBoundedCopyPresentation P bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuFixedDegreeIncidenceSource
          (P.extend []
            [caiFuBinaryCoreSignature
              (fun ports : Fin 2 → Fin 2 =>
                M (ports 0) (ports 1))]) bound =>
        fixedLanguageRawPlanarIncidenceCSPValue
          (P.extend []
            [caiFuBinaryCoreSignature
              (fun ports : Fin 2 → Fin 2 =>
                M (ports 0) (ports 1))])
          (languageOfList
            (P.extend []
              [caiFuBinaryCoreSignature
                (fun ports : Fin 2 → Fin 2 =>
                  M (ports 0) (ports 1))]).palette.right)
          input.val)
      (planarHolantTarget
        (caiFuBoundedCopyPresentation P bound)) := by
  let table : (Fin 2 → Fin 2) → P.K :=
    fun ports => M (ports 0) (ports 1)
  let sig := caiFuBinaryCoreSignature table
  let sourcePresentation := P.extend [] [sig]
  let targetPresentation := caiFuBoundedCopyPresentation P bound
  let first := caiFuFixedDegreeCopyFiniteQuery
    sourcePresentation bound
  have heq : caiFuBoundedCopyPresentation
      sourcePresentation bound =
      targetPresentation.extend [] [sig] :=
    caiFuBoundedCopyPresentation_extendRight P bound sig
  let first' : StructuredFiniteQuery
      (caiFuFixedDegreeIncidenceSourceBitEncoding
        sourcePresentation bound)
      (planeInputBitEncoding (targetPresentation.extend [] [sig]))
      (valueBitEncoding sourcePresentation)
      (valueBitEncoding (targetPresentation.extend [] [sig]))
      (fun input : CaiFuFixedDegreeIncidenceSource
          sourcePresentation bound =>
        fixedLanguageRawPlanarIncidenceCSPValue
          sourcePresentation
          (languageOfList sourcePresentation.palette.right)
          input.val)
      (planarHolantTarget (targetPresentation.extend [] [sig])) := by
    rw [← heq]
    exact first
  let second := caiFuBinaryCoreStructuredFiniteQueryOfMem
    targetPresentation table scalar hscalar hactual
  exact second.comp first'

end SymPlGH.Bridge
