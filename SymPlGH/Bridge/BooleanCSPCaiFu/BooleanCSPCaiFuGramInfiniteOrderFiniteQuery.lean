module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramReadoutProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramExtendedResource
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Infinite-order right-EQ₂ elimination

The temporary right equality label is removed by `m+1` planar
original-palette queries for `m` labelled occurrences. The inverse
Cayley–Hamilton coordinates and homogeneous readout are all printed
by standard-TM2 programs over the original exact field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

variable (P : Presentation 2)

set_option maxHeartbeats 1000000 in
/-- Fully paid planar finite query eliminating a virtual right EQ₂
when the actual binary Gram has infinite projective order. -/
def caiFuBinaryGramInfiniteOrderEqualityQuery
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (hdet : (caiFuBinaryLeftGramMatrix P binary).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuBinaryLeftGramMatrix P binary) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    StructuredFiniteQuery
      (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (P.extend [] [caiFuRightEqualitySignature]))
      (planarHolantTarget P) where
  queries input := (caiFuBinaryGramSampleQueriesProgram P copy right).run input
  recover input answers :=
    (caiFuGramSourceReadoutProgram P (caiFuBinaryLeftGramMatrix P binary)).run
      (input, answers)
  correct := by
    intro input
    rw [caiFuBinaryGramSampleQueriesProgram_run]
    simp only [List.map_map]
    have exact := caiFuGramSourceReadoutProgram_correct P copy right binary
      htable rightFree hdet noScalar input
    change _ = holant
      (P.palette.extend [] [caiFuRightEqualitySignature]) input.val at exact
    change _ = holant
      (P.palette.extend [] [caiFuRightEqualitySignature]) input.val
    have hlist :
        (List.range (caiFuMarkedRightDiagonalDegree P.palette input.val + 1)).map
          (planarHolantTarget P ∘ fun i =>
            (caiFuBinaryGramSampleQueryProgram P copy right).run (input, i)) =
        List.ofFn (fun i : Fin
          (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
            planarHolantTarget P
              ((caiFuBinaryGramSampleQueryProgram P copy right).run
                (input, i.val))) := by
      rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    rw [hlist]
    exact exact
  queryProgram := caiFuBinaryGramSampleQueriesProgram P copy right
  recoveryProgram := (caiFuGramSourceReadoutProgram P
    (caiFuBinaryLeftGramMatrix P binary))
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The fixed-language public compiler can use the infinite-order
Gram interpolation in place of a named right-EQ₂ resource. -/
def fixedLanguageRawPlanarIncidenceFiniteQueryOfGramInfiniteOrder
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageCopyRightResource language
      (P.extend [] [caiFuRightEqualitySignature]).palette)
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (hdet : (caiFuBinaryLeftGramMatrix P binary).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuBinaryLeftGramMatrix P binary) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (signatureEncoding : (arity : ℕ) →
      BitEncoding (Signature P.K 2 arity)) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (planarHolantTarget P) := by
  let Q := P.extend [] [caiFuRightEqualitySignature]
  let cast := fixedCSPPresentationExtendForwardQueryValue P
    caiFuRightEqualitySignature language
  let printed := fixedLanguageRawPlanarIncidenceFiniteQueryWithoutMarker
    Q language resource signatureEncoding
  let removed := caiFuBinaryGramInfiniteOrderEqualityQuery
    P copy right binary htable rightFree hdet noScalar
  exact removed.comp (printed.comp cast)

end

end SymPlGH.Bridge
