module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTerminalSymmetricNonproduct
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernaryFromActual

/-!
# The actual binary terminal has a symmetric ternary form

Cai–Fu Lemma 3.3 turns a physically realized non-product binary into
a physically realized symmetric non-product ternary. The
one-symbol substitution program removes that generated ternary again.
This module applies the lemma to the binary-query result used by the
three-unary terminal split.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix
open SymPlGH.GHStatement
open SymPlGH.Reduction.Exact

/-- A binary actual-boundary table, represented as an ordered
matrix, has the same official product-type predicate in its one-table
and matrix-language encodings. -/
theorem caiFuBinaryTable_matrixLanguage_productType_iff
    (P : SymPlGH.Statement.Presentation 2)
    (binary : (Fin 2 → Fin 2) → P.K) :
    FixedLanguageProductType P (caiFuOneTableLanguage binary) ↔
      FixedLanguageProductType P
        (matrixLanguage (fun first second => binary ![first, second])) := by
  have htable :
      (fun bits : Fin 2 → Fin 2 =>
        binary ![bits 0, bits 1]) = binary := by
    funext bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext port
      fin_cases port <;> rfl
    rw [← hbits]
  have hlanguage : caiFuOneTableLanguage binary =
      matrixLanguage
        (fun first second => binary ![first, second]) := by
    calc
      caiFuOneTableLanguage binary =
          caiFuOneTableLanguage
            (fun bits : Fin 2 → Fin 2 => binary ![bits 0, bits 1]) :=
        congrArg caiFuOneTableLanguage htable.symm
      _ = matrixLanguage
          (fun first second => binary ![first, second]) := rfl
  rw [hlanguage]

/-- The binary-query branch of the three-unary orbit analysis has an
actual symmetric non-product ternary successor and a costed
one-symbol Holant substitution query back to the same palette. -/
theorem caiFuActualNonproductBinaryQuery_to_symmetricTernary
    (P : SymPlGH.Statement.Presentation 2)
    (copy : CaiFuTernaryCopyResource P.palette)
    (hbinary : CaiFuActualNonproductBinaryQuery P) :
    ∃ matrix : Fin 2 → Fin 2 → P.K,
      (caiFuBinaryTernarySignature matrix).table ∈
        actualBoundaryValues P.palette 3 (fun _ => false) ∧
      IsBinarySymmetric (caiFuBinaryTernarySignature matrix) ∧
      ¬ FixedLanguageProductType P
        (languageOfList [caiFuBinaryTernarySignature matrix]) ∧
      Nonempty (StructuredFiniteQuery
        (planeInputBitEncoding
          (P.extend [] [caiFuBinaryTernarySignature matrix]))
        (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P)
        (planarHolantTarget
          (P.extend [] [caiFuBinaryTernarySignature matrix]))
        (planarHolantTarget P)) := by
  obtain ⟨binary, hactual, hnot, _⟩ := hbinary
  let matrix : Fin 2 → Fin 2 → P.K :=
    fun first second => binary ![first, second]
  have htable :
      (fun bits : Fin 2 → Fin 2 =>
        matrix (bits 0) (bits 1)) = binary := by
    funext bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext port
      fin_cases port <;> rfl
    change binary ![bits 0, bits 1] = binary bits
    exact congrArg binary hbits.symm
  have hactualMatrix :
      (fun bits : Fin 2 → Fin 2 =>
        matrix (bits 0) (bits 1)) ∈
          actualBoundaryValues P.palette 2 (fun _ => false) := by
    simpa only [htable] using hactual
  have hnotMatrix :
      ¬ FixedLanguageProductType P (matrixLanguage matrix) := by
    intro hproduct
    apply hnot
    exact (caiFuBinaryTable_matrixLanguage_productType_iff
      P binary).mpr hproduct
  have hternary :=
    caiFuBinaryTernary_actual_nonproduct_of_binary_mem
      P matrix copy hactualMatrix hnotMatrix
  refine ⟨matrix, hternary.1,
    caiFuBinaryTernarySignature_symmetric matrix,
    hternary.2, ?_⟩
  exact ⟨caiFuBinaryTernaryStructuredFiniteQueryOfMem
    P matrix hternary.1⟩

end SymPlGH.Bridge
