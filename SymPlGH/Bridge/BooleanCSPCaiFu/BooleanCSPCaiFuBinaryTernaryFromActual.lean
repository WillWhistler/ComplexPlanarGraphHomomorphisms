module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernarySubstitution

/-!
# Cai–Fu's ternary base gadget from an actual binary boundary

The binary input may be a previously constructed planar gadget.
Three copies joined to one named left equality-three corolla yield
the exact symmetric ternary table of Lemma 3.3.  Its product-type
obstruction follows from the checked semantic binary-to-ternary
theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open scoped Classical

/-- Recover an actual binary diagram from membership in the exact
actual-boundary value set. -/
theorem caiFuBinaryActualBoundary_of_mem
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (hactual :
      (fun bits : Fin 2 → Fin 2 => matrix (bits 0) (bits 1)) ∈
        actualBoundaryValues P.palette 2
          (fun _ => false)) :
    ∃ binary : PaletteFormalBoundary P.palette
        (fun _ : Fin 2 => false),
      ∀ x y : Fin 2,
        binary.sourceValue ![x, y] = matrix x y := by
  have hrange :
      (fun bits : Fin 2 → Fin 2 =>
        matrix (bits 0) (bits 1)) ∈
      Set.range (PaletteFormalBoundary.sourceValue
        (first := P.palette)
        (colour := fun _ : Fin 2 => false)) := by
    rw [PaletteFormalBoundary.range_sourceValue]
    exact hactual
  obtain ⟨binary, hbinary⟩ := hrange
  refine ⟨binary, ?_⟩
  intro x y
  rw [hbinary]
  rfl

/-- The exact symmetric ternary table is an actual negative-shore
planar boundary whenever the binary table is an actual right
boundary and the left palette contains named `EQ₃`. -/
theorem caiFuBinaryTernary_actual_of_binary_mem
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (copy : CaiFuTernaryCopyResource P.palette)
    (hactual :
      (fun bits : Fin 2 → Fin 2 => matrix (bits 0) (bits 1)) ∈
        actualBoundaryValues P.palette 2
          (fun _ => false)) :
    (caiFuBinaryTernarySignature matrix).table ∈
      actualBoundaryValues P.palette 3
        (fun _ => false) := by
  obtain ⟨binary, hbinary⟩ :=
    caiFuBinaryActualBoundary_of_mem P matrix hactual
  let ternary := caiFuActualBinaryTernaryBoundary
    P.palette copy.boundary binary
  have htable : ternary.sourceValue =
      (caiFuBinaryTernarySignature matrix).table := by
    funext bits
    have hbits : bits = ![bits 0, bits 1, bits 2] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits]
    exact caiFuActualBinaryTernaryBoundary_table
      P.palette copy.boundary binary matrix
      copy.boundary_table hbinary
      (bits 0) (bits 1) (bits 2)
  rw [← htable]
  exact ternary.sourceValue_mem

/-- A non-product actual binary creates an actual symmetric ternary
that is still outside official fixed-language product type. -/
theorem caiFuBinaryTernary_actual_nonproduct_of_binary_mem
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (copy : CaiFuTernaryCopyResource P.palette)
    (hactual :
      (fun bits : Fin 2 → Fin 2 => matrix (bits 0) (bits 1)) ∈
        actualBoundaryValues P.palette 2
          (fun _ => false))
    (hnotProduct : ¬ FixedLanguageProductType P
      (matrixLanguage matrix)) :
    (caiFuBinaryTernarySignature matrix).table ∈
        actualBoundaryValues P.palette 3
          (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (languageOfList [caiFuBinaryTernarySignature matrix]) := by
  refine ⟨caiFuBinaryTernary_actual_of_binary_mem
    P matrix copy hactual, ?_⟩
  intro hternary
  exact hnotProduct
    (caiFuBinaryTernary_productType_language_imp
      P matrix hternary)

/-- Any actual symmetric ternary boundary gives the unique right
replacement required by the fixed-palette gadget compiler. -/
noncomputable def caiFuBinaryTernarySubstitutionFamilyOfActual
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 3 => false))
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports =
        (caiFuBinaryTernarySignature matrix).table ports) :
    FixedPaletteSubstitution P []
      [caiFuBinaryTernarySignature matrix] where
  realization := by
    intro arity label hvalid hforeign
    obtain ⟨harity, hlabel⟩ :=
      caiFuSingletonRight_foreign_unique P.palette matrix
        arity label hvalid hforeign
    subst arity
    subst label
    exact AdjoinedGadgetRealization.ofActualBoundary
      P [] [caiFuBinaryTernarySignature matrix]
      3 (true, P.palette.right.length)
      actual (by
        intro ports
        rw [htable ports]
        exact (cai_fu_ternary_right_decoder P matrix ports).symm)

/-- An actual symmetric ternary boundary removes its adjoined right
symbol with an exact one-query standard-TM2 substitution. -/
noncomputable def caiFuBinaryTernaryStructuredFiniteQueryOfActual
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (actual : PaletteFormalBoundary P.palette
      (fun _ : Fin 3 => false))
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports =
        (caiFuBinaryTernarySignature matrix).table ports) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuBinaryTernarySignature matrix]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuBinaryTernarySignature matrix]))
      (planarHolantTarget P) := by
  let family := caiFuBinaryTernarySubstitutionFamilyOfActual
    P matrix actual htable
  exact {
    toFiniteQuery := gadgetFiniteQuery P []
      [caiFuBinaryTernarySignature matrix] family
    queryProgram := gadgetFiniteQueryQueriesProgram P []
      [caiFuBinaryTernarySignature matrix] family
    recoveryProgram := gadgetFiniteQueryRecoveryProgram P []
      [caiFuBinaryTernarySignature matrix] family
    queryProgram_run := by
      intro input
      exact gadgetFiniteQueryQueriesProgram_run P []
        [caiFuBinaryTernarySignature matrix] family input
    recoveryProgram_run := by
      intro input
      exact gadgetFiniteQueryRecoveryProgram_run P []
        [caiFuBinaryTernarySignature matrix] family input }

/-- Exact actual-boundary membership is sufficient to construct the
costed ternary substitution; no named right binary row is required. -/
noncomputable def caiFuBinaryTernaryStructuredFiniteQueryOfMem
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (hactual :
      (caiFuBinaryTernarySignature matrix).table ∈
        actualBoundaryValues P.palette 3
          (fun _ => false)) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuBinaryTernarySignature matrix]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuBinaryTernarySignature matrix]))
      (planarHolantTarget P) := by
  classical
  have hrange :
      (caiFuBinaryTernarySignature matrix).table ∈
      Set.range (PaletteFormalBoundary.sourceValue
        (first := P.palette)
        (colour := fun _ : Fin 3 => false)) := by
    rw [PaletteFormalBoundary.range_sourceValue]
    exact hactual
  let actual := Classical.choose hrange
  have htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports =
        (caiFuBinaryTernarySignature matrix).table ports := by
    intro ports
    exact congrFun (Classical.choose_spec hrange) ports
  exact caiFuBinaryTernaryStructuredFiniteQueryOfActual
    P matrix actual htable

end SymPlGH.Bridge
