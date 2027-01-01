module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbeNormalForm
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductTypePortPermutation

/-!
# Transporting Cai–Fu four-probe conditions across ternary ports

The first-port opposite-weight theorem is reused at the middle and
last physical ports by explicit port permutations. The retained
binary tables are either identical to an existing contraction or
transposed; binary product type is invariant under that transpose.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open scoped Classical

/-- A singleton Boolean language has product type exactly when its
one ordered signature has product type. -/
theorem caiFuOneTable_productType_iff_signature
    (P : Presentation 2)
    {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) :
    FixedLanguageProductType P (caiFuOneTableLanguage table) ↔
      SymPlGH.GHStatement.IsBinaryProductType
        (⟨n, table⟩ : Statement.Signature P.K 2) := by
  constructor
  · intro h
    exact h ⟨0, by change 0 < 1; decide⟩
  · intro h label
    exact h

/-- A permutation of an ordered ternary table, with old ports
mapping to their new locations. -/
def caiFuTernaryPermute
    {K : Type} [Field K]
    (permutation : Fin 3 ≃ Fin 3)
    (table : (Fin 3 → Fin 2) → K) :
    (Fin 3 → Fin 2) → K :=
  fun bits => table (fun old => bits (permutation old))

/-- Product type is preserved and reflected by any ternary port
permutation. -/
theorem caiFuTernaryPermute_productType_iff
    (P : Presentation 2)
    (permutation : Fin 3 ≃ Fin 3)
    (table : (Fin 3 → Fin 2) → P.K) :
    FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryPermute permutation table)) ↔
      FixedLanguageProductType P
        (caiFuOneTableLanguage table) := by
  rw [caiFuOneTable_productType_iff_signature,
    caiFuOneTable_productType_iff_signature]
  exact caiFuPermutedSignature_productType_iff
    (⟨3, table⟩ : Statement.Signature P.K 2) permutation

/-- Swap the first two physical ternary ports. -/
def caiFuTernarySwap01 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := by intro port; fin_cases port <;> rfl
  right_inv := by intro port; fin_cases port <;> rfl

/-- Put the old last port first, then the old first and middle. -/
def caiFuTernaryLastFirst : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by intro port; fin_cases port <;> rfl
  right_inv := by intro port; fin_cases port <;> rfl

/-- Permuting a ternary table by the swap of the first two ports exchanges its first two arguments. -/
theorem caiFuTernarySwap01_table
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K)
    (bits : Fin 3 → Fin 2) :
    caiFuTernaryPermute caiFuTernarySwap01 table bits =
      table ![bits 1, bits 0, bits 2] := by
  unfold caiFuTernaryPermute
  congr 1
  funext old
  fin_cases old <;> rfl

/-- Permuting a ternary table by the cyclic port shift reads its arguments as `bits 1, bits 2, bits
    0`. -/
theorem caiFuTernaryLastFirst_table
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K)
    (bits : Fin 3 → Fin 2) :
    caiFuTernaryPermute caiFuTernaryLastFirst table bits =
      table ![bits 1, bits 2, bits 0] := by
  unfold caiFuTernaryPermute
  congr 1
  funext old
  fin_cases old <;> rfl

/-- Transpose an ordered binary table. -/
def caiFuBinaryTranspose
    {K : Type} [Field K]
    (binary : (Fin 2 → Fin 2) → K) :
    (Fin 2 → Fin 2) → K :=
  fun bits => binary ![bits 1, bits 0]

/-- The official binary product-type criterion is symmetric under
transposition, including both diagonal-support exceptions. -/
theorem caiFuBinaryTranspose_productType
    (P : Presentation 2)
    (binary : (Fin 2 → Fin 2) → P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage binary)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuBinaryTranspose binary)) := by
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P binary).mp hproduct with hdet | hdiag | hanti
  · apply (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuBinaryTranspose binary)).2
    left
    change binary ![0, 0] * binary ![1, 1] =
      binary ![1, 0] * binary ![0, 1]
    rw [mul_comm (binary ![1, 0]) (binary ![0, 1])]
    exact hdet
  · apply (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuBinaryTranspose binary)).2
    right
    left
    exact ⟨hdiag.2, hdiag.1⟩
  · apply (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuBinaryTranspose binary)).2
    right
    right
    exact hanti

/-- Contracting the first port of the port-swapped table is contracting the middle port of the
    original table. -/
theorem caiFuTernarySwap01_firstContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuFirstUnaryContraction
        (caiFuTernaryPermute caiFuTernarySwap01 table)
        weight =
      caiFuTernaryMiddleContraction P table weight := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuFirstUnaryContraction,
    caiFuTernaryMiddleContraction,
    caiFuTernarySwap01_table]

/-- Contracting the middle port of the port-swapped table is contracting the first port of the
    original table. -/
theorem caiFuTernarySwap01_middleContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryMiddleContraction P
        (caiFuTernaryPermute caiFuTernarySwap01 table)
        weight =
      caiFuFirstUnaryContraction table weight := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuFirstUnaryContraction,
    caiFuTernaryMiddleContraction,
    caiFuTernarySwap01_table]

/-- Contracting the last port of the port-swapped table is the transpose of contracting the last
    port of the original table. -/
theorem caiFuTernarySwap01_lastContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryLastContraction P
        (caiFuTernaryPermute caiFuTernarySwap01 table)
        weight =
      caiFuBinaryTranspose
        (caiFuTernaryLastContraction P table weight) := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuTernaryLastContraction,
    caiFuBinaryTranspose,
    caiFuTernarySwap01_table]

/-- Contracting the first port of the cyclically shifted table is contracting the last port of the
    original table. -/
theorem caiFuTernaryLastFirst_firstContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuFirstUnaryContraction
        (caiFuTernaryPermute caiFuTernaryLastFirst table)
        weight =
      caiFuTernaryLastContraction P table weight := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuFirstUnaryContraction,
    caiFuTernaryLastContraction,
    caiFuTernaryLastFirst_table]

/-- Contracting the middle port of the cyclically shifted table is a transposed contraction of the
    original table. -/
theorem caiFuTernaryLastFirst_middleContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryMiddleContraction P
        (caiFuTernaryPermute caiFuTernaryLastFirst table)
        weight =
      caiFuBinaryTranspose
        (caiFuFirstUnaryContraction table weight) := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuFirstUnaryContraction,
    caiFuTernaryMiddleContraction,
    caiFuBinaryTranspose,
    caiFuTernaryLastFirst_table]

/-- Contracting the last port of the cyclically shifted table is a transposed contraction of the
    original table. -/
theorem caiFuTernaryLastFirst_lastContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryLastContraction P
        (caiFuTernaryPermute caiFuTernaryLastFirst table)
        weight =
      caiFuBinaryTranspose
        (caiFuTernaryMiddleContraction P table weight) := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuTernaryMiddleContraction,
    caiFuTernaryLastContraction,
    caiFuBinaryTranspose,
    caiFuTernaryLastFirst_table]

end SymPlGH.Bridge
