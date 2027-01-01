module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion
public import SymPlGH.Problem.Binary.BinaryProductTypeRelations

/-!
# Cai–Fu Lemma 3.3: binary to symmetric ternary product obstruction

Three copies of one ordered binary table attached to a common
degree-three CSP variable yield the sum of the cubes of its two rows.
The semantic product-type theorem below proves that this symmetric
ternary table is outside product type whenever the original binary
table is outside product type. Degenerate and generalized-equality
ternary cases are both covered, including zero entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- The symmetric ternary table of the three-copy Cai–Fu gadget. -/
noncomputable def caiFuBinaryTernarySignature
    {K : Type} [Field K]
    (matrix : Fin 2 → Fin 2 → K) : Statement.Signature K 2 :=
  binaryPowerSignature
    (fun row => matrix row 1)
    (fun row => matrix row 0)
    (fun _ => 1) 3

/-- The binary-ternary signature of a matrix is binary symmetric. -/
theorem caiFuBinaryTernarySignature_symmetric
    {K : Type} [Field K]
    (matrix : Fin 2 → Fin 2 → K) :
    IsBinarySymmetric (caiFuBinaryTernarySignature matrix) :=
  isBinarySymmetric_binaryPowerSignature _ _ _ 3

/-- The local tensor is the exact sum over the shared Boolean
variable of three ordered copies of the binary source table. -/
theorem caiFuBinaryTernarySignature_table
    {K : Type} [Field K]
    (matrix : Fin 2 → Fin 2 → K)
    (bits : Fin 3 → Fin 2) :
    (caiFuBinaryTernarySignature matrix).table bits =
      ∑ row : Fin 2,
        matrix row (bits 0) * matrix row (bits 1) *
          matrix row (bits 2) := by
  change (binaryPowerSignature
      (fun row => matrix row 1)
      (fun row => matrix row 0)
      (fun _ => 1) 3).table bits = _
  rw [binaryPowerSignature_table_tensor]
  apply Finset.sum_congr rfl
  intro row _
  have hpoint (value : Fin 2) :
      (if value = 1 then matrix row 1 else matrix row 0) =
        matrix row value := by
    fin_cases value <;> simp
  simp only [one_mul, Fin.prod_univ_three]
  rw [hpoint (bits 0), hpoint (bits 1), hpoint (bits 2)]

private theorem caiFuBinaryTernary_coordinate
    {K : Type} [Field K]
    (matrix : Fin 2 → Fin 2 → K)
    (k : ℕ) (hk : k ≤ 3) :
    binarySignatureCoordinate (caiFuBinaryTernarySignature matrix) k =
      matrix 0 1 ^ k * matrix 0 0 ^ (3 - k) +
      matrix 1 1 ^ k * matrix 1 0 ^ (3 - k) := by
  simp [binarySignatureCoordinate, caiFuBinaryTernarySignature,
    binaryPowerSignature, binaryOneCount_canonical 3 k hk,
    Fin.sum_univ_two]

/-- A symmetric ternary three-copy table in product type forces its
binary source into one of the exhaustive product-type cases. This is
the nontrivial direction of Cai–Fu Lemma 3.3. -/
theorem caiFuBinaryTernary_productType_source
    (P : Statement.Presentation 2) (matrix : Fin 2 → Fin 2 → P.K)
    (hproduct : IsBinaryProductType
      (caiFuBinaryTernarySignature matrix)) :
    BinaryProductTypeCriterion P matrix := by
  let a := matrix 0 0
  let b := matrix 0 1
  let c := matrix 1 0
  let d := matrix 1 1
  let g := caiFuBinaryTernarySignature matrix
  have h0 : binarySignatureCoordinate g 0 = a ^ 3 + c ^ 3 := by
    simpa [a, b, c, d, g] using
      caiFuBinaryTernary_coordinate matrix 0 (by omega)
  have h1 : binarySignatureCoordinate g 1 = a ^ 2 * b + c ^ 2 * d := by
    convert caiFuBinaryTernary_coordinate matrix 1 (by omega) using 1
    simp [a, b, c, d]
    ring
  have h2 : binarySignatureCoordinate g 2 = a * b ^ 2 + c * d ^ 2 := by
    convert caiFuBinaryTernary_coordinate matrix 2 (by omega) using 1
    simp [a, b, c, d]
    ring
  have h3 : binarySignatureCoordinate g 3 = b ^ 3 + d ^ 3 := by
    simpa [a, b, c, d, g] using
      caiFuBinaryTernary_coordinate matrix 3 (by omega)
  have hgArity : g.arity = 3 := rfl
  rcases symmetricProductType_normalForm g (by rw [hgArity])
      (caiFuBinaryTernarySignature_symmetric matrix) hproduct with
      ⟨x, y, htable⟩ | ⟨scalar, ratio, htable⟩
  · have hzero (k : ℕ) (hk : k ≤ 3)
        (hk0 : k ≠ 0) (hk3 : k ≠ 3) :
        binarySignatureCoordinate g k = 0 := by
      have h := congrArg
        (fun table : (Fin 3 → Fin 2) → P.K =>
          table (binaryCanonicalAssignment 3 k)) htable
      change g.table (binaryCanonicalAssignment 3 k) = 0
      change g.table (binaryCanonicalAssignment 3 k) =
        (if binaryOneCount (binaryCanonicalAssignment 3 k) = 0 then x
         else if binaryOneCount (binaryCanonicalAssignment 3 k) = 3 then y
         else 0) at h
      rw [binaryOneCount_canonical 3 k hk] at h
      simpa [hk0, hk3] using h
    have hy : a ^ 2 * b + c ^ 2 * d = 0 :=
      h1.symm.trans (hzero 1 (by omega) (by omega) (by omega))
    have hz : a * b ^ 2 + c * d ^ 2 = 0 :=
      h2.symm.trans (hzero 2 (by omega) (by omega) (by omega))
    by_cases hdet : a * d = b * c
    · left
      exact (binaryOuterProduct_iff_detZero P matrix).2 hdet
    · have hdelta : a * d - b * c ≠ 0 := sub_ne_zero.mpr hdet
      have habdelta : a * b * (a * d - b * c) = 0 := by
        calc
          _ = d * (a ^ 2 * b + c ^ 2 * d) -
              c * (a * b ^ 2 + c * d ^ 2) := by ring
          _ = 0 := by rw [hy, hz]; ring
      have hcddelta : c * d * (a * d - b * c) = 0 := by
        calc
          _ = a * (a * b ^ 2 + c * d ^ 2) -
              b * (a ^ 2 * b + c ^ 2 * d) := by ring
          _ = 0 := by rw [hy, hz]; ring
      have hab : a * b = 0 :=
        (mul_eq_zero.mp habdelta).resolve_right hdelta
      have hcd : c * d = 0 :=
        (mul_eq_zero.mp hcddelta).resolve_right hdelta
      by_cases ha : a = 0
      · have hbc : b * c ≠ 0 := by
          intro hbc
          exact hdet (by simp [ha, hbc])
        have hc : c ≠ 0 := fun hc => hbc (by simp [hc])
        have hd : d = 0 := (mul_eq_zero.mp hcd).resolve_left hc
        exact Or.inr (Or.inr ⟨ha, hd⟩)
      · have hb : b = 0 := (mul_eq_zero.mp hab).resolve_left ha
        have had : a * d ≠ 0 := by
          intro had
          exact hdet (by simp [hb, had])
        have hd : d ≠ 0 := fun hd => had (by simp [hd])
        have hc : c = 0 := (mul_eq_zero.mp hcd).resolve_right hd
        exact Or.inr (Or.inl ⟨hb, hc⟩)
  · have hcoord (k : ℕ) (hk : k ≤ 3) :
        binarySignatureCoordinate g k = scalar * ratio ^ k := by
      have h := congrArg
        (fun table : (Fin 3 → Fin 2) → P.K =>
          table (binaryCanonicalAssignment 3 k)) htable
      change g.table (binaryCanonicalAssignment 3 k) =
        scalar * ratio ^ k
      exact h.trans (congrArg (fun n => scalar * ratio ^ n)
        (binaryOneCount_canonical 3 k hk))
    have hx : a ^ 3 + c ^ 3 = scalar := by
      rw [← h0, hcoord 0 (by omega)]
      ring
    have hy : a ^ 2 * b + c ^ 2 * d = scalar * ratio := by
      rw [← h1, hcoord 1 (by omega)]
      ring
    have hz : a * b ^ 2 + c * d ^ 2 = scalar * ratio ^ 2 := by
      rw [← h2, hcoord 2 (by omega)]
    have hw : b ^ 3 + d ^ 3 = scalar * ratio ^ 3 := by
      rw [← h3, hcoord 3 (by omega)]
    by_cases hdet : a * d = b * c
    · left
      exact (binaryOuterProduct_iff_detZero P matrix).2 hdet
    · have hdelta : a * d - b * c ≠ 0 := sub_ne_zero.mpr hdet
      have hminor1 : a * c * (a * d - b * c) ^ 2 = 0 := by
        calc
          _ = (a ^ 3 + c ^ 3) * (a * b ^ 2 + c * d ^ 2) -
              (a ^ 2 * b + c ^ 2 * d) ^ 2 := by ring
          _ = 0 := by rw [hx, hy, hz]; ring
      have hminor2 : (a * d + b * c) * (a * d - b * c) ^ 2 = 0 := by
        calc
          _ = (a ^ 3 + c ^ 3) * (b ^ 3 + d ^ 3) -
              (a ^ 2 * b + c ^ 2 * d) *
                (a * b ^ 2 + c * d ^ 2) := by ring
          _ = 0 := by rw [hx, hy, hz, hw]; ring
      have hdelta2 : (a * d - b * c) ^ 2 ≠ 0 := pow_ne_zero _ hdelta
      have hac : a * c = 0 :=
        (mul_eq_zero.mp hminor1).resolve_right hdelta2
      have hsum : a * d + b * c = 0 :=
        (mul_eq_zero.mp hminor2).resolve_right hdelta2
      rcases mul_eq_zero.mp hac with ha | hc
      · have hbc : b * c ≠ 0 := by
          intro hbc
          exact hdet (by simp [ha, hbc])
        exact False.elim (hbc (by simpa [ha] using hsum))
      · have had : a * d ≠ 0 := by
          intro had
          exact hdet (by simp [hc, had])
        exact False.elim (had (by simpa [hc] using hsum))

/-- The binary-to-ternary implication uses the repository's actual
fixed-language product-type membership predicates at both arities. -/
theorem caiFuBinaryTernary_productType_language_imp
    (P : Statement.Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (hternary : FixedLanguageProductType P
      (languageOfList [caiFuBinaryTernarySignature matrix])) :
    FixedLanguageProductType P (matrixLanguage matrix) := by
  obtain ⟨scalar, unary, relations, htable⟩ :=
    hternary ⟨0, by simp [languageOfList]⟩
  have hlocal : IsBinaryProductType
      (caiFuBinaryTernarySignature matrix) := by
    refine ⟨scalar, unary, relations, ?_⟩
    intro bits
    exact htable bits
  exact (binaryProductTypeCriterion_iff P matrix).1
    (caiFuBinaryTernary_productType_source P matrix hlocal)

end SymPlGH.Bridge
