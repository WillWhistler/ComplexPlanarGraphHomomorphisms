module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveTensorRealization
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedAffineTensor
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeRawValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardAffineField

/-!
# Cai–Fu Proposition 7.12 in the literal complex affine class

The primitive tensor proof produces signed affine data in the
presentation field. Embedding the scalar and reading the same
support and sign in ℂ then supplies the published affine witness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.Matching
open SymPlGH.Core SymPlGH.Core.CaiFu SymPlGH.Algorithm.Pfaffian
open SymPlGH.GHStatement (IsBinaryProductType IsCFGWBinaryAffine BinaryAffineSupport
  binaryAffineRowEval binaryAffineRowEval_eq_coefficientLinear binaryWordBits)
open scoped Classical Matrix BigOperators

private def supportCoefficients (n : ℕ) (row : BoolParityRow) :
    (Fin n → ZMod 2) × ZMod 2 :=
  (fun i => boolParityValue (row.1.getD i.val false), boolParityValue row.2)

private theorem supportCoefficients_holds {n : ℕ} (row : BoolParityRow)
    (width : row.1.length = n) (word : Fin n → Fin 2) :
    binaryAffineRowEval (supportCoefficients n row).1 word = (supportCoefficients n row).2 ↔
      row.Satisfied (List.ofFn fun i => decide (word i = 1)) := by
  let coefficients : Fin n → Bool := fun i => row.1.getD i.val false
  have entries : List.ofFn coefficients = row.1 := by
    apply List.ext_getElem
    · simp [width]
    · intro index inList inRow
      simp only [coefficients, List.getElem_ofFn]
      rw [List.getD_eq_getElem]
  have fdot := boolParityValue_boolDot_ofFn n coefficients (fun i => decide (word i = 1))
  rw [entries] at fdot
  rw [binaryAffineRowEval_eq_coefficientLinear]
  change (∑ i, boolParityValue (coefficients i) * binaryWordBits word i) = boolParityValue row.2 ↔ _
  have bits : (fun i => boolParityValue (decide (word i = 1))) = binaryWordBits word := by
    funext i
    simp [boolParityValue, binaryWordBits]
  change boolParityValue (boolDot row.1 (List.ofFn fun i => decide (word i = 1))) =
    (∑ i, boolParityValue (coefficients i) * (fun i => boolParityValue (decide (word i = 1))) i) at fdot
  rw [bits] at fdot
  rw [← fdot]
  exact boolParityValue_injective.eq_iff

private theorem signedAffine_embedding {K : Type} [Field K] {n : ℕ}
    (embed : K →+* ℂ) (table : (Fin n → Fin 2) → K) (data : CaiFuSignedAffineData table) :
    IsCFGWBinaryAffine Complex.I ((⟨n, table⟩ : SymPlGH.Statement.Signature K 2).map embed) := by
  let rows := data.supportRows.map (supportCoefficients n)
  have supported (word : Fin n → Fin 2) : BinaryAffineSupport rows word ↔
      ∀ row ∈ data.supportRows, row.Satisfied (List.ofFn fun i => decide (word i = 1)) := by
    constructor
    · intro h row mem
      exact (supportCoefficients_holds row (data.supportWidth row mem) word).mp
        (h _ (List.mem_map.mpr ⟨row, mem, rfl⟩))
    · intro h row mem
      obtain ⟨original, oldMem, rfl⟩ := List.mem_map.mp mem
      exact (supportCoefficients_holds original (data.supportWidth original oldMem) word).mpr (h _ oldMem)
  refine ⟨embed data.scalar, rows, affinePolynomialTerms (caiFuSignedPolynomial data.selected), ?_⟩
  intro word
  change Fin n → Fin 2 at word
  change embed (table word) = if BinaryAffineSupport rows word then _ else 0
  rw [data.exact word]
  by_cases hs : BinaryAffineSupport rows word
  · rw [ite_eq_left hs, ite_eq_left ((supported word).mp hs), map_mul, affinePolynomialTerms_rawExponent]
    change embed data.scalar * embed (caiFuSignedPhase data.selected word) =
      embed data.scalar * fourthPhase Complex.I ((caiFuSignedPolynomial data.selected).rawExponent
        (fun i => if word i = 1 then 1 else 0))
    rw [caiFuSignedPolynomial_phase Complex.I Complex.I_sq data.selected word]
    congr 1
    unfold caiFuSignedPhase
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> simp
  · rw [ite_eq_right hs, ite_eq_right (fun present => hs ((supported word).mpr present)), map_zero]

/-- A full-support scalar times a product of unary signs is literally
affine with the standard complex fourth root. -/
theorem caiFuSignedFormula_literalComplexAffine
    (P : Presentation 2) {arity : ℕ}
    (table : (Fin arity → Fin 2) → P.K)
    (negativePorts : Finset (Fin arity))
    (formula : ∀ word, table word = table (fun _ => 0) *
      (-1 : P.K) ^ ((Finset.univ.filter (fun port => word port = 1)).filter
        (fun port => port ∈ negativePorts)).card) :
    IsCFGWBinaryAffine Complex.I
      ((⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2).map (presentationComplexEmbedding P)) := by
  let selected (port : Fin arity) := decide (port ∈ negativePorts)
  let data : CaiFuSignedAffineData table := {
    supportRows := []
    supportWidth := by simp
    scalar := table (fun _ => 0)
    selected := selected
    exact := by
      intro word
      simp only [List.not_mem_nil, false_implies, implies_true, ite_true]
      rw [formula word]
      congr 1
      unfold caiFuSignedPhase
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      apply congrArg Finset.card
      ext port
      simp [selected, and_comm] }
  exact signedAffine_embedding (presentationComplexEmbedding P) table data

end SymPlGH.Bridge
