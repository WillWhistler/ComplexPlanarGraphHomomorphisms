module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSupportFixedTableQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SelectedSource
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Reduction.StructuredFiniteQueryValueEncoding

/-!
# Pay the selected normalization into an exact oracle

The zero-vacuum even table constructs the double-one resource. Every
occurrence receives its fixed adjacent-sector schedule, and the
shared raw source transport pays both the physical code and the scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordOfSupport binaryOneCount_wordOfSupport)

/-- An even zero-vacuum named nonmatchgate and a named fixed-parity
affine obstruction give hardness through any paid continuation of
the complete original uniform parity source. -/
theorem caiFuTheorem57_namedEvenZeroVacuum_structuredHard_of_rawQuery
    (P : Presentation 2) (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → P.K)
    (selected : Fin P.palette.right.length)
    (lookup : P.palette.right.get selected = ⟨n + 2, table⟩)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ 0 → table word = 0)
    (zeroVacuum : table (fun _ => 0) = 0)
    (notMatchgate : ¬ CaiFuMatchgateIdentities (fun s => table (binaryWordOfSupport s)))
    (affineLabel : Fin P.palette.right.length) (parity : Fin 2)
    (affineSupport : let sig := P.palette.right.get affineLabel; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ IsCFGWBinaryAffine Complex.I
      ((P.palette.right.get affineLabel).map (presentationComplexEmbedding P)))
    {Oracle : Type} (oracleEncoding : BitEncoding Oracle) (oracleValue : Oracle → P.K)
    (answerEncoding : BitEncoding P.K)
    (tail : StructuredFiniteQuery (caiFuEQcRawSourceBitEncoding P.palette.right) oracleEncoding
      (valueBitEncoding P) answerEncoding (caiFuEQcRawValue P.palette.right) oracleValue)
    (outputSize : PolynomialOutputSize oracleEncoding answerEncoding oracleValue) :
    ∀ problem : CountingProblem,
      Nonempty (StructuredAdaptiveFiniteQuery bitstringEncoding oracleEncoding
        natBitEncoding answerEncoding problem.count oracleValue) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let B := caiFuBoundedEQcPresentation P 2
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨n + 2, table⟩
  let source := caiFuActualRightSourceBoundary B.palette selected (n + 2)
    (congrArg SymPlGH.Statement.Signature.arity lookup)
  have read : source.sourceValue = table :=
    caiFuNamedRightBoundary_value_of_lookup B selected sig lookup
  have live : ∃ word, source.sourceValue word ≠ 0 := by
    rw [read]
    by_contra! zero
    apply notMatchgate
    intro a b
    apply Finset.sum_eq_zero
    intro i _
    exact (congrArg (fun c : P.K =>
      (-1 : P.K) ^ ((symmDiff a b).filter (· < i)).card *
        table (binaryWordOfSupport (symmDiff a {i})) * c)
      (zero (binaryWordOfSupport (symmDiff b {i})))).trans (mul_zero _)
  obtain ⟨point, valueNonzero, paid⟩ :=
    caiFuOrderedAllOccurrenceFixedTablesQuery_of_evenSupport P 2 (n + 2) (by decide)
      source live (congrFun read _ |>.trans zeroVacuum)
      (fun word present => by_contra fun bad => present ((congrFun read word).trans (supported word bad)))
  let delta : SymPlGH.Statement.Signature P.K 2 :=
    caiFuScaledDoubleOneSignature (source.sourceValue point)
  let enlarged := P.extend [] [delta]
  let lift (index : Fin P.palette.right.length) : Fin enlarged.palette.right.length :=
    ⟨index.val, by
      change index.val < (P.palette.right ++ [delta]).length
      simp⟩
  have retained (index : Fin P.palette.right.length) :
      enlarged.palette.right.get (lift index) = P.palette.right.get index := by
    change (P.palette.right ++ [delta])[index.val] = P.palette.right[index.val]
    exact List.getElem_append_left index.isLt
  have named : enlarged.palette.right.get (lift selected) = sig := (retained selected).trans lookup
  have pointNonzero : table point ≠ 0 := fun zero => valueNonzero ((congrFun read point).trans zero)
  have preserved : let row := enlarged.palette.right.get (lift affineLabel); ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → row.table word = 0 := by
    rw [retained]
    exact affineSupport
  have affineBad : ¬ IsCFGWBinaryAffine Complex.I
      ((enlarged.palette.right.get (lift affineLabel)).map (presentationComplexEmbedding enlarged)) := by
    rw [retained]
    exact notAffine
  let edges := (caiFuPrefixSelectedEdges n point).map Fin.val
  have inRange (edge : ℕ) (mem : edge ∈ edges) :
      edge + 1 < (enlarged.palette.right.get (lift selected)).arity := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    rw [named]
    exact Nat.add_lt_add_right i.isLt 1
  obtain ⟨ray⟩ := paid (lift selected) edges inRange
  let D := caiFuBoundedEQcPresentation (caiFuSelectedEdgesPresentation enlarged (lift selected) edges) 2
  let raw := caiFuSelectedEdgesPlaneInputLiftQuery enlarged (lift selected) edges 2 P.palette.right ray
  let uniform := raw.changeValueEncoding (presentation_value_encoding_adapters P).toCoordinatesProgram
    (presentation_value_encoding_adapters D).toStatementProgram (fun _ => rfl) (fun _ => rfl)
  have hard := caiFuTheorem57_selectedEven_structuredHard enlarged n table (lift selected) named point
    supported pointNonzero notMatchgate (lift affineLabel) parity preserved affineBad
  intro problem
  obtain ⟨outer⟩ := hard problem
  exact ⟨outer.compOfOracleOutputSize (tail.comp uniform) [] outputSize⟩

/-- The same paid normalization for a signature at its literal ordered
arity. An even nonmatchgate supplies the necessary lower arity bound. -/
theorem caiFuTheorem57_evenZeroVacuum_structuredHard_of_rawQuery
    (P : Presentation 2) (selected : Fin P.palette.right.length)
    (signature : SymPlGH.Statement.Signature P.K 2)
    (lookup : P.palette.right.get selected = signature)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ 0 → signature.table word = 0)
    (zeroVacuum : signature.table (fun _ => 0) = 0)
    (notMatchgate : ¬ CaiFuMatchgateIdentities (fun s => signature.table (binaryWordOfSupport s)))
    (affineLabel : Fin P.palette.right.length) (parity : Fin 2)
    (affineSupport : let sig := P.palette.right.get affineLabel; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ IsCFGWBinaryAffine Complex.I
      ((P.palette.right.get affineLabel).map (presentationComplexEmbedding P)))
    {Oracle : Type} (oracleEncoding : BitEncoding Oracle) (oracleValue : Oracle → P.K)
    (answerEncoding : BitEncoding P.K)
    (tail : StructuredFiniteQuery (caiFuEQcRawSourceBitEncoding P.palette.right) oracleEncoding
      (valueBitEncoding P) answerEncoding (caiFuEQcRawValue P.palette.right) oracleValue)
    (outputSize : PolynomialOutputSize oracleEncoding answerEncoding oracleValue) :
    ∀ problem : CountingProblem,
      Nonempty (StructuredAdaptiveFiniteQuery bitstringEncoding oracleEncoding
        natBitEncoding answerEncoding problem.count oracleValue) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  rcases signature with ⟨arity, table⟩
  have width : 4 ≤ arity := by
    by_contra smaller
    apply notMatchgate
    refine caiFuMatchgateIdentities_of_smallFixedParity (n := arity)
      (fun s => table (binaryWordOfSupport s)) (by omega) 0 ?_
    intro occupied wrong
    apply supported
    rw [caiFuHammingWeight_eq_binaryOneCount, binaryOneCount_wordOfSupport]
    exact wrong
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, arity = n + 2 := ⟨arity - 2, by omega⟩
  exact caiFuTheorem57_namedEvenZeroVacuum_structuredHard_of_rawQuery P n table selected lookup
    supported zeroVacuum notMatchgate affineLabel parity affineSupport notAffine
    oracleEncoding oracleValue answerEncoding tail outputSize

end SymPlGH.Bridge
