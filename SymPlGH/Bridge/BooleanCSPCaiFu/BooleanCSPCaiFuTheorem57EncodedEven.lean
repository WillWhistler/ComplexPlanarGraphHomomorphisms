module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedHatEQcReverseHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SelectedPaid

/-!
# The even parity obstruction on the original encoded incidence

The original affine obstruction picks one actual right label and
persists under the exact Hadamard transform. Bounded parity hardness
then transfers to the original complete CSP incidence encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordOfSupport binaryOneCount_wordOfSupport)

/-- Failure of the literal affine certificate selects a named
outside-affine right table in the exact Hadamard roster. -/
theorem caiFuHadamardRightOnly_exists_literalNonaffine
    (P : Presentation 2)
    (outside : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    let Q := caiFuHadamardRightOnlyPresentation P
    ∃ label : Fin Q.palette.right.length, ¬ IsCFGWBinaryAffine Complex.I
      ((Q.palette.right.get label).map (presentationComplexEmbedding Q)) := by
  obtain ⟨label, originalBad⟩ := exists_literalComplexNonaffine_of_noCertificate P
    (languageOfList P.palette.right) outside
  let Q := caiFuHadamardRightOnlyPresentation P
  let H := caiFuHadamardMatrix (F := P.K)
  let lifted : Fin Q.palette.right.length := ⟨label.val, by
    change label.val < (P.palette.right.map (Holographic.rightSignature H)).length
    rw [List.length_map]
    exact label.isLt⟩
  have lookup : Q.palette.right.get lifted = Holographic.rightSignature H (P.palette.right.get label) := by
    change (P.palette.right.map (Holographic.rightSignature H))[label.val] = _
    rw [List.getElem_map]
    rfl
  refine ⟨lifted, ?_⟩
  rw [lookup]
  intro inside
  exact originalBad ((caiFuRightHadamard_literalComplexAffine_iff P (P.palette.right.get label)).mp inside)

/-- The original planar CSP is hard once its canonical Hadamard parity
presentation has an actual even nonmatchgate with nonzero vacuum. -/
theorem caiFuTheorem57_evenVacuum_rawIncidenceHard
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) 2).palette
      (fun _ : Fin n => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : caiFuActualMatchgateCoefficients source ∅ ≠ 0)
    (notMatchgate : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (fixedParity : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ label : Fin Q.palette.right.length, let sig := Q.palette.right.get label
        ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let B := caiFuBoundedEQcPresentation Q 2
  obtain ⟨label, outside⟩ := caiFuHadamardRightOnly_exists_literalNonaffine P notAffine
  obtain ⟨parity, supported⟩ := fixedParity label
  have hard : CaiFuStructuredPlanarHard B :=
    caiFuTheorem57_evenVacuum_structuredHard_of_namedNonaffine B
      (caiFuBoundedEQcZeroPin Q.palette.right 2)
      (caiFuBoundedEQcEvenParity Q.palette.right 2 1 (by decide))
      (caiFuBoundedEQcEvenParity Q.palette.right 2 2 (by decide))
      n source even vacuum notMatchgate label parity supported outside
  exact caiFuBoundedHatEQcHard_to_rawIncidenceHard P 2 hard

private theorem caiFuTheorem57_namedEven_rawIncidenceHard_of_lookup
    (P : Presentation 2)
    (label : Fin (caiFuHadamardRightOnlyPresentation P).palette.right.length)
    (row : SymPlGH.Statement.Signature P.K 2)
    (lookup : (caiFuHadamardRightOnlyPresentation P).palette.right.get label = row)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ 0 → row.table word = 0)
    (notMatchgate : ¬ CaiFuMatchgateIdentities (fun s => row.table (binaryWordOfSupport s)))
    (fixedParity : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ i : Fin Q.palette.right.length, let sig := Q.palette.right.get i
        ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let B := caiFuBoundedEQcPresentation Q 2
  obtain ⟨arity, table⟩ := row
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨arity, table⟩
  let source := caiFuActualRightSourceBoundary B.palette label arity
    (congrArg SymPlGH.Statement.Signature.arity lookup)
  have read : source.sourceValue = table :=
    caiFuNamedRightBoundary_value_of_lookup B label sig lookup
  have parityEven : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) := by
    intro s odd
    change source.sourceValue (binaryWordOfSupport s) = 0
    rw [read]
    apply supported
    rw [caiFuHammingWeight_eq_binaryOneCount, binaryOneCount_wordOfSupport, Nat.odd_iff.mp odd]
    decide
  have outsideOriginal : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source) := by
    have readCoefficients : caiFuActualMatchgateCoefficients source = fun s => table (binaryWordOfSupport s) :=
      funext fun s => congrFun read (binaryWordOfSupport s)
    rw [readCoefficients]
    exact notMatchgate
  by_cases zero : table (fun _ => 0) = 0
  · have width := caiFuActualParityNonmatchgate_arity_ge_four B source (Or.inl parityEven) outsideOriginal
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, arity = n + 2 := ⟨arity - 2, by omega⟩
    obtain ⟨affineLabel, badAffine⟩ := caiFuHadamardRightOnly_exists_literalNonaffine P notAffine
    obtain ⟨parity, paritySupport⟩ := fixedParity affineLabel
    exact caiFuTheorem57_namedEvenZeroVacuum_structuredHard_of_rawQuery Q n table label lookup
      supported zero notMatchgate affineLabel parity paritySupport badAffine
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P (languageOfList P.palette.right))
      (fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList P.palette.right))
      (valueBitEncoding P)
      (caiFuEQcToRawPlanarIncidenceFiniteQuery P)
      (fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize P (languageOfList P.palette.right))
  · have hzero : binaryWordOfSupport (∅ : Finset (Fin arity)) = fun _ => 0 := by
      funext i
      simp [binaryWordOfSupport]
    have vacuum : caiFuActualMatchgateCoefficients source ∅ ≠ 0 := by
      change source.sourceValue (binaryWordOfSupport (∅ : Finset (Fin arity))) ≠ 0
      rw [read, hzero]
      exact zero
    exact caiFuTheorem57_evenVacuum_rawIncidenceHard P arity source parityEven vacuum outsideOriginal
      fixedParity notAffine

/-- An original named even Hadamard table violating the ordered
matchgate equations gives the full encoded parity hardness, including
its zero-vacuum case. -/
theorem caiFuTheorem57_namedEven_rawIncidenceHard
    (P : Presentation 2)
    (label : Fin (caiFuHadamardRightOnlyPresentation P).palette.right.length)
    (supported : let row := (caiFuHadamardRightOnlyPresentation P).palette.right.get label
      ∀ word, booleanHammingWeight word % 2 ≠ 0 → row.table word = 0)
    (notMatchgate : let row := (caiFuHadamardRightOnlyPresentation P).palette.right.get label
      ¬ CaiFuMatchgateIdentities (fun s => row.table (binaryWordOfSupport s)))
    (fixedParity : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ i : Fin Q.palette.right.length, let sig := Q.palette.right.get i
        ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) :=
  caiFuTheorem57_namedEven_rawIncidenceHard_of_lookup P label _ rfl supported notMatchgate fixedParity notAffine

end SymPlGH.Bridge
