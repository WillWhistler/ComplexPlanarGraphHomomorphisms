module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57EncodedEven
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformRightDoubleSplitPlane

/-!
# The odd matchgate obstruction on original encoded incidence

Two ordered copies of a named odd obstruction have even support and
zero vacuum. Their literal adjunction is discharged by splitting the
two consecutive source-row blocks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordOfSupport binaryOneCount_wordOfSupport)

/-- Split the two copies of the odd obstruction before returning
the complete normalized parity instances to their original CSP roster. -/
theorem caiFuTheorem57_namedOdd_rawIncidenceHard_of_split
    (P : Presentation 2)
    (label : Fin (caiFuHadamardRightOnlyPresentation P).palette.right.length)
    (supported : let row := (caiFuHadamardRightOnlyPresentation P).palette.right.get label
      ∀ word, booleanHammingWeight word % 2 ≠ 1 → row.table word = 0)
    (notMatchgate : let row := (caiFuHadamardRightOnlyPresentation P).palette.right.get label
      ¬ CaiFuMatchgateIdentities (fun s => row.table (binaryWordOfSupport s)))
    (fixedParity : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ i : Fin Q.palette.right.length, let sig := Q.palette.right.get i
        ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right)))
    (split : let Q := caiFuHadamardRightOnlyPresentation P
      let right := Q.palette.right ++ [caiFuRightDoubleSignature (Q.palette.right.get label)]
      StructuredFiniteQuery (caiFuEQcRawSourceBitEncoding right)
        (caiFuEQcRawSourceBitEncoding Q.palette.right) (valueBitEncoding Q) (valueBitEncoding Q)
        (caiFuEQcRawValue right) (caiFuEQcRawValue Q.palette.right)) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let B := caiFuBoundedEQcPresentation Q 2
  let row := Q.palette.right.get label
  let double := caiFuRightDoubleSignature row
  let source := caiFuActualRightSourceBoundary B.palette label row.arity rfl
  have read : source.sourceValue = row.table := caiFuNamedRightBoundary_value_of_lookup B label row rfl
  have originalOutside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source) := by
    have coefficients :
        caiFuActualMatchgateCoefficients source = fun s => row.table (binaryWordOfSupport s) :=
      funext fun s => congrFun read (binaryWordOfSupport s)
    rw [coefficients]
    exact notMatchgate
  have twice : (caiFuActualParityDouble source).sourceValue = double.table := by
    funext word
    rw [caiFuActualParityDouble_value, read]
    rfl
  have even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → double.table word = 0 := by
    intro word odd
    have sourceSupport (x : Fin row.arity → Fin 2) (wrong : booleanHammingWeight x % 2 ≠ (1 : Fin 2).val) :
        source.sourceValue x = 0 := (congrFun read x).trans (supported x (by simpa only [Fin.val_one] using wrong))
    exact (congrFun twice word).symm.trans (caiFuActualParityDouble_evenSupport source 1 sourceSupport word odd)
  have vacuum : double.table (fun _ => 0) = 0 := by
    have first : row.table (fun _ => 0) = 0 := supported _ (by simp [booleanHammingWeight])
    change row.table (fun _ => 0) * row.table (fun _ => 0) = 0
    rw [first, zero_mul]
  have stillOutside : ¬ CaiFuMatchgateIdentities (fun s => double.table (binaryWordOfSupport s)) := by
    intro inside
    apply caiFuActualParityDouble_outsideMatchgate source originalOutside
    have coefficients :
        caiFuActualMatchgateCoefficients (caiFuActualParityDouble source) =
          fun s => double.table (binaryWordOfSupport s) :=
      funext fun s => congrFun twice (binaryWordOfSupport s)
    rw [coefficients]
    exact inside
  let extended := Q.extend [] [double]
  let selected : Fin extended.palette.right.length := ⟨Q.palette.right.length, by
    change Q.palette.right.length < (Q.palette.right ++ [double]).length
    simp⟩
  have selectedRead : extended.palette.right.get selected = double := by
    change (Q.palette.right ++ [double])[Q.palette.right.length] = double
    simp [List.getElem_append_right]
  obtain ⟨affineLabel, affineOutside⟩ := caiFuHadamardRightOnly_exists_literalNonaffine P notAffine
  obtain ⟨parity, paritySupport⟩ := fixedParity affineLabel
  have affineBound : affineLabel.val < Q.palette.right.length := affineLabel.isLt
  have liftedBound : affineLabel.val < (Q.palette.right ++ [double]).length := by
    simp only [List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_lt affineBound
  let lift : Fin extended.palette.right.length := ⟨affineLabel.val, liftedBound⟩
  have kept : extended.palette.right.get lift = Q.palette.right.get affineLabel := by
    change (Q.palette.right ++ [double])[affineLabel.val]'liftedBound =
      Q.palette.right[affineLabel.val]'affineBound
    exact List.getElem_append_left affineBound
  have keepSupport : let sig := extended.palette.right.get lift; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0 := by
    rw [kept]
    exact paritySupport
  have keepOutside : ¬ IsCFGWBinaryAffine Complex.I
      ((extended.palette.right.get lift).map (presentationComplexEmbedding extended)) := by
    rw [kept]
    exact affineOutside
  exact caiFuTheorem57_evenZeroVacuum_structuredHard_of_rawQuery extended selected double selectedRead
    even vacuum stillOutside lift parity keepSupport keepOutside
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P (languageOfList P.palette.right))
    (fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList P.palette.right))
    (valueBitEncoding P)
    ((caiFuEQcToRawPlanarIncidenceFiniteQuery P).comp split)
    (fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize P (languageOfList P.palette.right))

/-- Failure of the fixed Hadamard matchgate class appears at an
original ordered right label in the exact transformed roster. -/
theorem caiFuHadamardRightOnly_exists_nonmatchgate
    (P : Presentation 2)
    (outside : ¬ FixedLanguageCaiFuH2MChartClass P (languageOfList P.palette.right)) :
    let Q := caiFuHadamardRightOnlyPresentation P
    ∃ label : Fin Q.palette.right.length,
      let row := Q.palette.right.get label
      ¬ CaiFuMatchgateIdentities (fun s => row.table (binaryWordOfSupport s)) := by
  obtain ⟨label, bad⟩ := exists_rightHadamardNonmatchgate_of_noChart P (languageOfList P.palette.right) outside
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
  change ¬ CaiFuMatchgateIdentities (caiFuMatchgateOccupiedTable Q (Q.palette.right.get lifted))
  rw [lookup]
  exact bad

/-- With the paid consecutive-block split, every fixed-parity
no-chart roster outside the literal affine class is hard on the
original encoded incidence problem. -/
theorem caiFuTheorem57_namedParity_rawIncidenceHard_of_splits
    (P : Presentation 2)
    (fixedParity : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ i : Fin Q.palette.right.length, let sig := Q.palette.right.get i
        ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notMatchgate : ¬ FixedLanguageCaiFuH2MChartClass P (languageOfList P.palette.right))
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right)))
    (splits : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ label : Fin Q.palette.right.length, 0 < (Q.palette.right.get label).arity →
        let right := Q.palette.right ++ [caiFuRightDoubleSignature (Q.palette.right.get label)]
        Nonempty (StructuredFiniteQuery (caiFuEQcRawSourceBitEncoding right)
          (caiFuEQcRawSourceBitEncoding Q.palette.right) (valueBitEncoding Q) (valueBitEncoding Q)
          (caiFuEQcRawValue right) (caiFuEQcRawValue Q.palette.right))) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let _ : CharZero Q.K := algebraRat.charZero Q.K
  obtain ⟨label, outside⟩ := caiFuHadamardRightOnly_exists_nonmatchgate P notMatchgate
  obtain ⟨parity, supported⟩ := fixedParity label
  rcases show parity = 0 ∨ parity = 1 by omega with zero | one
  · exact caiFuTheorem57_namedEven_rawIncidenceHard P label
      (fun word wrong => supported word (by simpa only [zero, Fin.val_zero] using wrong))
      outside fixedParity notAffine
  · let row := Q.palette.right.get label
    have width : 0 < row.arity := by
      by_contra! empty
      apply outside
      apply caiFuMatchgateIdentities_of_smallFixedParity (n := row.arity)
        (fun s => row.table (binaryWordOfSupport s)) (by omega) 1
      intro occupied wrong
      apply supported
      rw [caiFuHammingWeight_eq_binaryOneCount, binaryOneCount_wordOfSupport, one]
      exact wrong
    obtain ⟨split⟩ := splits label width
    exact caiFuTheorem57_namedOdd_rawIncidenceHard_of_split P label
      (fun word wrong => supported word (by simpa only [one, Fin.val_one] using wrong))
      outside fixedParity notAffine split

/-- Every fixed-parity Cai–Fu obstruction is hard on its exact
original encoded incidence problem, with the odd split paid by its
unconditional planar compiler. -/
theorem caiFuTheorem57_namedParity_rawIncidenceHard
    (P : Presentation 2)
    (fixedParity : let Q := caiFuHadamardRightOnlyPresentation P
      ∀ i : Fin Q.palette.right.length, let sig := Q.palette.right.get i
        ∃ parity : Fin 2, ∀ word, booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notMatchgate : ¬ FixedLanguageCaiFuH2MChartClass P (languageOfList P.palette.right))
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) := by
  apply caiFuTheorem57_namedParity_rawIncidenceHard_of_splits P fixedParity notMatchgate notAffine
  dsimp only
  intro label _
  let Q := caiFuHadamardRightOnlyPresentation P
  let split := caiFuRightDoubleUnconditionalStructuredFiniteQuery Q label
  let code := presentation_value_encoding_adapters Q
  exact ⟨split.changeValueEncoding code.toCoordinatesProgram code.toStatementProgram
    (fun _ => rfl) (fun _ => rfl)⟩

end SymPlGH.Bridge
