module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplexAffineWitness
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageMatchgateClassBridge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuH2MChartClass
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBorderedMatchgatePivot
public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge
public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport

/-!
# The literal complex affine class on a complete right language

The semantic coefficient rows and the evaluator's Boolean support
rows describe the same equations. The phases and scalar of each
symbol pass directly to the original encoded affine evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core
open SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine BinaryAffineSupport binaryAffineRowEval
  binaryAffineRowEval_eq_coefficientLinear binaryWordBits)

private def booleanRow {n : ℕ} (row : (Fin n → ZMod 2) × ZMod 2) : BoolParityRow :=
  (List.ofFn fun i => decide (row.1 i = 1), decide (row.2 = 1))

private theorem booleanRow_satisfied {n : ℕ} (row : (Fin n → ZMod 2) × ZMod 2)
    (word : Fin n → Fin 2) :
    (booleanRow row).Satisfied (List.ofFn fun i => decide (word i = 1)) ↔
      binaryAffineRowEval row.1 word = row.2 := by
  have fieldBit : ∀ x : ZMod 2, boolParityValue (decide (x = 1)) = x := by decide
  have wordBit (i : Fin n) : boolParityValue (decide (word i = 1)) = binaryWordBits word i := by
    simp [boolParityValue, binaryWordBits]
  have dot := boolParityValue_boolDot_ofFn n (fun i => decide (row.1 i = 1)) (fun i => decide (word i = 1))
  simp only [fieldBit, wordBit] at dot
  unfold BoolParityRow.Satisfied
  change boolDot (List.ofFn fun i => decide (row.1 i = 1)) (List.ofFn fun i => decide (word i = 1)) =
    decide (row.2 = 1) ↔ _
  rw [← boolParityValue_injective.eq_iff, fieldBit, dot, binaryAffineRowEval_eq_coefficientLinear]
  rfl

private theorem booleanRows_support_iff {n : ℕ}
    (rows : List ((Fin n → ZMod 2) × ZMod 2)) (word : Fin n → Fin 2) :
    BinaryAffineSupport rows word ↔
      ∀ row ∈ rows.map booleanRow,
        row.Satisfied (List.ofFn fun i => decide (word i = 1)) := by
  constructor
  · intro supported row member
    obtain ⟨coeff, mem, rfl⟩ := List.mem_map.mp member
    exact (booleanRow_satisfied coeff word).mpr (supported coeff mem)
  · intro supported coeff member
    exact (booleanRow_satisfied coeff word).mp
      (supported (booleanRow coeff) (List.mem_map.mpr ⟨coeff, member, rfl⟩))

private def coefficientRow {n : ℕ} (row : BoolParityRow) (width : row.1.length = n) :
    (Fin n → ZMod 2) × ZMod 2 :=
  (fun port => boolParityValue (row.1.get (port.cast width.symm)), boolParityValue row.2)

private theorem booleanRow_coefficientRow {n : ℕ} (row : BoolParityRow)
    (width : row.1.length = n) : booleanRow (coefficientRow row width) = row := by
  have bit (b : Bool) : decide (boolParityValue b = 1) = b := by cases b <;> decide
  apply Prod.ext
  · change (List.ofFn fun port : Fin n => decide
        (boolParityValue (row.1.get (port.cast width.symm)) = 1)) = row.1
    simp only [bit]
    rw [← List.ofFn_congr width, List.ofFn_get]
  · exact bit row.2

/-- Coefficient-form literal complex affinity at every symbol
supplies a fixed-language evaluator certificate in the same exact
input presentation. -/
theorem fixedLanguageCaiFuComplexAffine_of_coefficientClass
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (affine : ∀ label : Fin L.signatureCount, IsCFGWBinaryAffine Complex.I
      ((fixedLanguageSymbolSignature P L label).map (presentationComplexEmbedding P))) :
    Nonempty (FixedLanguageCaiFuComplexAffineData P L) := by
  classical
  choose scalar rows terms read using affine
  let coefficients (label : Fin L.signatureCount) : List ((Fin (L.arity label) → ZMod 2) × ZMod 2) := rows label
  refine ⟨{
    supportRows := fun label => (coefficients label).map booleanRow
    supportWidth := ?_
    scalar := scalar
    phaseTerms := terms
    exact := ?_ }⟩
  · intro label row member
    obtain ⟨coeff, _, rfl⟩ := List.mem_map.mp member
    simp [booleanRow]
  · intro label word
    have supported := booleanRows_support_iff (coefficients label) word
    have rowRead := read label word
    change presentationComplexEmbedding P (L.signature label word) =
      if BinaryAffineSupport (coefficients label) word then
        scalar label * fourthPhase Complex.I (affineCoefficientRawExponent (terms label) (binaryWordBits word))
      else 0 at rowRead
    change presentationComplexEmbedding P (L.signature label word) = _
    rw [rowRead]
    by_cases accepted : BinaryAffineSupport (coefficients label) word
    · simp only [ite_eq_left accepted, ite_eq_left (supported.mp accepted)]
      rfl
    · have rejected : ¬ ∀ row ∈ (coefficients label).map booleanRow,
          row.Satisfied (List.ofFn fun i => decide (word i = 1)) := fun valid => accepted (supported.mpr valid)
      simp only [ite_eq_right accepted, ite_eq_right rejected]

/-- The checked complex-affine witness is exactly the original
coefficient-form condition on each of the ordered symbols. -/
theorem fixedLanguageCaiFuComplexAffine_iff_coefficientClass
    (P : Presentation 2) (L : WeightedLanguage P.K 2) :
    Nonempty (FixedLanguageCaiFuComplexAffineData P L) ↔
      ∀ label : Fin L.signatureCount, IsCFGWBinaryAffine Complex.I
        ((fixedLanguageSymbolSignature P L label).map (presentationComplexEmbedding P)) := by
  classical
  constructor
  · rintro ⟨data⟩ label
    let rows := (data.supportRows label).attach.map (fun row =>
      coefficientRow row.val (data.supportWidth label row.val row.property))
    have booleanRows : rows.map booleanRow = data.supportRows label := by
      simp only [rows, List.map_map, Function.comp_def, booleanRow_coefficientRow]
      simpa using (List.attach_map_val (f := id) (l := data.supportRows label))
    refine ⟨data.scalar label, rows, data.phaseTerms label, fun word => ?_⟩
    have supported := booleanRows_support_iff rows word
    rw [booleanRows] at supported
    change presentationComplexEmbedding P (L.signature label word) =
      if BinaryAffineSupport rows word then data.scalar label *
        fourthPhase Complex.I (affineCoefficientRawExponent (data.phaseTerms label) (binaryWordBits word))
      else 0
    have read := data.exact label word
    change presentationComplexEmbedding P (L.signature label word) = _ at read
    rw [read]
    by_cases accepted : BinaryAffineSupport rows word
    · rw [ite_eq_left (supported.mp accepted), ite_eq_left accepted]
      rfl
    · have rejected := mt supported.mpr accepted
      rw [ite_eq_right rejected, ite_eq_right accepted]
  · exact fixedLanguageCaiFuComplexAffine_of_coefficientClass P L

/-- Failure of the complete affine evaluator certificate supplies
a literal outside-affine symbol at one of the original labels. -/
theorem exists_literalComplexNonaffine_of_noCertificate
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (outside : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P L)) :
    ∃ label : Fin L.signatureCount, ¬ IsCFGWBinaryAffine Complex.I
      ((fixedLanguageSymbolSignature P L label).map (presentationComplexEmbedding P)) := by
  by_contra missing
  apply outside
  apply fixedLanguageCaiFuComplexAffine_of_coefficientClass
  intro label
  by_contra bad
  exact missing ⟨label, bad⟩

/-- Failure of the common Hadamard chart class selects one original
label whose transformed ordered table violates the matchgate identities. -/
theorem exists_rightHadamardNonmatchgate_of_noChart
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (outside : ¬ FixedLanguageCaiFuH2MChartClass P L) :
    ∃ label : Fin L.signatureCount,
      let Q := Holographic.presentation (caiFuCanonicalH2MPresentation P L) (caiFuHadamardMatrix (F := P.K))
      let signature := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
        (fixedLanguageSymbolSignature P L label)
      ¬ CaiFuMatchgateIdentities (caiFuMatchgateOccupiedTable Q signature) := by
  by_contra missing
  apply outside
  intro label
  apply (caiFuMatchgateChart_iff_MGI _ _).mpr
  by_contra bad
  exact missing ⟨label, bad⟩

end SymPlGH.Bridge
