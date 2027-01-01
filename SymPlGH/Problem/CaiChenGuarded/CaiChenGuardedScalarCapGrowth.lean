module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarUnaryCapProgram
public import SymPlGH.Complexity.PolynomialGrowthAlgebra

/-!
# Polynomial growth of the guarded scalar state cap

Every coefficient is fixed by the presentation, finite language,
and domain. The source word length is the only variable.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

private theorem sourceLength_poly :
    PolynomiallyBoundedBy (fun n : ℕ => n)
      (fun n : ℕ => n) :=
  polynomiallyBoundedBy_refl _

/-- The field source bit budget is polynomially bounded. -/
theorem originalMarginalFieldSourceBitBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomiallyBoundedBy
      (fun n : ℕ =>
        originalMarginalFieldSourceBitBudget P L n)
      (fun n : ℕ => n) := by
  unfold originalMarginalFieldSourceBitBudget
  apply PolynomiallyBoundedBy.add
  · exact PolynomiallyBoundedBy.const _
  · apply PolynomiallyBoundedBy.mul
    · exact PolynomiallyBoundedBy.const _
    · exact sourceLength_poly

/-- The ambient frame row budget is polynomially bounded. -/
theorem expandedAmbientFrameRowBudget_poly (d : ℕ) :
    PolynomiallyBoundedBy
      (fun n : ℕ => expandedAmbientFrameRowBudget d n)
      (fun n => n) := by
  unfold expandedAmbientFrameRowBudget
  dsimp only
  repeat' (first
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The cache budget is polynomial. -/
theorem physicalTypeSearchCacheBitBudget_poly (d : ℕ) :
    PolynomiallyBoundedBy
      (fun n : ℕ => physicalTypeSearchCacheBitBudget d n)
      (fun n => n) := by
  unfold physicalTypeSearchCacheBitBudget
  repeat' (first
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The adaptive registry bit budget is polynomially bounded. -/
theorem adaptiveRegistryBitBudget_poly
    (d : ℕ) {scalar : ℕ → ℕ}
    (hscalar : PolynomiallyBoundedBy scalar
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => adaptiveRegistryBitBudget d (scalar n))
      (fun n => n) := by
  unfold adaptiveRegistryBitBudget
  repeat' (first
    | exact hscalar
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The physical class state bit budget is polynomially bounded. -/
theorem physicalClassStateBitBudget_poly
    (d : ℕ) {rows : ℕ → ℕ}
    (hrows : PolynomiallyBoundedBy rows
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => physicalClassStateBitBudget d n (rows n))
      (fun n => n) := by
  unfold physicalClassStateBitBudget
  repeat' (first
    | exact hrows
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The physical class entry family bit budget is polynomially bounded. -/
theorem physicalClassEntryFamilyBitBudget_poly
    (d : ℕ) {field : ℕ → ℕ}
    (hfield : PolynomiallyBoundedBy field
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => physicalClassEntryFamilyBitBudget
        d n (field n))
      (fun n => n) := by
  unfold physicalClassEntryFamilyBitBudget
    physicalClassEntryBitBudget
  dsimp only
  repeat' (first
    | exact hfield
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The packet record budget is polynomial. -/
theorem completedPhysicalPacketRecordBitBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    {table rows : ℕ → ℕ}
    (htable : PolynomiallyBoundedBy table
      (fun n : ℕ => n))
    (hrows : PolynomiallyBoundedBy rows
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => completedPhysicalPacketRecordBitBudget
        P L n (table n) (rows n))
      (fun n => n) := by
  have hclass := physicalClassStateBitBudget_poly d hrows
  have hfield : PolynomiallyBoundedBy
      (fun n : ℕ => P.bitEncoding.size (0 : P.K) + table n)
      (fun n => n) :=
    (PolynomiallyBoundedBy.const _).add htable
  have hfamily :=
    physicalClassEntryFamilyBitBudget_poly d hfield
  have hcache := physicalTypeSearchCacheBitBudget_poly d
  unfold completedPhysicalPacketRecordBitBudget
  repeat' (first
    | exact htable
    | exact hrows
    | exact hclass
    | exact hfamily
    | exact hcache
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The completed packet record budget is polynomially bounded. -/
theorem completedPacketRecordSourceBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomiallyBoundedBy
      (fun n : ℕ => completedPacketRecordSourceBudget P L n)
      (fun n => n) := by
  have htable : PolynomiallyBoundedBy
      (fun n : ℕ => adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L n))
      (fun n => n) :=
    adaptiveRegistryBitBudget_poly d
      (originalMarginalFieldSourceBitBudget_poly P L)
  have hrows := expandedAmbientFrameRowBudget_poly d
  simpa only [completedPacketRecordSourceBudget] using
    completedPhysicalPacketRecordBitBudget_poly P L
      htable hrows

/-- The stack packet row budget is polynomial. -/
theorem stackIndexedPacketRowSourceBitBudget_poly
    (d : ℕ) {stack : ℕ → ℕ}
    (hstack : PolynomiallyBoundedBy stack
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => stackIndexedPacketRowSourceBitBudget
        d n (stack n))
      (fun n => n) := by
  unfold stackIndexedPacketRowSourceBitBudget
  repeat' (first
    | exact hstack
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The packet source budget is polynomial. -/
theorem indexedPacketOriginalSourceBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (constant exponent : ℕ) :
    PolynomiallyBoundedBy
      (fun n : ℕ => indexedPacketOriginalSourceBudget
        P L constant exponent n)
      (fun n => n) := by
  have hrecord := completedPacketRecordSourceBudget_poly P L
  have hstack : PolynomiallyBoundedBy
      (fun n : ℕ => 2 *
        (n * (completedPacketRecordSourceBudget P L n + 1) + 1))
      (fun n => n) := by
    exact (PolynomiallyBoundedBy.const 2).mul
      ((sourceLength_poly.mul
        (hrecord.add (PolynomiallyBoundedBy.const 1))).add
          (PolynomiallyBoundedBy.const 1))
  have hquery :=
    stackIndexedPacketRowSourceBitBudget_poly d hstack
  have hplus := hquery.add (PolynomiallyBoundedBy.const 1)
  have hpower := hplus.pow exponent
  have hscaled :=
    (PolynomiallyBoundedBy.const constant).mul hpower
  simpa only [indexedPacketOriginalSourceBudget] using
    hscaled

/-- The answer source budget is polynomial. -/
theorem guardedScalarAnswerSourceBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomiallyBoundedBy
      (fun n : ℕ => guardedScalarAnswerSourceBudget P L n)
      (fun n => n) := by
  unfold guardedScalarAnswerSourceBudget
  exact (originalMarginalFieldSourceBitBudget_poly P L).max
    (PolynomiallyBoundedBy.const _)

/-- The call budget is polynomial. -/
theorem guardedScalarCallBitBudget_poly
    (d : ℕ) {stack : ℕ → ℕ}
    (hstack : PolynomiallyBoundedBy stack
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => guardedScalarCallBitBudget d n (stack n))
      (fun n => n) := by
  unfold guardedScalarCallBitBudget
  repeat' (first
    | exact hstack
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The state budget is polynomial. -/
theorem guardedScalarStateBitBudget_poly
    (d : ℕ) {stack frame answer : ℕ → ℕ}
    (hstack : PolynomiallyBoundedBy stack
      (fun n : ℕ => n))
    (hframe : PolynomiallyBoundedBy frame
      (fun n : ℕ => n))
    (hanswer : PolynomiallyBoundedBy answer
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => guardedScalarStateBitBudget d n
        (stack n) (frame n) (answer n))
      (fun n => n) := by
  have hcall := guardedScalarCallBitBudget_poly d hstack
  unfold guardedScalarStateBitBudget
  repeat' (first
    | exact hstack
    | exact hframe
    | exact hanswer
    | exact hcall
    | exact sourceLength_poly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The explicit source-paid state cap with fixed packet-selector and
field-sum output coefficients. -/
noncomputable def guardedScalarOriginalSourceStateBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (packetConstant packetExponent sumConstant
      sumExponent sourceBits : ℕ) : ℕ :=
  let packetBound := indexedPacketOriginalSourceBudget
    P L packetConstant packetExponent sourceBits
  let answerBound := guardedScalarAnswerSourceBudget
    P L sourceBits
  let stackBound := 2 * (sourceBits *
    (completedPacketRecordSourceBudget P L sourceBits + 1) + 1)
  let frameBound := 2 * packetBound +
    sumConstant * (packetBound + 1) ^ sumExponent
  guardedScalarStateBitBudget d sourceBits stackBound
    frameBound answerBound

/-- The guarded scalar state budget is polynomially bounded. -/
theorem guardedScalarOriginalSourceStateBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (packetConstant packetExponent sumConstant
      sumExponent : ℕ) :
    PolynomiallyBoundedBy
      (fun n : ℕ => guardedScalarOriginalSourceStateBudget
        P L packetConstant packetExponent sumConstant
          sumExponent n)
      (fun n => n) := by
  have hrecord := completedPacketRecordSourceBudget_poly P L
  have hstack : PolynomiallyBoundedBy
      (fun n : ℕ => 2 *
        (n * (completedPacketRecordSourceBudget P L n + 1) + 1))
      (fun n => n) := by
    exact (PolynomiallyBoundedBy.const 2).mul
      ((sourceLength_poly.mul
        (hrecord.add (PolynomiallyBoundedBy.const 1))).add
          (PolynomiallyBoundedBy.const 1))
  have hpacket := indexedPacketOriginalSourceBudget_poly
    P L packetConstant packetExponent
  have hframe : PolynomiallyBoundedBy
      (fun n : ℕ =>
        2 * indexedPacketOriginalSourceBudget P L
          packetConstant packetExponent n +
        sumConstant *
          (indexedPacketOriginalSourceBudget P L
            packetConstant packetExponent n + 1) ^
            sumExponent)
      (fun n => n) := by
    exact ((PolynomiallyBoundedBy.const 2).mul
      hpacket).add
        ((PolynomiallyBoundedBy.const sumConstant).mul
          ((hpacket.add
            (PolynomiallyBoundedBy.const 1)).pow
              sumExponent))
  have hanswer := guardedScalarAnswerSourceBudget_poly P L
  simpa only [guardedScalarOriginalSourceStateBudget] using
    guardedScalarStateBitBudget_poly d hstack hframe hanswer

end SymPlGH.Problem.CaiChen
