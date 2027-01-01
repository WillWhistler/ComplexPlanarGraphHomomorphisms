module

public import SymPlGH.Bridge.PhysicalActionPrefixPolynomial
public import SymPlGH.Bridge.Compact.CompactSelectedPacketFromWordsProgram

/-!
# Unconditional source-paid selected-block packet writer

The physical positive-word action fold has a proved all-input
prefix-size certificate. This module supplies that certificate to the standard-TM2 feature-row, accepted-row,
and selected-block packet programs. The inputs explicitly contain
the accepted generator words and stored raw pivot rows; the outer
builder produces those compact-state fields.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {X A : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- Proved constants and the exact all-input prefix-size certificate
for one fixed presented finite matrix palette. -/
noncomputable def physicalActionFoldSizeCertificate
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    {cost : ℕ × ℕ // IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant cost.1 cost.2)} := by
  classical
  let result := physicalPositiveWordActionStep_prefixBound
    P aEncoding generators
  let constant := Classical.choose result
  let exponent := Classical.choose (Classical.choose_spec result)
  exact ⟨(constant, exponent),
    Classical.choose_spec (Classical.choose_spec result)⟩

/-- Standard-TM2 writer for the full bounded-feature row of an
arbitrary positive word from unary degree and its literal letters. -/
noncomputable def certifiedPhysicalPositiveWordFeatureRowProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    Program (ℕ × List A) (List P.K)
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding aEncoding))
      (listBitEncoding P.bitEncoding) :=
  let certificate := physicalActionFoldSizeCertificate
    P aEncoding generators
  physicalPositiveWordFeatureRowProgram P aEncoding generators
    certificate.val.1 certificate.val.2 certificate.property

/-- The feature row program computes the feature row of a positive word. -/
@[simp] theorem certifiedPhysicalPositiveWordFeatureRowProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ) (word : List A) :
    (certifiedPhysicalPositiveWordFeatureRowProgram P aEncoding
      generators).run (n, word) =
      (boundedFeatureCoordinateOrder (C := X × X) n).map
        (directBoundedMonomialFeatureVector (F := P.K) n
          (matrixCoordinates
            (positiveMatrixWord generators word))) := by
  unfold certifiedPhysicalPositiveWordFeatureRowProgram
  exact physicalPositiveWordFeatureRowProgram_run
    P aEncoding generators _ _ _ n word

/-- Standard-TM2 writer for every accepted sample's bounded-feature
row, given the physically supplied accepted word list. -/
noncomputable def certifiedPhysicalPositiveWordSampleRowsProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    Program (ℕ × List (List A)) (List (List P.K))
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding (listBitEncoding aEncoding)))
      (listBitEncoding (listBitEncoding P.bitEncoding)) :=
  let certificate := physicalActionFoldSizeCertificate
    P aEncoding generators
  physicalPositiveWordSampleRowsProgram P aEncoding generators
    certificate.val.1 certificate.val.2 certificate.property

/-- The sample rows program computes the sample row of each positive word. -/
@[simp] theorem certifiedPhysicalPositiveWordSampleRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ) (samples : List (List A)) :
    (certifiedPhysicalPositiveWordSampleRowsProgram P aEncoding
      generators).run (n, samples) =
      samples.map (fun word =>
        (boundedFeatureCoordinateOrder (C := X × X) n).map
          (directBoundedMonomialFeatureVector (F := P.K) n
            (matrixCoordinates
              (positiveMatrixWord generators word)))) := by
  unfold certifiedPhysicalPositiveWordSampleRowsProgram
  exact physicalPositiveWordSampleRowsProgram_run
    P aEncoding generators _ _ _ n samples

/-- Standard-TM2 construction of the selected sample-by-pivot block
and target pivot row from unary degree, accepted generator words,
and raw stored pivot-coordinate rows. -/
noncomputable def certifiedCompactSelectedPacketFromWordsProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (B : Matrix X X P.K) :
    Program (CompactSelectedWordPacketInput A)
      (List (List P.K) × List P.K)
      (compactSelectedWordPacketEncoding aEncoding)
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (listBitEncoding P.bitEncoding)) :=
  let certificate := physicalActionFoldSizeCertificate
    P aEncoding generators
  compactSelectedPacketFromWordsProgram P aEncoding generators
    B certificate.val.1 certificate.val.2 certificate.property

/-- The selected packet program computes the packet from the samples and pivots. -/
@[simp] theorem certifiedCompactSelectedPacketFromWordsProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (B : Matrix X X P.K)
    (n : ℕ) (samples : List (List A))
    (pivots : List (List ℕ)) :
    (certifiedCompactSelectedPacketFromWordsProgram P aEncoding
      generators B).run (n, (samples, pivots)) =
      (fixedTargetSelectedPivotPacketProgram P B).run
        (n,
          ((canonicalCompactPivotPositionProgram
              (C := X × X)).run (n, pivots),
            (certifiedPhysicalPositiveWordSampleRowsProgram P
              aEncoding generators).run (n, samples))) := by
  unfold certifiedCompactSelectedPacketFromWordsProgram
    certifiedPhysicalPositiveWordSampleRowsProgram
  exact compactSelectedPacketFromWordsProgram_run
    P aEncoding generators B _ _ _ n samples pivots

end SymPlGH.Bridge
