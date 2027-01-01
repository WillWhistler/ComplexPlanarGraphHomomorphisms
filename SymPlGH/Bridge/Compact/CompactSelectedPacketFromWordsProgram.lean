module

public import SymPlGH.Bridge.PhysicalPositiveWordFeatureRowProgram
public import SymPlGH.Bridge.Compact.CompactPivotPositionProgram
public import SymPlGH.Bridge.CanonicalPrintedCompactBasis

/-!
# Costed selected packet from compact sample and pivot words

The input carries the retained positive generator words and the raw
binary rows of their stored pivot coordinates. The program computes
all accepted-sample feature rows, locates each pivot in the canonical
coordinate order, prints the fixed target feature row, and selects
the square block and target values. The dynamic compact builder that
produces those sample and pivot lists is a separate program.

The positive-word row fold retains its explicit all-prefix encoded
size bound. No variable-width determinant machine is used here.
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

/-- Public input: unary degree, accepted sample words, and raw
bounded-exponent rows of the stored designated pivots. -/
abbrev CompactSelectedWordPacketInput (A : Type) :=
  ℕ × (List (List A) × List (List ℕ))

/-- The literal self-delimiting source encoding of a selected word
packet. -/
def compactSelectedWordPacketEncoding
    (aEncoding : BitEncoding A) :
    BitEncoding (CompactSelectedWordPacketInput A) :=
  prodBitEncoding unaryNatBitEncoding
    (prodBitEncoding
      (listBitEncoding (listBitEncoding aEncoding))
      (listBitEncoding (listBitEncoding natBitEncoding)))

/-- Source-paid selected-block packet from the accepted sample words
and raw pivot coordinates of a compact basis. The fold-height
resource is kept explicit. -/
noncomputable def compactSelectedPacketFromWordsProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (B : Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent)) :
    Program (CompactSelectedWordPacketInput A)
      (List (List P.K) × List P.K)
      (compactSelectedWordPacketEncoding aEncoding)
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (listBitEncoding P.bitEncoding)) := by
  let U := unaryNatBitEncoding
  let W := listBitEncoding (listBitEncoding aEncoding)
  let Q := listBitEncoding (listBitEncoding natBitEncoding)
  let Tail := prodBitEncoding W Q
  let data := projectSecond U Tail
  let degree := projectFirst U Tail
  let samples := (projectFirst W Q).comp data
  let pivots := (projectSecond W Q).comp data
  let positions := (canonicalCompactPivotPositionProgram
    (C := X × X)).comp (degree.fanout pivots)
  let rows := (physicalPositiveWordSampleRowsProgram
    P aEncoding generators constant exponent hstate).comp
      (degree.fanout samples)
  exact (fixedTargetSelectedPivotPacketProgram P B).comp
    (degree.fanout (positions.fanout rows))

/-- The selected packet program computes the selected packet from the words. -/
@[simp] theorem compactSelectedPacketFromWordsProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (B : Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent))
    (n : ℕ) (samples : List (List A))
    (pivots : List (List ℕ)) :
    (compactSelectedPacketFromWordsProgram P aEncoding generators
      B constant exponent hstate).run
        (n, (samples, pivots)) =
      (fixedTargetSelectedPivotPacketProgram P B).run
        (n,
          ((canonicalCompactPivotPositionProgram
              (C := X × X)).run (n, pivots),
            (physicalPositiveWordSampleRowsProgram P aEncoding
              generators constant exponent hstate).run
                (n, samples))) := by
  rfl

end SymPlGH.Bridge
