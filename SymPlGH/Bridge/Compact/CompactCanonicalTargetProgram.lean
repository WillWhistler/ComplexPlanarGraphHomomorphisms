module

public import SymPlGH.Bridge.Compact.CompactCanonicalFixedTargetCapPolynomial
public import SymPlGH.Bridge.Compact.CompactCanonicalCapSourcePacket
public import SymPlGH.Bridge.Compact.CompactTargetSourceCapProgram
public import SymPlGH.Bridge.FixedTargetFeatureRowProgram

/-!
# Canonical costed fixed-target row and compact solver

The source packet contains unary degree. A standard-TM2 feature-row
writer prints the entire fixed target row in canonical bounded-feature
order, then a source-capped total target solver reduces it against a
supplied raw compact state and sums repeated labels. The final raw
state is still an explicit input; its adaptive production belongs to
the outer compact builder.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem

/-- A cap source together with the final accepted state. -/
abbrev CanonicalCompactTargetInput (A K : Type) :=
  CanonicalCompactCapSource A K ×
    RawCompactAcceptedState (List A) K

/-- The bit encoding of `CanonicalCompactTargetInput A K`. -/
noncomputable def canonicalCompactTargetInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (CanonicalCompactTargetInput A K) :=
  prodBitEncoding
    (canonicalCompactCapSourceEncoding aEncoding fieldEncoding)
    (rawCompactAcceptedStateEncoding
      (listBitEncoding aEncoding) fieldEncoding)

/-- Fixed-matrix target row production and complete capped coefficient
solver as one standard-TM2 program. -/
noncomputable def canonicalCompactTargetProgram
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (B : Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program (CanonicalCompactTargetInput A P.K)
      (List P.K × List P.K)
      (canonicalCompactTargetInputEncoding aEncoding P.bitEncoding)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding)) := by
  let Source := canonicalCompactCapSourceEncoding
    aEncoding P.bitEncoding
  let Raw := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let L := listBitEncoding P.bitEncoding
  let Input := canonicalCompactTargetInputEncoding
    aEncoding P.bitEncoding
  let source : Program _ _ Input Source :=
    projectFirst Source Raw
  let raw : Program _ _ Input Raw :=
    projectSecond Source Raw
  let degree : Program _ _ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding
      (rawBuilderInputPacketEncoding aEncoding P.bitEncoding)).comp
      source
  let target : Program _ _ Input L :=
    (canonicalFixedTargetFeatureRowProgram P B).comp degree
  exact (rawCompactTargetWithSourceCapProgram P Source
    (listBitEncoding aEncoding) boundConstant exponent).comp
      (source.fanout (raw.fanout target))

/-- The target program computes the canonical target. -/
@[simp] theorem canonicalCompactTargetProgram_run
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (B : Matrix X X P.K)
    (boundConstant exponent : ℕ)
    (source : CanonicalCompactCapSource A P.K)
    (raw : RawCompactAcceptedState (List A) P.K) :
    (canonicalCompactTargetProgram P aEncoding B
      boundConstant exponent).run (source, raw) =
      (rawCompactTargetWithSourceCapProgram P
        (canonicalCompactCapSourceEncoding aEncoding
          P.bitEncoding)
        (listBitEncoding aEncoding)
        boundConstant exponent).run
          (source,
           (raw,
            (canonicalFixedTargetFeatureRowProgram P B).run
              source.1)) := by
  rfl

end SymPlGH.Bridge
