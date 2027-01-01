module

public import SymPlGH.Bridge.Compact.CompactCanonicalTargetProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalSourceProgram

/-!
# Fixed-target solver from unary degree and final raw state

This standard-TM2 program prints its canonical builder packet, then
prints the complete fixed-target feature row, computes a source-paid
unary cap, reduces the target against the supplied final raw compact
state, and compacts the coefficients. Only the final raw state is
still supplied; the adaptive builder must produce it.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem

/-- A unary degree together with the final accepted state. -/
abbrev CanonicalCompactGeneratedTargetInput (A K : Type) :=
  ℕ × RawCompactAcceptedState (List A) K

/-- The bit encoding of `CanonicalCompactGeneratedTargetInput A K`. -/
noncomputable def canonicalCompactGeneratedTargetInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (CanonicalCompactGeneratedTargetInput A K) :=
  prodBitEncoding unaryNatBitEncoding
    (rawCompactAcceptedStateEncoding
      (listBitEncoding aEncoding) fieldEncoding)

/-- Full fixed-target coefficient solver after the adaptive basis
builder, with only unary degree and its final raw state as input. -/
noncomputable def canonicalCompactGeneratedTargetProgram
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (B : Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program (CanonicalCompactGeneratedTargetInput A P.K)
      (List P.K × List P.K)
      (canonicalCompactGeneratedTargetInputEncoding
        aEncoding P.bitEncoding)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding)) := by
  let Raw := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Input := canonicalCompactGeneratedTargetInputEncoding
    aEncoding P.bitEncoding
  let degree : Program _ _ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Raw
  let raw : Program _ _ Input Raw :=
    projectSecond unaryNatBitEncoding Raw
  let source : Program _ _ Input
      (canonicalCompactCapSourceEncoding
        aEncoding P.bitEncoding) :=
    (canonicalCompactCapSourceProgram P aEncoding generators).comp
      degree
  exact (canonicalCompactTargetProgram P aEncoding B
    boundConstant exponent).comp (source.fanout raw)

/-- The generated target program computes the canonical generated target. -/
@[simp] theorem canonicalCompactGeneratedTargetProgram_run
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (B : Matrix X X P.K)
    (boundConstant exponent : ℕ)
    (degree : ℕ)
    (state : RawCompactAcceptedState (List A) P.K) :
    (canonicalCompactGeneratedTargetProgram P aEncoding
      generators B boundConstant exponent).run
        (degree, state) =
      (canonicalCompactTargetProgram P aEncoding B
        boundConstant exponent).run
          (canonicalCompactCapSource P aEncoding generators
            degree, state) := by
  rfl

end SymPlGH.Bridge
