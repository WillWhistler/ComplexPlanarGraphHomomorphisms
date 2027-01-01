module

public import SymPlGH.Bridge.Compact.CompactCanonicalRoundMarkersProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalRoundUpdateProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Total costed feature-dimension compact loop

One physical marker is printed per bounded feature. The standard
threaded-list TM2 runs the costed adaptive round update once
per marker. A unary cap travels with the state, and oversized results
reset to a fixed value. Thus this is a total standard-TM2 Program on
arbitrary encodings; its exactness on actual supplied tables follows
from a separate round-prefix size theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The empty round state. -/
def emptyRawCompactRoundState
    {A K : Type} : ℕ × RawCompactAcceptedState (List A) K :=
  (0, ([], ([], [])))

/-- The program running all feature-dimension rounds of the compact builder. -/
noncomputable def canonicalCompactCappedAllRoundsProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (candidateConstant candidateExponent
      roundConstant roundExponent : ℕ) :
    Program (ℕ × (ℕ × RawCompactAcceptedState (List A) P.K))
      (ℕ × (ℕ × RawCompactAcceptedState (List A) P.K))
      (cappedThreadStateEncoding
        (canonicalCompactRoundSourceEncoding P aEncoding))
      (cappedThreadStateEncoding
        (canonicalCompactRoundSourceEncoding P aEncoding)) := by
  let Raw := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let State := canonicalCompactRoundSourceEncoding P aEncoding
  let Capped := cappedThreadStateEncoding State
  let thread : Program _ _ Capped State :=
    projectSecond unaryNatBitEncoding State
  let degree : Program _ _ Capped unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Raw).comp thread
  let markers : Program _ _ Capped
      (listBitEncoding unitBitEncoding) :=
    (canonicalCompactRoundMarkersProgram (C := X × X)).comp
      degree
  let client : Program _ _
      (prodBitEncoding State unitBitEncoding) State :=
    (canonicalCompactRoundUpdateProgram P aEncoding generators
      candidateConstant candidateExponent roundConstant
      roundExponent).comp
        (projectFirst State unitBitEncoding)
  exact (cappedThreadFold State unitBitEncoding client
    emptyRawCompactRoundState).comp
      ((Program.identity Capped).fanout markers)

/-- The capped all-rounds program computes the final state. -/
@[simp] theorem canonicalCompactCappedAllRoundsProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (candidateConstant candidateExponent
      roundConstant roundExponent cap degree : ℕ)
    (raw : RawCompactAcceptedState (List A) P.K) :
    (canonicalCompactCappedAllRoundsProgram P aEncoding
      generators candidateConstant candidateExponent
      roundConstant roundExponent).run
        (cap, (degree, raw)) =
      (cappedThreadFold
        (canonicalCompactRoundSourceEncoding P aEncoding)
        unitBitEncoding
        ((canonicalCompactRoundUpdateProgram P aEncoding
          generators candidateConstant candidateExponent
          roundConstant roundExponent).comp
            (projectFirst
              (canonicalCompactRoundSourceEncoding P aEncoding)
              unitBitEncoding))
        emptyRawCompactRoundState).run
          ((cap, (degree, raw)),
           List.replicate
             (Fintype.card
               (BoundedMonomialExponent (X × X) degree)) ()) := by
  change (cappedThreadFold _ _ _ _).run
    ((cap, (degree, raw)),
      (canonicalCompactRoundMarkersProgram
        (C := X × X)).run degree) = _
  rw [canonicalCompactRoundMarkersProgram_run]

end SymPlGH.Bridge
