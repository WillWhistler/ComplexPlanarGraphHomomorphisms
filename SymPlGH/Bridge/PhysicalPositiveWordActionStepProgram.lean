module

public import SymPlGH.Bridge.CanonicalRestrictedGeneratorLookupProgram
public import SymPlGH.Bridge.PhysicalActionMatrixVectorProgram

/-!
# One physical positive-word feature action step

The state stores unary degree and a complete bounded-feature value
row. A fixed-palette generator label selects its canonical printed
action table, then the exact-field matrix-vector kernel applies it.
This is one standard-TM2 step. Iteration needs a separate bound on
the heights of all intermediate feature rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {X A : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- Standard-TM2 action of one generator on a physical feature row.
The retained unary degree is copied into the successor state. -/
noncomputable def physicalPositiveWordActionStepProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K) :
    Program ((ℕ × List P.K) × A) (ℕ × List P.K)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (listBitEncoding P.bitEncoding)) aEncoding)
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) := by
  let U := unaryNatBitEncoding
  let R := listBitEncoding P.bitEncoding
  let State := prodBitEncoding U R
  let state := projectFirst State aEncoding
  let label := projectSecond State aEncoding
  let degree := (projectFirst U R).comp state
  let vector := (projectSecond U R).comp state
  let table := (canonicalRestrictedGeneratorLookupProgram
    P aEncoding generators).comp (label.fanout degree)
  let next := (physicalActionMatrixVectorProgram P).comp
    (vector.fanout table)
  exact degree.fanout next

/-- The word action step program applies one generator to a vector. -/
@[simp] theorem physicalPositiveWordActionStepProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ) (vector : List P.K) (a : A) :
    (physicalPositiveWordActionStepProgram P aEncoding
      generators).run ((n, vector), a) =
        (n, (physicalActionMatrixVectorProgram P).run
          (vector,
            (canonicalRestrictedActionTableProgram P
              (generators a)).run n)) := by
  simp [physicalPositiveWordActionStepProgram]

end SymPlGH.Bridge
