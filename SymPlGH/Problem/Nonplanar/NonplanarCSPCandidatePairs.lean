module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateQueries
public import SymPlGH.Complexity.Structured.FramedListDedupByKey

/-!
# Source and purified values from one count row

The final weighted sum needs the source candidate and its purified
target together. A row machine computes both products from the same
physical occurrence-count row. Equal source values can later be
deduplicated while retaining any one corresponding purified value;
prime purification proves that choice does not affect the target.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Compute the original and purified exact-field products for one
bounded count row. -/
noncomputable def RawCSP.candidatePairRowProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (List ℕ × ℕ) (P.K × P.K)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding (valueBitEncoding P)
        (valueBitEncoding P)) :=
  (RawCSP.exactCandidateRowValueProgram P L id).fanout
    (RawCSP.exactCandidateRowValueProgram P L pure)

/-- The candidate pair program pairs the source candidate value with the purified candidate value
    of a count row. -/
@[simp] theorem RawCSP.candidatePairRowProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (row : List ℕ) (bound : ℕ) :
    (RawCSP.candidatePairRowProgram P L pure).run
        (row, bound) =
      ((RawCSP.exactCandidateRowValueProgram P L id).run
          (row, bound),
        (RawCSP.exactCandidateRowValueProgram P L pure).run
          (row, bound)) :=
  rfl

/-- Enumerate both products for every input-paid count row. -/
noncomputable def CSP.RawInstance.candidatePairValuesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List (P.K × P.K))
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding
        (prodBitEncoding (valueBitEncoding P)
          (valueBitEncoding P))) := by
  let rows := CSP.RawInstance.countVectorGridProgram
    (Fintype.card (FamilyFactor d L.arity))
  let bound := CSP.RawInstance.constraintCountUnaryProgram
  let R := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let client := (RawCSP.candidatePairRowProgram P L pure).comp
    (swapProduct U R)
  exact (retainedWordRow client).comp (bound.fanout rows)

/-- The candidate pair values program applies the candidate pair row program to every count row of
    the grid. -/
@[simp] theorem CSP.RawInstance.candidatePairValuesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    (CSP.RawInstance.candidatePairValuesProgram P L pure).run code =
      ((CSP.RawInstance.countVectorGridProgram
        (Fintype.card (FamilyFactor d L.arity))).run code).map
          (fun row =>
            (RawCSP.candidatePairRowProgram P L pure).run
              (row, code.constraints.length)) := by
  simp [CSP.RawInstance.candidatePairValuesProgram]

/-- One source value is retained with one purified target, in the
first order in which its count row occurs. -/
noncomputable def CSP.RawInstance.distinctSourceCandidatePairsProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List (P.K × P.K))
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding
        (prodBitEncoding (valueBitEncoding P)
          (valueBitEncoding P))) := by
  classical
  let V := valueBitEncoding P
  let pair := prodBitEncoding V V
  exact (dedupFramedListByKey pair V
    (projectFirst V V)).comp
      (CSP.RawInstance.candidatePairValuesProgram P L pure)

end SymPlGH.Problem
