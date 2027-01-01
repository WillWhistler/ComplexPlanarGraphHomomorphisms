module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelPositiveRecovery
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectedChangeRecoveryMachine
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidatePairs
public import SymPlGH.Core.Finite.FinitePaletteProductClasses
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical changed-node values for one selected CSP table

Each bounded count row supplies both its source product and the product
of a fixed value table. First-occurrence deduplication retains their
pairing. Removing zero source products leaves the exact candidate-node
order used by the selective query printer.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Keep paired candidate values whose source key is nonzero. -/
noncomputable def CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List (P.K × P.K))
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding
        (prodBitEncoding (valueBitEncoding P)
          (valueBitEncoding P))) := by
  let V := valueBitEncoding P
  let first := projectFirst V V
  exact (filterFramedList
    ((CSP.nonzeroValueProgram P).comp first)).comp
      (CSP.RawInstance.distinctSourceCandidatePairsProgram
        P (L.onlyLabel chosen) pure)

/-- The nonzero candidate pair program for the chosen label is the distinct source candidate pair
    program of the single-label language. -/
@[simp] theorem CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    (CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram
      P L chosen pure).run code =
      ((CSP.RawInstance.distinctSourceCandidatePairsProgram
        P (L.onlyLabel chosen) pure).run code).filter
          (fun pair => decide (pair.1 ≠ 0)) := by
  simp only [CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram,
    Program.comp_run, filterFramedList_run]
  apply List.filter_congr
  intro pair _
  simp

/-- The second component of each retained pair is computed from the
fixed transformed local-value table. -/
noncomputable def CSP.RawInstance.onlyLabelChangeImagesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List P.K)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding (valueBitEncoding P)) :=
  (mapFramedList
    (projectSecond (valueBitEncoding P) (valueBitEncoding P))).comp
      (CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram
        P L chosen pure)

/-- Running `CSP.RawInstance.onlyLabelChangeImagesProgram` on `code` returns
    `((CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram P L chosen pure).run code).map
    Prod.snd`. -/
@[simp] theorem CSP.RawInstance.onlyLabelChangeImagesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    (CSP.RawInstance.onlyLabelChangeImagesProgram
      P L chosen pure).run code =
      ((CSP.RawInstance.onlyLabelNonzeroCandidatePairsProgram
        P L chosen pure).run code).map Prod.snd := by
  simp [CSP.RawInstance.onlyLabelChangeImagesProgram]

end SymPlGH.Problem
