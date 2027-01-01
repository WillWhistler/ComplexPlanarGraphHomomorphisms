module

public import SymPlGH.Evaluation.Summation.CapRule
public import SymPlGH.Problem.NonemptyComponentPrograms

/-!
# The data of the cap rule of a record evaluation

Lemmas 17.26 and 12.8 (cap rule). The support
witness of the record of every input is printed by the cap rule (`Summation.capWitness`) from a start frame and the
list of step contexts, with a comparison program (`same`) and a test program (`keep`) on the contexts.
`CapWitnessData` collects these programs with the facts of `Summation.capWitness_isSupportWitness` at every input: the
supports before the steps, each the previous one cut by the passing set of its step, the class union hypotheses at
every step, the start frame framing the first support, and the last support the support of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Evaluation.Summation (ClassUnionHypotheses)

/-- **The data of the cap rule** for the records `record G`, functions of tuples of `nTags G` tags in `Fin d`, of the
inputs `G`. -/
structure CapWitnessData (d : ℕ) {K : Type} (nTags : NonemptyConnectedPublicGraphInput → ℕ)
    (record : ∀ G, (Fin (nTags G) → Fin d) → K) [Zero K] where
  r : ℕ
  positive : 0 < r
  fallback : Fin d
  operation : Fin d → Fin d → Fin d → Fin d
  E : Type
  ebits : BitEncoding E
  same : Program (E × (List (Fin d) × List (Fin d))) Bool
    (prodBitEncoding ebits (prodBitEncoding (SymPlGH.Evaluation.Summation.wordBits d)
      (SymPlGH.Evaluation.Summation.wordBits d))) boolBitEncoding
  keep : Program (E × List (Fin d)) Bool
    (prodBitEncoding ebits (SymPlGH.Evaluation.Summation.wordBits d)) boolBitEncoding
  start : Program NonemptyConnectedPublicGraphInput (RecordFrameCode d) nonemptyConnectedPublicGraphBits
    (recordFrameCodeBits d)
  steps : Program NonemptyConnectedPublicGraphInput (List E) nonemptyConnectedPublicGraphBits (listBitEncoding ebits)
  witness_facts : ∀ G, ∃ (support : ℕ → (Fin (nTags G) → Fin d) → Prop)
      (cls : ℕ → (Fin (nTags G) → Fin d) → Fin r)
      (pass : ℕ → (Fin (nTags G) → Fin d) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (steps.run G).length), ClassUnionHypotheses ebits same keep r operation
        (steps.run G)[j] (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) (start.run G) ∧
      support (steps.run G).length = fun z => record G z ≠ 0

end SymPlGH.Evaluation.Ordinary.TypedRecord
