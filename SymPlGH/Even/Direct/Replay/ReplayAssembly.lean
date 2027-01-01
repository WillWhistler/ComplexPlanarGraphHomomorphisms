module

public import SymPlGH.Even.Direct.MacroReplay
public import SymPlGH.Evaluation.SortedRoots

/-!
# The assembly of the even cyclic evaluator from its parts

See Lemma 14.38. The design of the direct replay is put
together from independent programs: the seed and the outside factor (Section 14), the five
tag writers (Section 14), retirement (Section 14), the entry and frame writers of the
record (Section 14) and the allowance (Lemma 14.23). `MoveIdentities` couples them only through the
replay table `T` and the shore reading `shoreBit`.

* `DirectDesign.ofParts`: the design with the listed programs.
* `macroReplayFor_of_parts`: the replay data of one datum from the obligations of each part.
* `evenCyclicEvaluatorsAtRoots_of_macroReplay`: the even cyclic evaluator at frames with a
  conjugation and roots from the replay data at every such even datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open scoped NumberField BigOperators

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The design of the direct replay from its programs. -/
def DirectDesign.ofParts
    (seed : Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k))
    (core : Fin 5 → Program (DirectState MacroState G k × FieldedCheckerboardStep) (DirectState MacroState G k)
      (prodBitEncoding (directStateBits macroStateBits G k) fieldedCheckerboardStepBits) (directStateBits macroStateBits G k))
    (retire : Program (DirectState MacroState G k × FieldedCheckerboardStep) (DirectState MacroState G k)
      (prodBitEncoding (directStateBits macroStateBits G k) fieldedCheckerboardStepBits) (directStateBits macroStateBits G k))
    (reset : DirectState MacroState G k) (coefficient degree : ℕ) (charge : Input D → ℕ)
    (factor : Program (Input D) (Fld D d) (InputBits D) (Base D d).bitEncoding)
    (entry : Program (RecordEntryQuery MacroState d) (Option (ScalarLedger G k)) (recordEntryQueryBits macroStateBits)
      (optionBitEncoding (scalarLedgerBits G k)))
    (frame : Program MacroState (RecordFrameCode d) macroStateBits (recordFrameCodeBits d)) :
    DirectDesign D (G := G) (k := k) d MacroState macroStateBits :=
  ⟨seed,core,retire,reset,coefficient,degree,charge,factor,entry,frame⟩

end SymPlGH.Record.Direct
