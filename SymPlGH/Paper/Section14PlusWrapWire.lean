module

public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts

/-! Recognising the wires of the kit at the matrix of the datum. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (notP notP_run)
open scoped Classical

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- Every natural number is a wire index. Only the orientation needs checking. -/
def datumIsWireP : Program Letter Bool PB BB := notP (projectSecond NB BB)

theorem datumIsWireP_iff (r : ℕ) (a : Letter) :
    datumIsWireP.run a = true ↔ ∃ w, a = (recordKit X r).wire w := by
  change datumIsWireP.run a = true ↔ ∃ w : ℕ, a = (w, false)
  obtain ⟨i, b⟩ := a
  cases b <;> simp [datumIsWireP]

theorem datumIsWireP_run (r : ℕ) (a : Letter) :
    datumIsWireP.run a = decide (∃ w, a = (recordKit X r).wire w) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact datumIsWireP_iff X r a


end SymPlGH.Paper.Section14Record
