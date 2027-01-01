module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalPortsBelow
public import SymPlGH.Paper.Section14RecordPlusEvalKit

/-!
# The ports of the evaluation expression at the kit lie in the evaluation program (Section 14.10)

At the kit the port of a letter and the bank port of a detached tree are leaves of the program of `D⁺`, so every port
of the evaluation expression of a well-typed covered record is an address of the evaluation program
(`Record.evalWith_portsBelow_kit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **Every port of the evaluation expression of `D⁺` at the kit of a well-typed covered record is an address of the
evaluation program.** -/
theorem Record.evalWith_portsBelow_kit (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (r : Record)
    (hwt : r.WellTyped K) (hcov : r.Covered (plusCatalogue X B V) K) :
    (Record.evalWith (plusCatalogue X B V) (kitEvalData X B V) K starts r).2.PortsBelow
      (Record.evalProgram (plusCatalogue X B V) (kitEvalData X B V) K r).length := by
  have hleaf : ∀ a : Letter, (plusCatalogue X B V).leafAddr r.program a <
      ((plusCatalogue X B V).plusProgram r.program).length := by
    intro a
    have h1 := PlusCatalogue.low_leaf_le (Cat := plusCatalogue X B V) (ws := r.program) a
    have h2 : 1 ≤ (plusCatalogue X B V).n1 r.program := by simp only [PlusCatalogue.n1]; omega
    have := (plusCatalogue X B V).le_length_plusProgram r.program
    omega
  exact Record.evalWith_portsBelow _ _ K r starts hwt hcov (fun a => hleaf a) (fun b => hleaf _)

end SymPlGH.Paper.Section14Record
