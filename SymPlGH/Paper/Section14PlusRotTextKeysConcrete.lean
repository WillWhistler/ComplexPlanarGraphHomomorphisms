module

public import SymPlGH.Paper.Section14PlusRotTextLeaves
public import SymPlGH.Paper.Section14PlusRunTextReads

/-!
# The maps of rotated forms in the expansion are keyed at the catalogue of the route (Lemma 14.36)

At the catalogue of the route (`concreteCat X`) a current of a bank is spelled undualled by the bank wire type of the
current (`bank_mem_wl`), and the transports keep the currents of the banks (`trW_bank`). So the maps of rotated forms
of the expansion are keyed by `rotTextKeys` (`rotTextKeys_ok_concrete`, from `rotTextKeys_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (X) in
/-- **Every current of a bank is spelled undualled by a wire type** at the catalogue of the route. -/
theorem concreteCat_bank_wl (c : ℕ) (hc : (concreteCat X).bank c) : ∃ a', (c, false) ∈ (concreteCat X).wl a' :=
  bank_mem_wl hc

variable (X) in
/-- **The transports keep the currents of the banks** at the catalogue of the route. -/
theorem concreteCat_bank_trW (Y : Word) (M : ℕ) (hM : (concreteCat X).bank M) :
    (concreteCat X).bank ((concreteCat X).trW Y M) :=
  trW_bank X Y hM

/-- **The maps of rotated forms of the expansion are keyed by `rotTextKeys`** at the catalogue of the route. -/
theorem rotTextKeys_ok_concrete (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) :
    RotTextLeavesOK (concreteCat X) K r leg (rotTextKeys (concreteCat X) r.program (r.exprLegs K)) :=
  rotTextKeys_ok (concreteCat X) K r leg (concreteCat_bank_trW X) (concreteCat_bank_wl X)

end SymPlGH.Paper.Section14Record
