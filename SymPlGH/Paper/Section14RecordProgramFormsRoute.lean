module

public import SymPlGH.Paper.Section14RecordProgramFormsMachines
public import SymPlGH.Paper.Section14RecordKitMachines

/-!
# The machines of the entrance at the matrix of the datum (Lemma 14.21)

The codes of the kit at the entrance are the runs of fixed machines (`routeCodes`), so they have machines
(`routeEntranceMachines`). The bank wires and labels of the boxes of the entrance come with the base-vector forms of
the boxes; `EntranceBoxMachines` lists machines for them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **Machines for the bank wires and labels of the boxes of the entrance**: for the box `w_f` of a weight and the
split box of a corner. -/
structure EntranceBoxMachines (B : EntranceBoxData) where
  wR : Program ℕ (Option ℕ) NB optNB
  wL : Program ℕ (Option ℕ) NB optNB
  wTag : Program ℕ ℕ NB NB
  sR : Program (Bool × ℕ × ℕ) (Option ℕ) bnnBits optNB
  sL : Program (Bool × ℕ × ℕ) (Option ℕ) bnnBits optNB
  sTag : Program (Bool × ℕ × ℕ) ℕ bnnBits NB
  wR_run : ∀ k, wR.run k = B.wR k
  wL_run : ∀ k, wL.run k = B.wL k
  wTag_run : ∀ k, wTag.run k = B.wTag k
  sR_run : ∀ s m j, sR.run (s, m, j) = B.sR s m j
  sL_run : ∀ s m j, sL.run (s, m, j) = B.sL s m j
  sTag_run : ∀ s m j, sTag.run (s, m, j) = B.sTag s m j

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)] (r : ℕ)

/-- **The machines of the codes of the kit at the entrance at the matrix of the datum.** -/
def routeEntranceMachines : EntranceMachines (routeCodes X r) (routeWeight X r) where
  readout := routeReadoutP X r
  readoutWire := routeReadoutWireP X r
  classWire := routeClassWireP X
  wbox := routeWboxP X r
  split := routeSplitP X
  vscalar := routeVscalarP X r
  weight := routeWeightP X r
  readout_run _ := rfl
  readoutWire_run _ := rfl
  classWire_run _ _ _ := rfl
  wbox_run _ := rfl
  split_run _ _ := rfl
  vscalar_run _ := rfl
  weight_run _ _ _ := rfl

end Route

end SymPlGH.Paper.Section14RecordKit
