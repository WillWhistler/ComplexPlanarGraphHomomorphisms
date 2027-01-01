module

public import SymPlGH.Paper.Section14PlusRootOccRun
public import SymPlGH.Paper.Section14PlusLiftRun
public import SymPlGH.Paper.Section14PlusLiftDetachedInst
public import SymPlGH.Paper.Section14RecordOutcomeBelow
public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14PlusSeamWiresExist
public import SymPlGH.Paper.Section14CompositeRotationRoute

/-! # Occurrence labels at the concrete root of the fold -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)

set_option quotPrecheck false
set_option hygiene false

local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

set_option maxHeartbeats 4000000 in
/-- The actual root disc uses only unit labels and labels of occurrences of the
original text at the same twist. -/
theorem plusRootRunOf_rootOccFrom_concrete (words : List GroupWordNode) :
    ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ →
      RootOccFrom t.hE (rd x r t).tD.hE (rd x r t).relabel words := by
  refine plusRootRunOf_rootOccFrom X H.concrete _ _ s₁ (fun _ _ _ h => plusDiscText_starts H h) words ?_
  intro x r t _ root h tD hroot _
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ, -⟩ := discAt'_exists hS hroot
  obtain ⟨hH, hrootN, -, -, -⟩ := p2_run_facts H h hΔ
  exact coupon_lift_run (plusSeamCands X) root t tD hroot hrootN.symm
    (H.concrete.pieces.outcome_exprsBackward h) (H.concrete.pieces.outcome_belowNodup h) hH.value
    hH.noColour (route_rotLaws X Cp.tagPeriod) hS (liftParts_detached_instance (plusSeamCands X) hH.value)


end SymPlGH.Paper.Section14Record
