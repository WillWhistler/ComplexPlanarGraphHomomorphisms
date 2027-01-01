module

public import SymPlGH.Paper.Section14PlusRootOccConcrete
public import SymPlGH.Paper.Section14PlusRootOccExact
public import SymPlGH.Paper.Section14PlusRootOccTwist
public import SymPlGH.Paper.Section14PlusKeyRot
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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI

set_option maxHeartbeats 4000000 in
/-- At the actual fold, an unkeyed occurrence has twist one and every keyed
coupon has the twist of the original text coupon. -/
theorem plusRootRunOf_rootOccExact_concrete :
    ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ →
      RootOccExact t.hE (rd x r t).tD.hE (rd x r t).relabel := by
  intro x r t hx
  have h : ∃ root, (H.concrete.pieces.run x).outcome = some (r, root) :=
    plusFoldText_outcome X H.concrete hx
  have hb := plusDiscText_starts H h.choose_spec
  let tD := hb.choose
  have hroot : tD.IsRoot' (plusSeamCands X) h.choose := hb.choose_spec.1
  have he : rd x r t =
      plusRootReadRun X (plusSeamCands X) 𝐫𝐓 𝐫𝐃 h.choose t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁)
        (fun _ => True) (fun _ _ => textLabelCode 𝐓𝐃 1) := by
    unfold plusRootRunOf
    rw [dite_eq_left h]
  rw [he]
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ, -⟩ := discAt'_exists hS hroot
  obtain ⟨hH, hrootN, -, -, -⟩ := p2_run_facts H h.choose_spec hΔ
  exact rootOccExact_keyRelabel t.hE tD.hE
    (rootOcc_twist_lift (plusSeamCands X) h.choose t tD hroot hrootN.symm
      (H.concrete.pieces.outcome_exprsBackward h.choose_spec)
      (H.concrete.pieces.outcome_belowNodup h.choose_spec) hH.value
      hH.noColour (route_rotLaws X Cp.tagPeriod) hS)
    (rootOcc_unkeyed_twist H h.choose_spec t tD hroot)


end SymPlGH.Paper.Section14Record
