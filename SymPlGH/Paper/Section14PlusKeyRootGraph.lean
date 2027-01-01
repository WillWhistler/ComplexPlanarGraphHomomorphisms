module

public import SymPlGH.Paper.Section14PlusKeyRootActual
public import SymPlGH.Paper.Section14PlusKeyCommFold

/-!
# The graph law at the root from the compatibility of the readers (Lemma 14.54, proof of Lemma 14.36)

The graph law of the pass at the root needs only the compatibility of the corresponding readers
(`plusRootRunOf_graph`).
-/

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐬𝐥" => Fin (𝐓𝐃).slotWidth
local notation "𝐫𝐓" => fun r : Record => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
local notation "𝐫𝐃" => fun r : Record => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) ((𝐫𝐓) r) r
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r ((𝐫𝐃) r) root
local notation "rd" => plusRootRunOf X H.concrete (rotT := 𝐫𝐓) (rotD := 𝐫𝐃) (s₁ := s₁)
  (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐰" => runWs X Cp r
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words
variable {φ : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥}

set_option maxHeartbeats 2000000 in
/-- The concrete root pass needs only compatibility of the corresponding readers. -/
theorem plusRootRunOf_graph (words : List GroupWordNode)
    (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hcopy : PlusRootReaderCopy4 X H φ) :
    ∀ x r t, plusFoldText X H.concrete x = some ⟨r,t⟩ → PlusKeyRootPass X H words φ x (rd x r t) := by
  intro x r t hx
  have hc := plusRootRunOf_couponGraph X H s₁ words hx hmal hfam
  exact ⟨plusRootRunOf_expand X H.concrete (rotT := 𝐫𝐓) (rotD := 𝐫𝐃) (s₁ := s₁)
      (hS := fun _ _ _ h => plusDiscText_starts H h) hx,
    plusRootRunOf_rel_concrete X H s₁ words hx, hc,
    plusRootRunOf_readerGraph X H s₁ words hx hmal hfam hcopy hc⟩

end SymPlGH.Paper.Section14Record
