module

public import SymPlGH.Paper.Section14PlusRootVar4
public import SymPlGH.Paper.Section14PlusRootOccConcrete
public import SymPlGH.Paper.Section14PlusRootOccSlot
public import SymPlGH.Paper.Section14PlusKeyGraphNum
public import SymPlGH.Paper.Section14PlusC1SeamRootRun
public import SymPlGH.Paper.Section14PlusRootInputBeta

/-!
# The label of the linked tuple at the root (Lemma 14.54, proof of Lemma 14.36)

The label of the linked tuple agrees with the relabelled assignment of the text on the original invariant
(`plusRootRunOf_rel_concrete`).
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

/-- The label of the linked tuple always agrees with the relabelled T assignment on the original invariant. -/
theorem plusRootRunOf_rel_concrete (words : List GroupWordNode)
    {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (hx : plusFoldText X H.concrete x = some ⟨r, t⟩) :
    ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 (rd x r t).tD.hE ((rd x r t).B.tuple z) = some ((rd x r t).relabel ℓ) := by
  refine plusRootRunOf_rel X H.concrete (rotT := 𝐫𝐓) (rotD := 𝐫𝐃) (s₁ := s₁)
    (hS := fun _ _ _ h => plusDiscText_starts H h) words ?_ ?_ hx
  · exact fun _ _ t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot
  · exact fun _ _ t _ _ h tD hroot _ => kindBlocks_one_root H h t tD hroot s₁

end SymPlGH.Paper.Section14Record
