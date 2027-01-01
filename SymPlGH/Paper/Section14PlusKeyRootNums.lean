module

public import SymPlGH.Paper.Section14PlusKeyRootRel

/-!
# The graph law at every prescribed number of the root text (Lemma 14.54, proof of Lemma 14.36)

On the root text the action laws on the variable coupons and on the readers give the graph law at every prescribed
number (`plusRootRunOf_readerGraph`).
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

local notation "𝐫𝐨" => rd x r t

set_option maxHeartbeats 2000000 in
/-- On the root text the action laws on the variable coupons and readers give every prescribed number. -/
theorem plusRootRunOf_readerGraph (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (hx : plusFoldText X H.concrete x = some ⟨r, t⟩)
    (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hcopy : PlusRootReaderCopy4 X H φ)
    (hc : ∀ (j : Fin (𝐫𝐨).tD.ps.length) (i : Fin (𝐔).signature.coupons) l,
      ((𝐫𝐨).tD.ps.get j, i, l) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 (𝐫𝐨).tD.E →
      CommOn4 (SlotWord4 𝐓𝐃 φ)
        (fun z => twSlotList (plusTau X (routeTyping X) (concExtra X))
          (decMember (textLabelCode 𝐓𝐃) (plusCodes 𝐰 (𝐫𝐨).tD.hE ((𝐫𝐨).B.tuple z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input i) ((𝐔).signature.output i) l))
        (combineTuple φ) 𝐈) :
    ∀ j, j < Expr.arity (𝐫𝐨).tD.E → ∀ a l, (𝐓𝐋𝐔).kindAt 1 (𝐫𝐨).tD.E j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 𝐓𝐃 φ ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum 𝐰 (𝐫𝐨).tD.hE (plusHidOn X r (𝐫𝐨).tD) ((𝐫𝐨).B.tuple z) j a).val)
        (combineTuple φ) 𝐈 := by
  have hv := plusRootRunOf_readerCodes4_concrete X H s₁ words hmal hfam hcopy x r t hx
  exact plusPresNum_commOn4 (𝐫𝐨).tD.hE (𝐫𝐨).B.tuple hmal hc hv
    (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, (𝐫𝐨).tD.hE⟩))
    (wordPerm_leaf_eq (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) 𝐰
      (fun l u v e' he => plusTableT_untwistedT X (routeTyping X) (concExtra X) l u v e' he)
      (plusWord_hmate X (routeTyping X) (concExtra X)))

end SymPlGH.Paper.Section14Record
