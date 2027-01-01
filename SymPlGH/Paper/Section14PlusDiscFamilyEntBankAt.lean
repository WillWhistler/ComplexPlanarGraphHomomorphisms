module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntBranch
public import SymPlGH.Paper.Section14PlusRotTextKeysConcrete
public import SymPlGH.Paper.Section14MovingNamesClause
public import SymPlGH.Paper.Section14DecorationsDatum
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTable

/-! # Bank, colour and sort laws for the typed entry invariant at the route -/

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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false
local notation "𝐏" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝐫" => routeTyping X
local notation "𝐞" => concExtra X
local notation "𝐑" => plusTDatum X 𝐫 𝐞
local notation "𝐓" => concTL X
local notation "𝐂" => concreteCat X

theorem entBankLaws_concrete : EntBankLaws 𝐂 𝐓 where
  bank M h := by
    obtain ⟨a,ha⟩ := concreteCat_bank_wl X M h
    exact (𝐂).wl_listed a _ ha
  closed := concreteCat_bank_trW X
  sigma _ h := MovingNames.plusSigma_bank X h
  dual a := eq_inv_of_mul_eq_one_left (plusLifts_mate X 𝐫 𝐞 a)
  lo := plusLifts_dual X 𝐫 𝐞

theorem entColour_concrete (s b : Bool) :
    (𝐓).σ ((𝐏).X.letterOf ((𝐂).colourLetter s b)) = 1 := by
  cases b
  · exact plusSigma_colour X 𝐫 𝐞 s false
  · exact plusSigma_colour X 𝐫 𝐞 s true

theorem entDualSort_concrete (b : Fin (𝐑).letters) :
    (𝐑).letterSort ((𝐑).dual b) = (𝐑).letterSort b :=
  plusTDatum_sort_dual X 𝐫 𝐞 b

end SymPlGH.Paper.Section14Record
