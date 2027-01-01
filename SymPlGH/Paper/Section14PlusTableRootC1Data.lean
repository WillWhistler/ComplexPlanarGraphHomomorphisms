module

public import SymPlGH.Paper.Section14PlusTableRootData
public import SymPlGH.Paper.Section14PlusTableRootC1Facts
public import SymPlGH.Paper.Section14PlusRootInputPair
public import SymPlGH.Paper.Section14PlusRootInputBeta

/-!
# The facts of the entries of Rule 1 at the data of the root (proof of Lemma 14.36)

At the data of the root of the instance of Lemma 14.36 at the table of `D⁺` (`rootDataKey`, `rootDataArr`,
`rootDataBankP`, `rootDataExP`, `rootDataItemsF`, `rootDataTailF`), the facts of the entries of Rule 1 hold
(`plusRootC1Facts_rootData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option maxHeartbeats 200000000 in
/-- **The facts of the entries of Rule 1 at the data of the root** (Lemma 14.36, `PlusRootC1Facts`). -/
theorem plusRootC1Facts_rootData :
    PlusRootC1Facts X H (rootDataEp X H) (plusIsAP X) (rootDataKey X H) [] (rootDataSlot X)
      (rootData_hK X H Cp₀ finite) (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite) (rootDataS₁ X)
      (rootDataArr X H) (rootDataBankP X H Cp₀ finite hcoupon) (rootDataExP X H) (rootDataBrep X H Cp₀ finite hcoupon)
      (rootDataItemsF X H Cp₀ finite) (rootDataTailF X H Cp₀ finite) (rootDataLamTop X H Cp₀ finite hcoupon) := by
  obtain ⟨-, hsome, hnone, htopS, htopN⟩ := (c1BankSeamTop_exists X H Cp₀ finite hcoupon).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hTi := (c1EntryTi_exists X H).choose_spec.choose_spec.choose_spec.choose_spec
  exact plusRootC1Facts_at X H (nb := rootDataNb X H Cp₀ finite hcoupon) (rootDataEp X H) (rootDataLegPos X H) (rootDataLamC X H) (rootDataCs X H)
    (rootDataPos X H) (rootDataKD X H) rootDataFP (rootDataJs X H) [] (rootDataSlot X)
    (rootData_hK X H Cp₀ finite) (rootData_hKp X H) (rootData_hM X H) (rootData_h12 X H Cp₀ finite) (rootDataS₁ X)
    (fun x r t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot)
    (fun x r t _ root h tD hroot _ => kindBlocks_one_root H h t tD hroot (rootDataS₁ X))
    (plusRunEntriesH'_exists X H).choose_spec hTi.1 (c1DiscJs_exists X H).choose_spec
    (plusDiscKeysTokP_exists X H.concrete H.mapCosts).choose_spec (rootData_hMB X H) (rootData_hKB X H)
    (fun x r root h tD hΔ => (hTi.2 x r root h tD hΔ).2.1) (rootDataDflt X) (rootDataSort X)
    (rootDataArr X H) (c1EntryArr_exists X H).choose_spec (rootDataBrep X H Cp₀ finite hcoupon)
    (rootDataBankQ X H Cp₀ finite hcoupon) (rootDataNodesL X H Cp₀ finite hcoupon)
    (rootDataNoneF X H Cp₀ finite hcoupon) (rootDataLamTop X H Cp₀ finite hcoupon) hsome hnone htopS htopN

end SymPlGH.Paper.Section14Record
