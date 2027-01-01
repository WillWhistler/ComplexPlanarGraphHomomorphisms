module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxNodeValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMatchRail

/-!
# The word nodes of `D⁺` at the closed record of the run (Section 14.10, Lemma 14.47; Lemma 14.37)

At the closed record at the end of the run at the record kit, every table of `D⁺` is a transport and every cap of
`D⁺` closes a word of old letters, so no cap of `D⁺` is on a rail word of the route in the program of the evaluation
(`plusD_tables_caps_outcome`): the premises `hT` and `hrail` of `nodesRel_valRel_record`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Kit

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the closed record at the end of the run every table of `D⁺` is a transport and no cap of `D⁺` is on a rail
word** of the route in the program of the evaluation (the premises `hT` and `hrail` of `nodesRel_valRel_record`). -/
theorem plusD_tables_caps_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) (hcl : r.IsClosed root) :
    (∀ e ∈ wordNodesFrom (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) 0 0,
      ∀ l s t, e.2.2 = .table l s t → l = (plusCatalogue X (routeBlocks X) (routeBanks X)).transLabel) ∧
    (∀ e ∈ wordNodesFrom (Record.plusD (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) 0 0,
      ∀ q, e.2.2 = .cap q → railWord (routeRail X) (portWordAt (Record.evalProgram
        (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
        (recordKit X r') r) q) = false) := by
  obtain ⟨hwt, hcov, -⟩ := outcome_facts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') h hp hcl
  refine ⟨fun e he l s t hJ => ?_, fun e he q hJ => ?_⟩
  · rcases wordNodes_tablesIn_cases _ (tablesIn_plusD_outcome X r' h hp hcl) 0 0 e he with
      ⟨l', s', t', hJ', hl⟩ | ⟨q, hJ'⟩ | ⟨q, hJ'⟩ | ⟨q, hJ'⟩
    · rw [hJ] at hJ'
      cases hJ'
      exact hl
    all_goals (rw [hJ] at hJ'; cases hJ')
  · obtain ⟨more, hmore⟩ := evalProgram_eq_append (plusCatalogue X (routeBlocks X) (routeBanks X))
      (kitEvalData X (routeBlocks X) (routeBanks X)) (recordKit X r') r
    have hpb := portsBelow_of_mem_wordNodes _ _ 0 0
      (Record.plusWith_portsBelow (plusCatalogue X (routeBlocks X) (routeBanks X)) _ (recordKit X r') r hwt hcov) e he
    have hcap := capsOld_plusWith (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r hwt hcov
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) (kitWiresOld X (routeBlocks X) (routeBanks X))
      (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
      (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r) 0 0 e he
    have hok := hcap q hJ
    rw [hJ] at hpb
    rw [hmore, portWordAt_append ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram r.program) more hpb]
    exact railWord_eq_false_of_forall fun a ha => routeRail_oldName X (routeBlocks X) (routeBanks X) a (hok.2 a ha)

end Kit

end SymPlGH.Paper.Section14Record
