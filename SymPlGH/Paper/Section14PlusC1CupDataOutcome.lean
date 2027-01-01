module

public import SymPlGH.Paper.Section14PlusC1CupDataMarked
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyDiscInput
public import SymPlGH.Paper.Section14PlusDiscKeyOutcome
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The data programs of the rows of the cups at the outcome of the run (Lemma 14.36)

With the table of the symbolic parts of the family with the seams printed by the capped fold of its marked nodes
(`discMarkedTableP_existsS`), the data programs of the rows of the cups, on the inputs, are right at every marked node of
the closed record of every outcome of the run (`cupData_outcome`), read with the legs of the discs and the candidate
wires of the seams of the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod

variable (S : Section14Concrete X Cp)

include S in
/-- **A table of the symbolic parts of the family with the seams, right at the marked nodes of the good contexts.** -/
theorem discTableCS_exists (cands : Bool → List Letter) :
    ∃ tp : Program SDiscCtx (List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) sctxBits (LTB _),
      discTableCorrectS 𝐂 𝐊 cands (discLegCOf (Cp := Cp) X) (discGood 𝐊.arity) tp := by
  set tree := detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X)
  have htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2) :=
    fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm
  set stepP := discStepPS cands (discLegCOf (Cp := Cp) X) (discExpansionP X) 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCP_run X) datumIsWireP tree 𝐊.arity
  obtain ⟨Ct, dt, ht⟩ := discMarkedTableP_existsS 𝐂 𝐊 cands (discLegCOf (Cp := Cp) X) stepP (discGood 𝐊.arity)
    (discExpansionP X)
    (discStepPS_spec cands (discLegCOf (Cp := Cp) X) (discExpansionP X) 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCP_run X) datumIsWireP tree 𝐊.arity (discExpansionP_run X S)
      (fun a => datumIsWireP_run X Cp.tagPeriod a) htree)
    (discExpansionP_run X S) (discStepPS_count cands (discLegCOf (Cp := Cp) X))
  exact ⟨_, ht⟩

/-- **The data programs of the rows of the cups are right at every marked node of the closed record of every outcome
of the run**, read with the legs of the discs and the candidate wires of the seams of the datum, with a table of the
family with the seams. -/
theorem cupData_outcome (hmc : S.pieces.MapCosts) :
    ∃ tp : Program SDiscCtx (List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) sctxBits (LTB _),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ i, i < r.exprs.length → keyMark r i = true →
          CupData 𝐂 𝐊 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) (plusRecP X S)
            (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X S) (𝐊.arity + 1) 5)
            (keyBodyAtP (keyTabInputP (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S) tp))
            (keyTracesAtP 𝐂𝐏 (plusRecP X S) (plusDiscWsP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S)
              (keyTabInputP (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S) tp))
            (keyChoiceAtP 𝐂𝐏 (plusRecP X S) (plusDiscWsP X S) (discLensP X S) (discLegsP X S)
              (keyTabInputP (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S) tp))
            (keyRotItemsP (plusRecP X S) (discLegsP X S))
            (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
              (discLegCP_run X) (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S))
            (portLeafP (discLensP X S) (keyTabInputP (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S) tp))
            (placePortP 𝐂𝐏 (plusRecP X S) (discLensP X S) (discLegsP X S)
              (keyTabInputP (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S) tp))
            (cupLenP 𝐂𝐏 (plusRecP X S) (discLensP X S)) (cupCloseP (plusRecP X S) (discLegsP X S)) i x
            (r.exprs.getD i (.cup 0)) := by
  obtain ⟨tp, ht⟩ := discTableCS_exists X S (plusSeamCands X)
  refine ⟨tp, ?_⟩
  intro x r root h
  have hr := plusRecP_run X S h
  obtain ⟨hc, -, -, -, hi, hp, -, hroot, hlt, -⟩ := S.pieces.outcome_spec h
  have hw := plusDiscWsP_run X S h
  have hg := keyGoodC X S hmc h
  have hs := S.pieces.outcome_tgtShape h
  have hleg : discLegCOf (Cp := Cp) X r = Record.discLeg 𝐂 𝐊 r :=
    discLegOfP_eq 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity r hi.fixedArity
  have hL : (discLegsP X S).run x = legsFrom 𝐊 r.program [] r.exprs := by
    rw [Program.comp_run, hr]
    exact S.fullLegsP_outcome hmc h
  have hl : (discLensP X S).run x = wordLens (𝐂.plusProgram r.program) := by
    rw [Program.comp_run, hw, wordLensProgram_run]
  have hgap := gapPlanP_run 𝐂𝐏 (plusRecP X S) (discLegsP X S) (discLensP X S) x 𝐊
    (by rw [hL, hr]) (by rw [hl, hr])
  have hn := below_nodup_outcome X Cp.tagPeriod hi hc
  have he := plusRoot_outcome X Cp.tagPeriod hi hp hc
  rw [← hleg]
  subst r
  exact cupData_marked 𝐂𝐏 𝐊𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (keyRunLegCP (Cp := Cp) X)
    (discLegCOf (Cp := Cp) X) (discLegCP_run X) (plusRecP X S) (plusDiscWsP X S) (discLensP X S)
    (keyGapCP X S) (discLegsP X S) tp (datumIsWireP_run X Cp.tagPeriod) ht
    x hi hs hn hw hl hgap (fun a => by rw [hL]; rfl) hg
    (runLegP_run_stdLegS 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐂𝐏).letterOf 𝐊.arity (𝐂𝐏).letterOf_run _ hi.fixedArity) he

end SymPlGH.Paper.Section14Record
