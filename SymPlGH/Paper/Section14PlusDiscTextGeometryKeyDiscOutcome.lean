module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyDiscInput

/-! The concrete key program on the closed record of the run (Lemma 14.36). -/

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

/-- A single program computes the wrap keys of the plane at every outcome. -/
theorem discKeys_exists (hmc : S.pieces.MapCosts) :
    ∃ keysP : Program (Input D) KeyList (InputBits D) geomKeysBits,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          keysP.run x = Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0 := by
  obtain ⟨tp, ht⟩ := discTableC_exists X S
  refine ⟨keysPlaneP 𝐂𝐏 𝐊𝐏 datumIsWireP (discLegCP (Cp := Cp) X) (keyRunLegCP (Cp := Cp) X)
    (discLegCOf (Cp := Cp) X) (discLegCP_run X) (plusRecP X S) (plusDiscWsP X S) (discLensP X S)
    (keyGapCP X S) (discLegsP X S) tp, ?_⟩
  intro x r root h Δ hΔ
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
  obtain ⟨c, he⟩ := Option.isSome_iff_exists.mp (plusRoot_outcome X Cp.tagPeriod hi hp hc)
  have hflat := flatTops_flatD 𝐂 (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  rw [← hleg, ← hroot] at hΔ ⊢
  subst r
  exact keysPlaneP_run 𝐂𝐏 𝐊𝐏 datumIsWireP (discLegCP (Cp := Cp) X) (keyRunLegCP (Cp := Cp) X)
    (discLegCOf (Cp := Cp) X) (discLegCP_run X) (plusRecP X S) (plusDiscWsP X S) (discLensP X S)
    (keyGapCP X S) (discLegsP X S) tp (datumIsWireP_run X Cp.tagPeriod) ht
    x hi hs hn hw hl hgap (fun a => by rw [hL]; rfl) hg
    (runLegP_run_stdLegS 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐂𝐏).letterOf 𝐊.arity (𝐂𝐏).letterOf_run _ hi.fixedArity)
    he (routeBlocks X).wl rfl rfl (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    hp.covered hc hp.runs hflat hi.typed hi.exprLinear hlt hΔ

end SymPlGH.Paper.Section14Record
