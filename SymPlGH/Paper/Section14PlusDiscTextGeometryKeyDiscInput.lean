module

public import SymPlGH.Paper.Section14PlusDiscFamilyConcrete
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyPlane
public import SymPlGH.Paper.Section14PlusDiscFamilyDetTree
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatD
public import SymPlGH.Paper.Section14RecordRotSidesPieces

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

include S in
/-- Obtain the correct marked disc table using the detached evaluator on the actual input. -/
theorem discTableC_exists :
    ∃ tp : Program SDiscCtx (List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) sctxBits (LTB _),
      discTableCorrect 𝐂 𝐊 (discLegCOf (Cp := Cp) X) (discGood 𝐊.arity) tp := by
  let tree := detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X)
  obtain ⟨_, _, ht⟩ := discRootTable_exists 𝐂𝐏 𝐊𝐏 (discExpansionP X) (discLegCP (Cp := Cp) X)
    (discLegCOf (Cp := Cp) X) (discLegCP_run X) datumIsWireP tree 𝐊.arity (discExpansionP_run X S)
    (fun a => datumIsWireP_run X Cp.tagPeriod a)
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  exact ⟨_, ht⟩

/-- The standard run leg supplies the counters of the expansion. -/
abbrev keyRunLegCP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature)
    LegCtxB compressBits :=
  runLegP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐂𝐏).letterOf 𝐊.arity (𝐂𝐏).letterOf_run

abbrev keyGapCP : Program (Input D) (List ℕ) (InputBits D) LNB :=
  gapPlanP 𝐂𝐏 (plusRecP X S) (discLegsP X S) (discLensP X S)

theorem keyGoodC (hmc : S.pieces.MapCosts) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    ∀ j e, r.exprs[j]? = some e → discGood 𝐊.arity
      ((keyCtxP (plusRecP X S) (discLensP X S) (keyGapCP X S) (discLegsP X S)).run x) j e := by
  obtain ⟨-, -, -, -, hi, -⟩ := S.pieces.outcome_spec h
  have hc := discCtxP_run X S hmc h
  intro j e he
  change discGood 𝐊.arity ((discCtxP X S).run x) j e
  rw [hc]
  refine ⟨?_, hi.backward⟩
  have hm := hi.fixedArity e (List.mem_of_getElem? he)
  cases e with
  | fixed t s g =>
    simp only at hm
    exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
  | fixedMap t s g =>
    simp only at hm
    exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
  | _ => trivial

end SymPlGH.Paper.Section14Record
