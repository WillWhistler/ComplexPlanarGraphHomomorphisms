module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffList
public import SymPlGH.Paper.Section14PlusDiscFamilyROffPerm
public import SymPlGH.Paper.Section14PlusDiscFamilyROffStations
public import SymPlGH.Paper.Section14PlusDiscFamilyEntryConcrete

/-! The stations of the pruned disc family on the closed record of the run (Lemma 14.36). -/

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



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The right offsets at an outcome**, in lockstep with the entries of the pruned family. -/
theorem discROff_exists :
    ∃ p : Program (Input D) (List (Equiv.Perm 𝐕)) (InputBits D) (listBitEncoding (finTypeBits _)),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          p.run x =
            (discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ).reverse.map
              fun e => pathOffset (plusRootStepLift X r (Δ.term (plusKinds 𝐂 r.program))) e.2 := by
  obtain ⟨toksP, htoks⟩ := discRootToks_exists X H.concrete H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  let perm := rOffPermP 𝐓𝐋𝐔 (plusDataAt X 𝐑 𝐞𝐱).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run
  refine ⟨rOffListP toksP (plusDiscWsP X H.concrete) (discOldLetterP X) (perm false) (perm true), ?_⟩
  intro x r root h Δ hΔ
  obtain ⟨-, -, -, -, -, -, -, hrootEq, -⟩ := H.concrete.pieces.outcome_spec h
  have hrel := sDiscAt_nodeParts_rel (Cat := 𝐂) (K := 𝐊) (Record.discLeg 𝐂 𝐊 r) r r.rootNode
  rw [hrootEq, hΔ] at hrel
  rw [← hrootEq] at hrel
  obtain ⟨Δs, hΔs, hDR⟩ : ∃ Δs, sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊)
      (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode = some Δs ∧ DRel 𝐂 r.program Δs Δ := by
    revert hrel
    cases sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
      r.rootNode with
    | none => intro hrel; exact hrel.elim
    | some Δs => intro hrel; exact ⟨Δs, rfl, hrel⟩
  have hleaf : (readCapLeaf (A := SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))
      (fun a : Letter => decide (a.1 ∈ 𝐂.oldNames) = true)) =
      readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames) := by
    funext δ
    cases δ <;> simp [readCapLeaf]
  rw [← hleaf]
  refine rOffListP_run toksP (plusDiscWsP X H.concrete) (discOldLetterP X) (perm false) (perm true)
    𝐂 r.program _ (𝐓𝐋𝐔).σ (discOldLetterP_run X) ?_ ?_ x hDR (p2_run_facts H h hΔ).2.2.2.1.valid
    (htoks x r root h Δs hΔs) (plusDiscWsP_run X H.concrete h)
  · exact fun w => rOffPermP_run 𝐓𝐋𝐔 (plusDataAt X 𝐑 𝐞𝐱).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run false _ w
  · intro w
    rw [rOffDual, dualStr_eq]
    exact rOffPermP_run 𝐓𝐋𝐔 (plusDataAt X 𝐑 𝐞𝐱).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run true _ w

end SymPlGH.Paper.Section14Record
