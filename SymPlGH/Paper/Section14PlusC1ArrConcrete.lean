module

public import SymPlGH.Paper.Section14PlusC1ArrBody
public import SymPlGH.Paper.Section14PlusDiscFamilyBankRow
public import SymPlGH.Paper.Section14PlusDiscFamilyROffConcrete

/-!
# The arrangement code of a key of Rule 1 of the list of the keys, as a program (proof of Lemma 14.36)

At an outcome, at a row of the list of the keys whose disc is a construction (C1) with a local tensor in its port, the
items of the arrangement of its body (with no words at the discs and the legs) cut at bounded words are printed by one
program of the input and the row (`c1ArrItemsP_exists`): the row is converted to the index of its disc in the family
of the disc of the root, whose tokens are read off the tokens of the symbolic disc of the root.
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



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The cut items of the arrangement of the body of a key of Rule 1, as a program** of the input and the row of the
key in the list of the keys (Lemma 14.36): at an outcome, at a row whose disc is a construction (C1) with a local tensor
in its port, with no words at the discs and the legs, the items of the arrangement of its body cut at `N` letters and
`Dn` items. -/
theorem c1ArrItemsP_exists (N Dn : ℕ) :
    ∃ P : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters N Dn) (prodBitEncoding (InputBits D) NB)
        (arrItemsBits (𝐏).R.letters N Dn),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList X H.concrete x).length),
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)) (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList X H.concrete x)[t].1 = .local p (some l) b →
            P.run (x, t) = itemsClip (arrBodyItems 𝐂 r.program (𝐏).X.letterOf b) := by
  obtain ⟨toksP, htoks⟩ := discRootToks_exists X H.concrete H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  obtain ⟨jp, hj⟩ := plusFamilyRowP_exists X H
  refine ⟨arrItemsP (𝐏).R.letters N Dn (𝐂𝐏).letterOf (c1BodyToksP (toksP.comp (projectFirst _ _)) jp)
    ((windowsProgram N).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _))), ?_⟩
  intro x r root h t ht p l b hb
  have hΔ := plusRunDisc_at X H h
  obtain ⟨-, -, -, -, -, -, -, hrootEq, -⟩ := H.concrete.pieces.outcome_spec h
  have hrel := sDiscAt_nodeParts_rel (Cat := 𝐂) (K := 𝐊) (Record.discLeg 𝐂 𝐊 r) r r.rootNode
  rw [hrootEq, hΔ] at hrel
  rw [← hrootEq] at hrel
  obtain ⟨Δs, hΔs, hDR⟩ : ∃ Δs, sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊)
      (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode = some Δs ∧ DRel 𝐂 r.program Δs (plusRunDisc X H.concrete x) := by
    revert hrel
    cases sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
      r.rootNode with
    | none => intro hrel; exact hrel.elim
    | some Δs => intro hrel; exact ⟨Δs, rfl, hrel⟩
  have hfam := hj x r root h t ht
  rw [hb] at hfam
  exact c1ArrItemsP_run 𝐂 r.program (toksP.comp (projectFirst _ _)) jp (𝐂𝐏).letterOf
    ((windowsProgram N).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _))) (𝐏).X.letterOf
    (𝐂𝐏).letterOf_run (x, t) (by
      rw [Program.comp_run, Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h, windowsProgram_run])
    hDR (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs) rfl hfam

end SymPlGH.Paper.Section14Record
