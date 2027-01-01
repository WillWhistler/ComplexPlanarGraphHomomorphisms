module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntryPort
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyDiscOutcome

/-! The pruned disc family on the closed record of the run (Lemma 14.36). -/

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


variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- **The entries of the pruned family at the outcome** (Lemma 14.36).
The old-name test and port bound depend only on the datum. The wrap keys are computed
for the same root and disc legs as the family. -/
theorem discEntriesC_exists :
    ∃ entriesP : Program (Input D) (List (DiscEntry (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D)
        (listBitEncoding (discEntryBits _)),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          entriesP.run x =
            (discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ).reverse.map
              (discEntryOf (Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0)) := by
  obtain ⟨keysP, hkeys⟩ := discKeys_exists X H.concrete H.mapCosts
  obtain ⟨entriesP, hentries⟩ := discEntries_exists X H.concrete H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
    (fun a => decide (a.1 ∈ 𝐂.oldNames)) (discOldLetterP X) (discOldLetterP_run X)
    keysP (plusPortBound X) (fun _ _ _ h _ hΔ => discEntryPort_le X H _ h hΔ)
  refine ⟨entriesP, ?_⟩
  intro x r root h Δ hΔ
  have hleaf : (readCapLeaf (A := SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))
      (fun a : Letter => decide (a.1 ∈ 𝐂.oldNames) = true)) =
      readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames) := by
    funext δ
    cases δ <;> simp [readCapLeaf]
  rw [hentries x r root h Δ hΔ, hkeys x r root h Δ hΔ, hleaf]


end SymPlGH.Paper.Section14Record
