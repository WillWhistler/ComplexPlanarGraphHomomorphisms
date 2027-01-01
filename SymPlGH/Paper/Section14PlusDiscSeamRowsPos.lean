module

public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14PlusDiscGeomSeamRelW
public import SymPlGH.Paper.Section14PlusSeamWiresExist

/-!
# The wrap keys at the root with seams from those at the root (Lemma 14.36)

On every input with an outcome, the keys of the wraps of the disc with seams of the root are those of the disc of the
root, each position moved past the seams by `liftPos` from the root disc to the root disc with seams
(`plusRunWrapKeys'_pos`), for any program computing that move; at the candidate wires of the banks the wires of the
seams exist (`plusRunWrapKeys'_posH`).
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

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

/-- **The keys at the root with seams are those at the root, moved**, for a program `posP` of the move of positions
from the root disc to the root disc with seams. -/
theorem plusRunWrapKeys'_pos
    (hS : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → SeamWiresExist 𝐂 r.program cands)
    (hroot : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      (Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root).isSome)
    (posP : Program (List Step × Input D) (List Step) (prodBitEncoding stepsBits (InputBits D)) stepsBits)
    (hposP : ∀ p x, posP.run (p, x) = liftPos (plusRunDisc X S x) (plusRunDisc' X S cands x) p) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0 =
          (Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0).map fun e => (posP.run (e.1, x), e.2) := by
  intro x r root h Δ hΔ
  obtain ⟨Δ0, hΔ0⟩ := Option.isSome_iff_exists.mp (hroot x r root h)
  have e0 : plusRunDisc X S x = Δ0 := by simp only [plusRunDisc, h, hΔ0, Option.getD_some]
  have e1 : plusRunDisc' X S cands x = Δ := plusRunDisc'_eq X S cands h hΔ
  simp only [hposP, e0, e1]
  exact Record.wrapKeys'_eq_map 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands
    (Record.seamPartsRel_of 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands (hS x r root h)) hΔ hΔ0

/-- **The keys at the root with seams**, at the candidate wires of the banks, on a run with its parts. -/
theorem plusRunWrapKeys'_posH
    (posP : Program (List Step × Input D) (List Step) (prodBitEncoding stepsBits (InputBits D)) stepsBits)
    (hposP : ∀ p x, posP.run (p, x) =
      liftPos (plusRunDisc X H.concrete x) (plusRunDisc' X H.concrete (plusSeamCands X) x) p) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r root = some Δ →
        Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) root 0 =
          (Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0).map fun e => (posP.run (e.1, x), e.2) :=
  plusRunWrapKeys'_pos X H.concrete (plusSeamCands X) (fun _ r _ _ => plusSeamWiresExist X r.program)
    (fun x r root h => by rw [plusRunDisc_at X H h]; rfl) posP hposP

end SymPlGH.Paper.Section14Record
