module

public import SymPlGH.Paper.Section14PlusDiscKeyOutcome
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The keys of the disc with the seams of the root of the outcome, as a program on the inputs (Lemma 14.36)

At every outcome `(r, root)` of the run a program prints the tokens (`keyTok`) of the keys `Record.discKeys'` of the
disc of the node `root` of the family with the seams, the maps of rotated forms keyed by `rotDiscKeysS` with the
counters `seamCtrA`, `seamCtrI` at the seams (`discKeysTokP_exists`), in particular with the candidate wires
`plusSeamCands` (`plusDiscKeysTokP_exists`). The program is the capped fold of three templates per node below the
root (`keysDP`, `discKeysTokP_fold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (TB)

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
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod

variable (S : Section14Concrete X Cp)

/-- **The tokens of the keys of the disc with the seams of the root of the outcome, as a program on the inputs**
(Lemma 14.36): at every outcome `(r, root)` of the run it prints the tokens (`keyTok`) of the keys `Record.discKeys'`
of the disc of the node `root` of the family with the seams, the maps of rotated forms keyed by `rotDiscKeysS` with
the counters `seamCtrA`, `seamCtrI` at the seams. -/
theorem discKeysTokP_exists (hmc : S.pieces.MapCosts) (cands : Bool → List Letter) :
    ∃ keysP : Program (Input D) (List CToken) (InputBits D) TB,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        keysP.run x = (Record.discKeys' 𝐂 𝐊 cands r
          (rotDiscKeysS 𝐂 r.program (Record.discLeg 𝐂 𝐊 r) 𝐊 (r.exprLegs 𝐊) seamCtrA seamCtrI) root).map keyTok := by
  obtain ⟨keysP, h⟩ := discKeysTokP_fold X S hmc cands
  exact ⟨keysP, fun x r root hx => by rw [h x r root hx]; rfl⟩

/-- **The tokens of the keys of the disc with the seams of the root of the outcome**, with the candidate wires
`plusSeamCands` of the seams. -/
theorem plusDiscKeysTokP_exists (hmc : S.pieces.MapCosts) :
    ∃ keysP : Program (Input D) (List CToken) (InputBits D) TB,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        keysP.run x = (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r
          (rotDiscKeysS 𝐂 r.program (Record.discLeg 𝐂 𝐊 r) 𝐊 (r.exprLegs 𝐊) seamCtrA seamCtrI) root).map keyTok :=
  discKeysTokP_exists X S hmc (plusSeamCands X)

end SymPlGH.Paper.Section14Record
