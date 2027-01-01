module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilyRowZero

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

variable (S : Section14Concrete X Cp)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
variable {c : ℕ} (s₀ : Fin c)
  (p : Program (Input D) (List (FoldDiscEntry c)) (InputBits D) (listBitEncoding (foldDiscEntryBits c)))

/-- The fold sees one zero entry per station of the empty bend when there is no outcome. -/
def plusRunFoldP :
    Program (Input D) (List (FoldDiscEntry c)) (InputBits D) (listBitEncoding (foldDiscEntryBits c)) :=
  ifProgram (plusHasTextP X S) p
    (constant _ _ (List.replicate (reachedAt 𝐓𝐋𝐔 𝐌 1).length (FoldDiscEntry.zero s₀)))

theorem plusRunFoldP_some {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusRunFoldP X S s₀ p).run x = p.run x := by
  rw [plusRunFoldP, ifProgram_run, plusHasTextP_run, plusFoldText_isSome, h]
  rfl

theorem plusRunFoldP_none {x : Input D} (h : (S.pieces.run x).outcome = none) :
    (plusRunFoldP X S s₀ p).run x =
      List.replicate (plusRunList X S x).length (FoldDiscEntry.zero s₀) := by
  simp only [plusRunFoldP, ifProgram_run, plusHasTextP_run, plusFoldText_isSome, h,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, constant_run, plusRunList_none X S h, List.length_map]

theorem plusRunFoldP_length
    (hlen : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      (p.run x).length = (plusRunList X S x).length) (x : Input D) :
    ((plusRunFoldP X S s₀ p).run x).length = (plusRunList X S x).length := by
  rcases h : (S.pieces.run x).outcome with _ | ⟨r, root⟩
  · rw [plusRunFoldP_none X S s₀ p h, List.length_replicate]
  · rw [plusRunFoldP_some X S s₀ p h]
    exact hlen x r root h

end SymPlGH.Paper.Section14Record
