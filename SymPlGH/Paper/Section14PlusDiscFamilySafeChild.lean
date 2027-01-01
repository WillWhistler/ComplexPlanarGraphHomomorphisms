module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilySafeRows
public import SymPlGH.Paper.Section14PlusDiscFamilySafePieces

/-! A strict child of the actual run is earlier exactly at its reached stations. -/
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



/-- An index below the current row represents a real station. The converse
uses the occurrence of the disc in the pruned tree, not its station. -/
theorem safeC1Child_iff {x : Input D} {i : ℕ} (hi : i < (plusRunList X S x).length)
    {d : 𝐃𝐱} {q : List Step} (hq : q ≠ [])
    (hd : (d, (plusRunList X S x)[i].2.1 ++ q) ∈ discPrunedFamily (plusRunLeaf X) (plusRunDisc X S x))
    (ω : 𝐎) :
    let p := (plusRunList X S x)[i].2.1 ++ q
    plusRunIndex X S x p ω < i ↔
      ω.1 = pathOffset (plusRunStepLift X S x) p ∧ (𝐓𝐋𝐔).Reached (𝐌) ω.1 ω.2 := by
  intro p
  rw [← mem_reachedAt]
  refine ⟨fun h => ?_, fun h => plusRunIndex_child_lt X S hi hq (mem_plusDiscList.mpr ⟨hd, h⟩)⟩
  have hlt : ((plusRunList X S x).map Prod.snd).idxOf (p, ω) < ((plusRunList X S x).map Prod.snd).length := by
    rw [List.length_map]
    exact h.trans hi
  obtain ⟨⟨δ, pos⟩, hm, e⟩ := List.mem_map.mp (List.idxOf_lt_length_iff.mp hlt)
  change pos = (p, ω) at e
  subst pos
  exact (mem_plusDiscList.mp hm).2

/-- Thus the guard on each actual direction index is exactly the reach test. -/
theorem safeC1Child_dir_iff {x : Input D} {i : ℕ} (hi : i < (plusRunList X S x).length)
    {d : 𝐃𝐱} {q : List Step} (hq : q ≠ [])
    (hd : (d, (plusRunList X S x)[i].2.1 ++ q) ∈ discPrunedFamily (plusRunLeaf X) (plusRunDisc X S x))
    (ω : 𝐎) (B : ℕ) {r : ℕ} (κ : Fin r) :
    let p := (plusRunList X S x)[i].2.1 ++ q
    plusDirIdx B (plusRunIndex X S x p ω) κ < plusDiscIdx (r := r) B i ↔
      ω.1 = pathOffset (plusRunStepLift X S x) p ∧ (𝐓𝐋𝐔).Reached (𝐌) ω.1 ω.2 := by
  intro p
  rw [safeC1Dir_lt_iff]
  exact safeC1Child_iff X S hi hq hd ω

/-- Applying any code function to the guarded dependencies returns the
genuine child's code at every actually visited slot. -/
theorem safeC1Child_code {x : Input D} {i : ℕ} (hi : i < (plusRunList X S x).length)
    {d : 𝐃𝐱} {q : List Step} (hq : q ≠ [])
    (hd : (d, (plusRunList X S x)[i].2.1 ++ q) ∈ discPrunedFamily (plusRunLeaf X) (plusRunDisc X S x))
    (ω : 𝐎) (hoff : ω.1 = pathOffset (plusRunStepLift X S x) ((plusRunList X S x)[i].2.1 ++ q))
    (hr : (𝐓𝐋𝐔).Reached (𝐌) ω.1 ω.2)
    {j : ℕ} {cand : List ℕ}
    (hj : cand[j]? = some (plusRunIndex X S x ((plusRunList X S x)[i].2.1 ++ q) ω))
    {α : Type} (code : ℕ → α) (dflt : α) :
    ((safeC1Row i cand).map code).getD j dflt =
      code (plusRunIndex X S x ((plusRunList X S x)[i].2.1 ++ q) ω) :=
  safeC1Row_code hj ((safeC1Child_iff X S hi hq hd ω).mpr ⟨hoff, hr⟩) code dflt


end SymPlGH.Paper.Section14Record
