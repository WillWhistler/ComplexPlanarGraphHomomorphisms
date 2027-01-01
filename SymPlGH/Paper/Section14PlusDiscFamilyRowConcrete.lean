module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowAll
public import SymPlGH.Paper.Section14PlusDiscFamilyRowIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyRowFind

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

/-- Index of a row by position and station, with the length as the absent value. -/
def plusRunIndex (x : Input D) : List Step → (𝐎) → ℕ :=
  plusRowIdx (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x)

theorem plusRunStations_nodup (x : Input D) (d : 𝐃𝐱) (p : List Step) :
    (plusRunStations X S x d p).Nodup :=
  reachedAt_nodup 𝐓𝐋𝐔 𝐌 _

theorem plusRunIndex_get (x : Input D) (i : ℕ) (hi : i < (plusRunList X S x).length) :
    plusRunIndex X S x (plusRunList X S x)[i].2.1 (plusRunList X S x)[i].2.2 = i :=
  plusRowIdx_get _ _ _ (plusRunStations_nodup X S x) i hi

theorem plusRunIndex_mem {x : Input D} {d : 𝐃𝐱} {p : List Step} {ω : 𝐎}
    (hm : (d, p, ω) ∈ plusRunList X S x) :
    ∃ hi : plusRunIndex X S x p ω < (plusRunList X S x).length,
      (plusRunList X S x)[plusRunIndex X S x p ω] = (d, p, ω) :=
  plusRowIdx_mem _ _ _ (plusRunStations_nodup X S x) hm

/-- A reached child at a nonempty path suffices to prove the row bound.
This includes a hole of a local tensor below an absorbed pairing. -/
theorem plusRunIndex_child_lt {x : Input D} {i : ℕ} (hi : i < (plusRunList X S x).length)
    {d : 𝐃𝐱} {q : List Step} {ω : 𝐎} (hq : q ≠ [])
    (hm : (d, (plusRunList X S x)[i].2.1 ++ q, ω) ∈ plusRunList X S x) :
    plusRunIndex X S x ((plusRunList X S x)[i].2.1 ++ q) ω < i :=
  plusRowIdx_child_lt _ _ _ (plusRunStations_nodup X S x) hi hq hm

theorem plusRunIndex_root (x : Input D) :
    plusRunIndex X S x [] (1, (𝐌).readingBlock) =
      plusRootPos (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x) (1, (𝐌).readingBlock) := by
  have h₀ := plusRunStations_base X
  rw [← plusRunStations_root X S x] at h₀
  have h := plusRunIndex_get X S x _ (plusRootPos_lt _ _ _ h₀)
  unfold plusRunList at h
  rw [plusDiscList_rootPos _ _ _ h₀] at h
  exact h

/-- The same lookup program works inside an arbitrary input context. -/
theorem plusRunIndex_run {I : Type} {eI : BitEncoding I}
    (ep : Program I (List (DiscEntry 𝐏 × (𝐎))) eI
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (pp : Program I (List Step) eI stepsBits) (op : Program I (𝐎) eI (finTypeBits _))
    (y : I) (x : Input D) (he : ep.run y = (plusRunList X S x).map (plusRunEntry X S x)) :
    (rowFindP ep pp op).run y = plusRunIndex X S x (pp.run y) (op.run y) := by
  rw [rowFindP_run, he, List.map_map]
  rfl

end SymPlGH.Paper.Section14Record
