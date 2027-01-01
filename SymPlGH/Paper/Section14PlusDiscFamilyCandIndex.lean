module

public import SymPlGH.Paper.Section14PlusDiscFamilyCand
public import SymPlGH.Paper.Section14PlusDiscFamilySafeChild

/-! Exact candidate slots at the entries of the actual disc fold (Lemma 14.36). -/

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


variable {I : Type} {eI : BitEncoding I}
    (ep : Program I (List (DiscEntry 𝐏 × (𝐎))) eI
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
    (pathsP : Program I (List (List Step)) eI (listBitEncoding stepsBits))

/-- Every occurrence at a given position in the actual list carries its path
offset. Thus the projected lookup also distinguishes all stations of a disc. -/
theorem rawC1RowP_plus (y : I) (x : Input D)
    (he : ep.run y = (plusRunList X S x).map (plusRunEntry X S x)) :
    (rawC1RowP ep pathsP).run y = rawC1Row (pathsP.run y) (fun p b =>
      plusRunIndex X S x p (pathOffset (plusRunStepLift X S x) p, b)) := by
  rw [rawC1RowP_run, he, List.map_map]
  apply congrArg (rawC1Row (B := (𝐌).blocks) (pathsP.run y))
  funext p b
  have h : ∀ a ∈ (plusRunList X S x).map Prod.snd,
      a.2.1 = pathOffset (plusRunStepLift X S x) a.1 := by
    intro a ha
    obtain ⟨⟨d,q,ω⟩,hm,rfl⟩ := List.mem_map.mp ha
    exact ((mem_reachedAt 𝐓𝐋𝐔 𝐌).mp (mem_plusDiscList.mp hm).2).1
  have ht := rawC1Row_idx (pathOffset (plusRunStepLift X S x)) _ h p b
  rw [List.map_map] at ht
  exact ht

theorem rawC1RowP_plus_slot (y : I) (x : Input D)
    (he : ep.run y = (plusRunList X S x).map (plusRunEntry X S x))
    {j : ℕ} {p : List Step} (hj : (pathsP.run y)[j]? = some p) (ω : 𝐎)
    (hoff : ω.1 = pathOffset (plusRunStepLift X S x) p) :
    ((rawC1RowP ep pathsP).run y)[j * (𝐌).blocks + ω.2.val]? = some (plusRunIndex X S x p ω) := by
  rw [rawC1RowP_plus X S ep pathsP y x he, rawC1Row_get _ hj ω.2, ← hoff]

/-- At a reached child the guarded row contains the actual direction code. -/
theorem rawC1RowsP_plus_code (tp : Program I ℕ eI NB) (y : I) (x : Input D)
    (he : ep.run y = (plusRunList X S x).map (plusRunEntry X S x))
    (hi : tp.run y < (plusRunList X S x).length)
    {d : 𝐃𝐱} {q : List Step} (hq : q ≠ [])
    (hd : (d, (plusRunList X S x)[tp.run y].2.1 ++ q) ∈
      discPrunedFamily (plusRunLeaf X) (plusRunDisc X S x))
    {j : ℕ} (hj : (pathsP.run y)[j]? = some ((plusRunList X S x)[tp.run y].2.1 ++ q))
    (ω : 𝐎)
    (hoff : ω.1 = pathOffset (plusRunStepLift X S x) ((plusRunList X S x)[tp.run y].2.1 ++ q))
    (hr : (𝐓𝐋𝐔).Reached (𝐌) ω.1 ω.2)
    {r : ℕ} (v : Fin r) {α : Type} (code : ℕ → α) (dflt : α) :
    ((((safeC1RowsP tp (rawC1RowsP ep pathsP r)).run y).getD v.val []).map code).getD
        (j * (𝐌).blocks + ω.2.val) dflt =
      code (plusRunIndex X S x ((plusRunList X S x)[tp.run y].2.1 ++ q) ω) := by
  rw [rawC1RowsP_safe]
  exact safeC1Child_code X S hi hq hd ω hoff hr
    (rawC1RowP_plus_slot X S ep pathsP y x he hj ω hoff) code dflt


end SymPlGH.Paper.Section14Record
