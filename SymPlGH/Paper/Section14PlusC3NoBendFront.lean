module

public import SymPlGH.Paper.Section14CompositeNoBendFront
public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14PlusDiscFamilyProgram

/-!
# The list of the fold at the root with seams has no wire of a port bent into the front (proof of Lemma 14.36)

The disc with seams of the root (`plusRunDisc'`) has no wire of a port bent into the front (`Disc.NoBendFront`,
Lemma 14.43): a wire of a port is bent by a construction (C1). So no key of the list of the fold at the root with seams
is a disc `Disc.bendFront` (`plusRunList'_ne_bendFront`), and no entry of the list has the tag `5` of such a disc
(`plusRunEntry'_tag_ne`): the entries of Rule 3 (Lemma 14.52) at the root with seams are bends and pairings.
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

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)


/-- **The disc with seams of the root has no wire of a port bent into the front.** -/
theorem plusRunDisc'_noBendFront (x : Input D) : (plusRunDisc' X S cands x).NoBendFront := by
  unfold plusRunDisc'
  split
  · trivial
  · rename_i r root _
    rcases h : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root with _ | Δ
    · trivial
    · exact Record.discAt'_noBendFront 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root h

/-- **No key of the list of the fold at the root with seams is a wire of a port bent into the front.** -/
theorem plusRunList'_ne_bendFront (x : Input D) {k : 𝐃𝐱 × List Step × (𝐎)} (hk : k ∈ plusRunList' X S cands x)
    (q : List Letter) (d : 𝐃𝐱) (xs : List Letter) : k.1 ≠ .bendFront q d xs := by
  obtain ⟨k1, k2, k3⟩ := k
  have hm := (mem_plusDiscList.mp hk).1
  exact Disc.NoBendFront.ne_bendFront (Disc.NoBendFront.family _ (plusRunDisc'_noBendFront X S cands x) _
    (mem_family_of_mem_discPruned _ _ _ hm)) q d xs

/-- **No key at a position of the list of the fold at the root with seams is a wire of a port bent into the front.** -/
theorem plusRunList'_getElem_ne_bendFront (x : Input D) {t : ℕ} (ht : t < (plusRunList' X S cands x).length)
    (q : List Letter) (d : 𝐃𝐱) (xs : List Letter) : ((plusRunList' X S cands x)[t]).1 ≠ .bendFront q d xs :=
  plusRunList'_ne_bendFront X S cands x (List.getElem_mem ht) q d xs

/-- **No entry of the list of the fold at the root with seams has the tag `5`** of a wire of a port bent into the
front. -/
theorem plusRunEntry'_tag_ne (x : Input D) {k : 𝐃𝐱 × List Step × (𝐎)} (hk : k ∈ plusRunList' X S cands x) :
    (plusRunEntry' X S cands x k).1.1 ≠ 5 := by
  obtain ⟨k1, k2, k3⟩ := k
  show discTag k1 ≠ 5
  cases k1 with
  | bendFront q d xs => exact absurd rfl (plusRunList'_ne_bendFront X S cands x hk q d xs)
  | «local» p lam b => cases lam <;> simp [discTag]
  | wrap => simp [discTag]
  | bend => simp [discTag]
  | pairing => simp [discTag]

/-- **No entry at a position of the list of the fold at the root with seams has the tag `5`.** -/
theorem plusRunEntry'_getElem_tag_ne (x : Input D) {t : ℕ} (ht : t < (plusRunList' X S cands x).length) :
    (plusRunEntry' X S cands x ((plusRunList' X S cands x)[t])).1.1 ≠ 5 :=
  plusRunEntry'_tag_ne X S cands x (List.getElem_mem ht)

end SymPlGH.Paper.Section14Record
