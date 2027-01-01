module

public import SymPlGH.Paper.Section14PlusWrapFamilyKeyWord
public import SymPlGH.Paper.Section14PlusWrapFamilySide
public import SymPlGH.Paper.Section14PlusWrapOldNames
public import SymPlGH.Paper.Section14PlusWrapFamilyNodePerm

/-! # The permutation of a wrap at the side printed by its occurrence -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The summands: pairs of a lift and a block. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X H.concrete (plusOldLetter X)
/-- The entries of the list of the discs. -/
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : 𝐈𝐧)

local notation "𝐥𝐗" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐃" x:max => plusDgAt X (plusFoldText X H.concrete x)

set_option maxHeartbeats 4000000 in
/-- The program reads the actual direction of the key of this wrap. -/
theorem plusWrap_keySide {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (hne : Y ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) :
    (plusWrapSideOP X H.concrete).run (𝐈 x t ht) =
      (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev := by
  obtain ⟨-, -, -, hpath⟩ := plusWrap_keyWord X H h ht hk hne hkey
  have he : ((𝐈 x t ht).1.2.1.2.2.2.2.getD (0, [], 0)).2 = o := by
    simp only [hkey, Option.getD_some]
  let : Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks) :=
    ⟨(plusML X (routeTyping X) (concExtra X)).readingBlock⟩
  have hb := plusWrapSideOP_eq X H.concrete h (𝐈 x t ht) rfl (by rw [he]; exact hpath)
  rw [he] at hb
  exact hb

set_option maxHeartbeats 4000000 in
/-- The node permutation used for the station offsets is the permutation of the letters of the band
on the forward side, and its inverse on the dual side. -/
theorem plusWrap_hnode_at {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (hne : Y ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ((plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false →
      nodePerm (T := 𝐓𝐋) (𝐃 x) (𝐥𝐭 x) Yn = wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗)) ∧
    ((plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true →
      nodePerm (T := 𝐓𝐋) (𝐃 x) (𝐥𝐭 x) Yn = (wordPerm (𝐓𝐋𝐔).σ (Y.map 𝐥𝐗))⁻¹) := by
  obtain ⟨hw, hY, -, -⟩ := plusWrap_keyWord X H h ht hk hne hkey
  rw [nNodes_rd] at hY
  have hperm := plusWrap_hnode X H.concrete h hY _ hw (plusWrapEntry_node_old X H h ht hkey)
  have hD : 𝐃 x = Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r := by
    obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X H.concrete h
    rw [plusFoldText_eq X H.concrete h hE]
    rfl
  rw [plusWrap_keySide X H h ht hk hne hkey, hD, hperm]
  exact ⟨fun hb => by rw [hb]; rfl, fun hb => by rw [hb]; rfl⟩

set_option maxHeartbeats 4000000 in
/-- On either side the corresponding offset program prints the inner station's lift. -/
theorem plusWrap_inner_at {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (hne : Y ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ((plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false →
      (plusWrapOffP X H.concrete).run (𝐈 x t ht) =
        pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps)) ∧
    ((plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true →
      (plusWrapOffRP X H.concrete).run (𝐈 x t ht) =
        pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps)) := by
  let : Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks) :=
    ⟨(plusML X (routeTyping X) (concExtra X)).readingBlock⟩
  obtain ⟨hf, ht'⟩ := plusWrap_hnode_at X H h ht hk hne hkey
  exact ⟨fun hb => plusWrapOffP_inner X H.concrete h ht hk hkey (hf hb),
    fun hb => plusWrapOffRP_inner X H.concrete h ht hk hkey (ht' hb)⟩

end SymPlGH.Paper.Section14Record
