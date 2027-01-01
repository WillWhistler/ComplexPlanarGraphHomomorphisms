module

public import SymPlGH.Paper.Section14PlusDiscSeamChildVisit
public import SymPlGH.Paper.Section14PlusDiscOldPairs

/-!
# The kinds of the discs of the list at the root with seams (proof of Lemma 14.36)

Every pairing of the family with the seams is on old letters (`Record.partsAt'_oldPairs`), so no disc of the list of
the disc segment of the fold at the root with seams is a capped pairing of a colour readout: the readout marker is
false at every entry (`plusRunLeaf'_eq_false`), and the pruned family of the root is its family
(`plusRunDisc'_pruned_eq_family`). Every entry is a construction (C1) with or without a local tensor, a wrap, a bend,
a pairing of old letters whose paired disc is listed, or a bend of a wire into the front (`plusRunList'_kind`).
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
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)

section Generic

variable {W' A' : Type}

mutual
/-- **Where the marker is false at every disc of the family, the pruned family is the family.** -/
theorem discPrunedFamily_eq_family (leaf : Disc W' A' → Bool) :
    ∀ (Δ : Disc W' A'), (∀ e ∈ Δ.family, leaf e.1 = false) → discPrunedFamily leaf Δ = Δ.family
  | .local p none b, h => by
      simp only [discPrunedFamily, Disc.family]
      rw [bodyPrunedFamily_eq_family leaf b fun e he => h e (List.mem_cons_of_mem _ he)]
  | .local p (some l) b, h => by
      simp only [discPrunedFamily, Disc.family]
      rw [bodyPrunedFamily_eq_family leaf b fun e he =>
        h (e.1, Step.compR :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))]
  | .wrap p X chi d, h => by
      simp only [discPrunedFamily, Disc.family]
      rw [discPrunedFamily_eq_family leaf d fun e he =>
        h (e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))]
  | .bend x, _ => rfl
  | .pairing d L Y R pp, h => by
      have h0 : leaf (.pairing d L Y R pp) = false := h _ List.mem_cons_self
      simp only [discPrunedFamily, Disc.family, h0, Bool.false_eq_true, ite_false]
      rw [discPrunedFamily_eq_family leaf d fun e he =>
        h (e.1, Step.compL :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))]
  | .bendFront q d x, h => by
      simp only [discPrunedFamily, Disc.family]
      rw [discPrunedFamily_eq_family leaf d fun e he =>
        h (e.1, Step.compR :: Step.tens_l :: e.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))]

theorem bodyPrunedFamily_eq_family (leaf : Disc W' A' → Bool) :
    ∀ (b : Body W' A'), (∀ e ∈ b.family, leaf e.1 = false) → bodyPrunedFamily leaf b = b.family
  | .nil, _ => rfl
  | .disc d r, h => by
      simp only [bodyPrunedFamily, Body.family]
      rw [discPrunedFamily_eq_family leaf d fun e he =>
          h (e.1, Step.tens_l :: e.2) (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)),
        bodyPrunedFamily_eq_family leaf r fun e he =>
          h (e.1, Step.tens_r :: e.2) (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))]
  | .leg w r, h => by
      simp only [bodyPrunedFamily, Body.family]
      rw [bodyPrunedFamily_eq_family leaf r fun e he =>
        h (e.1, Step.tens_r :: e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)]
end

end Generic

local notation "𝐋" x => plusRunList' X H.concrete (plusSeamCands X) x

set_option maxHeartbeats 1800000 in
/-- **Every pairing of the disc with seams of the root is on old letters**, at every outcome. -/
theorem plusRunDisc'_oldPairs {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    (plusRunDisc' X H.concrete (plusSeamCands X) x).OldPairs (fun a : Letter => a.1 ∈ (𝐂).oldNames) := by
  obtain ⟨-, -, -, -, hinv, -, -, hroot, hlt, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  obtain ⟨Δ', hΔ', -⟩ := discAt'_root_closed H h
  rw [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hΔ']
  exact (Record.partsAt'_oldPairs 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X)
    (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X)) hinv.typed root hroot').1 Δ' hΔ'

/-- **No disc of the family of the root with seams is marked by the readout test**, at every outcome. -/
theorem plusRunDisc'_leaf_family {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∀ e ∈ (plusRunDisc' X H.concrete (plusSeamCands X) x).family, plusRunLeaf X e.1 = false := fun e he =>
  readCapLeaf_eq_false_of_oldPairs _
    (oldPairs_of_mem_family _ _ (plusRunDisc'_oldPairs X H h) e he)

/-- **The pruned family of the root with seams is its family**, at every outcome: no pairing is capped. -/
theorem plusRunDisc'_pruned_eq_family {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    discPrunedFamily (plusRunLeaf X) (plusRunDisc' X H.concrete (plusSeamCands X) x) =
      (plusRunDisc' X H.concrete (plusSeamCands X) x).family :=
  discPrunedFamily_eq_family _ _ (plusRunDisc'_leaf_family X H h)

/-- **No entry of the list at the root with seams is a capped pairing**: the readout marker is false at every entry,
at every outcome. -/
theorem plusRunLeaf'_eq_false {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ} (hi : i < (𝐋 x).length) :
    plusRunLeaf X (𝐋 x)[i].1 = false :=
  readCapLeaf_eq_false_of_mem_plusDiscList _ (plusRunDisc'_oldPairs X H h) (List.getElem_mem hi)

/-- **The kinds of the entries of the list at the root with seams**, at every outcome: every entry is a construction
(C1) without a local tensor (tag 0) or with one (tag 1), a wrap (tag 2), a bend (tag 3), a pairing of old letters, not
capped (tag 4), or a wire of the port bent into the front (tag 5). -/
theorem plusRunList'_kind {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ} (hi : i < (𝐋 x).length) :
    (∃ p b, (𝐋 x)[i].1 = .local p none b) ∨ (∃ p l b, (𝐋 x)[i].1 = .local p (some l) b) ∨
      (∃ p Y chi d, (𝐋 x)[i].1 = .wrap p Y chi d) ∨ (∃ Y, (𝐋 x)[i].1 = .bend Y) ∨
      (∃ d L Y R pp, (𝐋 x)[i].1 = .pairing d L Y R pp ∧ (∀ a ∈ Y, a.1 ∈ (𝐂).oldNames) ∧
        plusRunLeaf X (𝐋 x)[i].1 = false) ∨
      (∃ q d Y, (𝐋 x)[i].1 = .bendFront q d Y) := by
  have hleaf := plusRunLeaf'_eq_false X H h hi
  have hold : ((𝐋 x)[i].1).OldPairs (fun a : Letter => a.1 ∈ (𝐂).oldNames) := by
    have hm := (mem_plusDiscList.mp (List.getElem_mem hi)).1
    exact oldPairs_of_mem_family _ _ (plusRunDisc'_oldPairs X H h) _
      (mem_family_of_mem_discPruned _ _ _ hm)
  generalize (𝐋 x)[i].1 = δ at hleaf hold
  cases δ with
  | «local» p lam b => cases lam with
    | none => exact .inl ⟨p, b, rfl⟩
    | some l => exact .inr (.inl ⟨p, l, b, rfl⟩)
  | wrap p Y chi d => exact .inr (.inr (.inl ⟨p, Y, chi, d, rfl⟩))
  | bend Y => exact .inr (.inr (.inr (.inl ⟨Y, rfl⟩)))
  | pairing d L Y R pp => exact .inr (.inr (.inr (.inr (.inl ⟨d, L, Y, R, pp, rfl, hold.2, hleaf⟩))))
  | bendFront q d Y => exact .inr (.inr (.inr (.inr (.inr ⟨q, d, Y, rfl⟩))))

/-- **A pairing of the list at the root with seams is not capped**: tag 4 has the readout marker false. -/
theorem plusRunList'_tag4_leaf {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {i : ℕ} (hi : i < (𝐋 x).length)
    (_ht : discTag (𝐋 x)[i].1 = 4) : plusRunLeaf X (𝐋 x)[i].1 = false :=
  plusRunLeaf'_eq_false X H h hi

end SymPlGH.Paper.Section14Record
