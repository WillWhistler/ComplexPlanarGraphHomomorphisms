module

public import SymPlGH.Paper.Section14PlusKeyDiscZ

/-!
# The letters of the front of a paired disc are lines at every lift (proof of Lemma 14.36, Rule 3 of the fold)

A pairing `.pairing da L Y R p` pairs the parts `Y Y^∨` of the front `L Y Y^∨ R` of the disc `da` it pairs, and its
own front is `L R`. So when the letters of the front of the pairing and the paired letters `Y` are old letters, so are
the letters of the front of `da` (`plusPair_inner_front_old`), and the letters of the front of the expansion at the key
of `da` are lines of `D⁺` at every lift (`plusPair_inner_lines`). At a key of the list of the fold the front of its disc
is of old letters (Lemma 14.43), so this holds for the paired disc of every pairing key of the list whose paired letters
are old (`plusPair_inner_lines_of_list`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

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

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

/-- **The front of a paired disc is of old letters** when the front of the pairing and the paired letters are: the front
`L Y Y^∨ R` of the paired disc has the letters of the front `L R` of the pairing, the letters `Y` and their duals. -/
theorem plusPair_inner_front_old {r₀ : Record} {k : PlusDiscKey X}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hv : k.1.Valid (𝐊 r₀))
    (hfk : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    ∀ a ∈ da.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames := by
  rw [hk] at hv hfk
  obtain ⟨-, hfr, -⟩ := hv
  rw [hfr]
  intro a ha
  have hLR : ∀ a ∈ Lw ++ Rw, a.1 ∈ (concreteCat X).oldNames := hfk
  simp only [List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact hLR a (List.mem_append_left _ ha)
  · exact hold a ha
  · unfold dualStr at ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact hold y hy
  · exact hLR a (List.mem_append_right _ ha)

set_option maxHeartbeats 4000000 in
/-- **The letters of the front of the expansion at the key of a paired disc are lines at every lift** (the premise on
the lines in Rule 3 of the fold of Lemma 14.36): at a key whose disc is the pairing `.pairing da Lw Y Rw pp`, with its
front and the paired letters `Y` of old letters, the letters of the front of the expansion at any key of `da` are lines
of `D⁺` at every lift. -/
theorem plusPair_inner_lines {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hfk : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) {k' : PlusDiscKey X} (hk' : k'.1 = da)
    (d : PlusDiscAtData X r₀ t) (hd : d.Valid hidt k') :
    ∀ a ∈ d.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a) := by
  have hf : ∀ a ∈ k'.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames := by
    rw [hk']
    exact plusPair_inner_front_old X hk hv hfk hold
  have hv' : k'.1.Valid (𝐊 r₀) := by
    rw [hk] at hv
    rw [hk']
    exact hv.1
  have hdk' : PartsDen (concreteCat X) r₀.program (k'.1.term (𝐊 r₀)) := by
    rw [hk] at hdk
    rw [hk']
    exact (partsDen_comp_iff.mp hdk).1
  have hvd := (plusKey_port_front X hidt h hdk' hv' d hd).2
  intro a ha l
  rw [hvd] at ha
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a
    (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) hf a ha)

set_option maxHeartbeats 4000000 in
/-- **The letters of the front of the paired disc of a pairing key of the list of the fold are lines at every lift**
(Lemma 14.43; the premise on the lines in Rule 3 of the fold of Lemma 14.36): at a key of the list of the fold of the
disc of parts `Δ` whose disc is the pairing `.pairing da Lw Y Rw pp` with `Y` of old letters, the letters of the front
of the expansion at the key of `da` at the position followed by `compL` and the same station are lines of `D⁺` at
every lift. -/
theorem plusPair_inner_lines_of_list (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hvΔ : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hfΔ : ∀ a ∈ Δ.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtData X r₀ t, d.Valid hidt (da, k.2.1 ++ [Step.compL], k.2.2)) :
    ∀ a ∈ hex'.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a) := by
  obtain ⟨hfk, hvk, -⟩ := partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hvΔ hfΔ hkl
  have hfam := mem_family_of_mem_plusDiscList hkl
  obtain ⟨hsub, -⟩ := Disc.family_sub (plusKinds (concreteCat X) r₀.program) Δ hvΔ _ hfam
  have hdk := partsDen_at_sub hdΔ hsub
  exact plusPair_inner_lines X hidt h hdk hvk hk hfk hold (k' := (da, k.2.1 ++ [Step.compL], k.2.2)) rfl
    hex'.choose hex'.choose_spec

end SymPlGH.Paper.Section14Record
