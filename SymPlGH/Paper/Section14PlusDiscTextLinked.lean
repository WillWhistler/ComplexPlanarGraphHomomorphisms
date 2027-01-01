module

public import SymPlGH.Paper.Section14DiscP2Live
public import SymPlGH.Paper.Section14PlusColourCoords
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCoordCarriers
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# Every turn off the colour turns of the expansion along the disc of the root has a chain (Lemma 14.36, Lemma 14.55)

Every turn coordinate of a closed expression of `D⁺` is carried by a letter (`plus_exists_carrier`): a cup carries
the turns of the letters of its target, a read cap those of its source, and a table of `D⁺` with an entry its one
turn at the first letter of its target. At the expansion along the disc of the root of the closed record of an outcome
of the run, a turn coordinate that is no coordinate of a colour turn (`plusColourCoords`) is carried by a letter off
the colour wires; that letter is linked to a variable of the text (`p2_run`, Lemma 14.55), so the coordinate has a
chain (`plusDiscText_chain_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

attribute [local instance] Classical.propDecidable

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- **A leaf of a closed expression of `D⁺` carries each of its turn slots by a letter**: a cup by a letter of its
target, a read cap by a letter of its source, a table with an entry its one turn slot by the first letter of its
target. -/
theorem plus_leaf_carrier (ws : WordProgram) (o : ℕ) (e : CExpr (plusRD X R ex).signature)
    (hc : ∀ f g, e ≠ .comp f g) (ht : ∀ f g, e ≠ .tensor f g)
    (hE : (CExpr.expandVars (plusX X R ex) ws e).isSome) (tb : ℕ) :
    ∀ i < nTurns (plusX X R ex) ws (𝐜𝐮) e,
      ∃ x, (x, tb + i) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns e tb o := by
  intro i hi
  cases e with
  | cup q =>
      rw [nTurns_cup (plusX X R ex) ws (𝐜𝐮) q] at hi
      refine ⟨((runTgt ws (.cup (S := (plusRD X R ex).signature) q) o).getD i letDflt).1, ?_⟩
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq]
      exact ⟨i, by simp [runTgt, lettersAt]; omega, rfl, rfl⟩
  | cap q =>
      have hcap : nTurns (plusX X R ex) ws (𝐜𝐮) (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
        simp only [nTurns, wordCoords, turnCoords]
        exact readSlots_wordCapAt_length _ _ _ _ (by cases (portWordAt ws q) <;> simp [railWord])
      rw [hcap] at hi
      refine ⟨((runSrc ws (.cap (S := (plusRD X R ex).signature) q) o).getD i letDflt).1, ?_⟩
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq]
      exact ⟨i, by simp [runSrc, lettersAt]; omega, rfl, rfl⟩
  | table l s t =>
      simp only [CExpr.expandVars, Option.isSome_map] at hE
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hE
      have hn := plus_nTurns_table X R ex ws (𝐜𝐮) he'
      rw [hn] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨(o, (portWordAt ws s).length + 0), by simp [turnLetters, plusTabTurns]⟩
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)
  | occ k => exact absurd hi (by simp [nTurns, wordCoords])
  | read a => exact absurd hi (by simp [nTurns, wordCoords])
  | select ls => exact absurd hi (by simp [nTurns, wordCoords])
  | identity p => rw [nTurns_identity (plusX X R ex) ws (𝐜𝐮) p] at hi; omega

/-- **Every turn coordinate of a closed expression of `D⁺` is carried by a letter.** -/
theorem plus_exists_carrier (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    (hE : (CExpr.expandVars (plusX X R ex) ws c).isSome) :
    ∀ m < nTurns (plusX X R ex) ws (𝐜𝐮) c, ∃ x, (x, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0 := by
  intro m hm
  obtain ⟨x, hx⟩ := exists_turnLetter (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0
    (fun o' e he tb' i hi => plus_leaf_carrier X R ex ws o' e (not_comp_of_mem_leavesFrom c 0 he).1
      (not_comp_of_mem_leavesFrom c 0 he).2 (expands_of_mem_leavesFrom (plusX X R ex) ws c 0 hE _ he) tb' i hi) m hm
  rw [Nat.zero_add] at hx
  exact ⟨x, hx⟩

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (wsr ws : WordProgram)

/-- **A turn coordinate off the coordinates of the colour turns is carried only by letters off the colour wires.** -/
theorem not_colourTurnC_of_plusColourCoords {c : CExpr (plusRD X R ex).signature} {m : ℕ}
    (hm : m < (wordCoords ws (plusX X R ex) (plusWp X R ex ws) c).length)
    (hcol : plusColourCoords X R ex Cat wsr ws c ((wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)[m]) = false)
    {x₁ : ℕ × ℕ} (hx : (x₁, m) ∈ turnLetters (plusX X R ex) ws (𝐜𝐮) plusTabTurns c 0 0) :
    ¬ ColourTurnC Cat wsr c x₁ := by
  intro hc
  have h : plusColourCoords X R ex Cat wsr ws c ((wordCoords ws (plusX X R ex) (plusWp X R ex ws) c)[m]) = true :=
    decide_eq_true ⟨x₁, m, hx, hc, List.getElem?_eq_getElem hm⟩
  rw [hcol] at h
  exact Bool.false_ne_true h

end Plus

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The expansion along the disc of the root. -/
local notation "𝐜𝐜" => (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ) :)
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X 𝐑 𝐞𝐱) (plusWp X 𝐑 𝐞𝐱 (runWs X Cp r)) 𝐜𝐜

/-- **Every turn of the expansion along the disc of the root off the colour turns has a chain** (Lemma 14.55,
Lemma 14.36), at the closed record of an outcome of the run, read with the legs of its discs: at every turn
coordinate that is no coordinate of a colour turn, `plusChainAt` finds a chain from the reader of a variable of the
text. -/
theorem plusDiscText_chain_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ}
    (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ)
    (hE : (CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (runWs X Cp r) 𝐜𝐜).isSome) :
    ∀ m (hm : m < (𝐰𝐜).length),
      plusColourCoords X 𝐑 𝐞𝐱 𝐂 r.program (runWs X Cp r) 𝐜𝐜 ((𝐰𝐜)[m]) = false →
        (plusChainAt X 𝐑 𝐞𝐱 (runWs X Cp r) 𝐜𝐜 m).isSome := by
  intro m hm hcol
  obtain ⟨x₁, hx⟩ := plus_exists_carrier X 𝐑 𝐞𝐱 (runWs X Cp r) 𝐜𝐜 hE m hm
  have hnc := not_colourTurnC_of_plusColourCoords X 𝐑 𝐞𝐱 𝐂 r.program (runWs X Cp r) hm hcol hx
  exact plusChainAt_isSome hx (p2_run H h hΔ (𝐜𝐮) x₁ m hx hnc)

end Run

end SymPlGH.Paper.Section14Record
