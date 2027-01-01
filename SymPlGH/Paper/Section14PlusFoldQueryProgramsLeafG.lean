module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsGroup
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsTrans
public import SymPlGH.Paper.Section14MovingNamesClause

/-!
# The lists of the leaves as bijections of the strings (proof of Lemma 14.36)

The transitions of the ribbons of `D⁺` at the lists of the leaves are fixed words in the leaves of the root
(`plusTrV_pairWord`); so at a point of `Inv` they are bijections of the strings. The lists of the leaves read in the
group of the bijections of the strings (`plusLvG`, the unit where a list is none) have the same transitions at the
points of `Inv` (`plusLvG_trV`), hence the same bijections of the slots (`plusLvG_bSlot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

/-- **The transitions of the ribbons at the lists of the leaves are fixed words in the leaves of the root**, at every
closed record of the run. -/
theorem plusTrV_pairWord {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y k : ℕ) :
    PairWord 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃))
      (fun y => (𝐃𝐠).trV (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) Y k) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hcov := hplus.covered
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hcov hlt ⟨hs, ht⟩
  have hE' : ∃ (E' : Σ u v, OExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature u v) (ps' : List ℕ),
      CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) = some (E', ps') := ⟨_, ps, hE⟩
  have hpassT := concTablesPass X (Cp := Cp) r (Option.isSome_iff_exists.mpr ⟨_, hE⟩)
  have hleafU := concLeafU X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
  have hspec : ∀ X' C', X' < (concreteCat X).n0 r.program →
      0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r X' →
      Record.chainOfF (concreteCat X) (recordKit X Cp.tagPeriod) r X' = some C' →
      Record.ChainSpec (concreteCat X) (recordKit X Cp.tagPeriod) r X' C' :=
    fun X' C' hX hL => (Record.chainOfF_spec htr hcov hcl hplus.runs hflat hX hL).1 C'
  have hm := trV_leafValsF_mem (K := 𝐊) (hτ := concHτ X) (code := textLabelCode (𝐓𝐃)) htr hcov hpassT hleafU hE' hspec Y k
  have e : (fun y => (𝐃𝐠).trV (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) Y k) =
      (𝐃𝐠).trV (leafValsF 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃))) Y k := by
    funext y
    exact RibbonDiagram.trV_map (Pi.evalMonoidHom (fun _ : List (Fin (textLabelCount (𝐓𝐃))) => 𝔊) y)
      (leafValsF 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃))) Y k
  rw [e]
  exact hm

variable {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
  (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth

/-- **The lists of the leaves read in the group of the bijections of the strings**: the list when it lies there, the
unit otherwise. -/
def plusLvG (z : 𝒵) (ℓ : ℕ) : plusG X hmal hop :=
  if h : plusLv X r hE z ℓ ∈ plusG X hmal hop then ⟨_, h⟩ else 1

include S in
/-- **At a point of `Inv` the lists read in the group have the transitions of the lists.** -/
theorem plusLvG_trV {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z) (Y k : ℕ) :
    (𝐃𝐠).trV (fun ℓ => (plusLvG X hmal hop r hE z ℓ : 𝔊)) Y k = (𝐃𝐠).trV (plusLv X r hE z) Y k := by
  by_cases hv : Y < (concreteCat X).n0 r.program ∧ k < (Record.descR 𝐂 𝐊 r Y).length
  · rw [trV_rd _ hv.1 hv.2, trV_rd _ hv.1 hv.2]
    have hmem : plusLv X r hE z (jointCode Y k) ∈ plusG X hmal hop := by
      have hw := plusPairWord_mem X hmal hop r hE words (lemma_14_54_ML3_words X S h) (plusTrV_pairWord X S h Y k) hz
      rw [trV_rd _ hv.1 hv.2] at hw
      exact hw
    simp [plusLvG, hmem]
  · rw [trV_rd_of_not _ hv, trV_rd_of_not _ hv]

include S in
/-- **At a point of `Inv` the lists read in the group give the bijections of the slots.** -/
theorem plusLvG_bSlot {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z) (Y c ch : ℕ) :
    ((𝐃𝐠).bSlot (plusLvG X hmal hop r hE z) Y c ch).val = (𝐃𝐠).bSlot (plusLv X r hE z) Y c ch := by
  rw [← RibbonDiagram.bSlot_congr _ (plusLvG_trV X S hmal hop r hE words h hz)]
  exact (RibbonDiagram.bSlot_map (plusG X hmal hop).subtype (plusLvG X hmal hop r hE z) Y c ch).symm

end SymPlGH.Paper.Section14Record
