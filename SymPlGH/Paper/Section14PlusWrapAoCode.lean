module

public import SymPlGH.Paper.Section14PlusWrapQuery
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCodes

/-!
# The label of the bijection `a_o` is the code of the bijection (proof of Lemma 14.36, Rule 2 of the fold)

The set `{a_o = a}` of Rule 2 of the list of the fold is read at the key of the bijection `a_o` in the catalogue
(`aoKey`): on `Inv` its map is the code `plusCodeG` of the list of `a_o` (`plusKeyLab_aoKey_eq_codeG`), so the member
of the key at the code of `a` is the set of the tuples at which the list of `a_o` is `a`
(`plusKeyLab_aoKey_eq_codeG_iff`).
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth
local notation "𝐄𝐯" => (fun z : 𝒵 => List.ofFn (plusCodes (runWs X Cp r) hE z))
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words

variable {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hG : (𝐓𝐃).slotWidth ^ (plusSlotsL X).length ≤ r')

/-- **The label of the bijection `a_o` is the code of its list** (on `Inv`, at an occurrence on the path of its node,
for a key within the bound `K`): `plusCodeG` of any member `g` of the lists of the strings equal to the list of
`a_o`. -/
theorem plusKeyLab_aoKey_eq_codeG {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes) (ha : a ∈ (𝐃𝐠).path Y)
    (hk : (aoKey (Sl := 𝐒𝐥) (Y, a)).length ≤ K) {z : 𝒵} (hz : 𝐈𝐧𝐯 z) (g : plusGL X hmal hop)
    (hg : (g : Equiv.Perm 𝐆𝐒) = 𝐋𝐇 (plusOccValue X Cp r Y a (𝐄𝐯 z))) :
    plusKeyLab X r hE words hK (aoKey (Y, a)) z = plusCodeG X hmal hop hG g := by
  unfold plusKeyLab plusCodeG
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  refine finTupleCode_eq_of (by simp [aoKey, discSlotsL, plusSlotsL]) _ _ _ _ fun i => ?_
  have hi : (i : ℕ) < (discSlotsL (Sl := 𝐒𝐥)).length := by
    have := i.isLt; simpa [aoKey] using this
  have e : (aoKey (Sl := 𝐒𝐥) (Y, a)).get i = ((1, Y, a.1, a.2, 0), false, 0, (discSlotsL (Sl := 𝐒𝐥))[(i : ℕ)]) := by
    simp only [aoKey]
    exact List.getElem_map _
  rw [e, plusAtom_occ X r hE words hY ha _ hz, hg]
  rfl

/-- **The member of the key of `a_o` at the code of `g` is the set where the list of `a_o` is `g`.** -/
theorem plusKeyLab_aoKey_eq_codeG_iff {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes) (ha : a ∈ (𝐃𝐠).path Y)
    (hk : (aoKey (Sl := 𝐒𝐥) (Y, a)).length ≤ K) {z : 𝒵} (hz : 𝐈𝐧𝐯 z) (g g' : plusGL X hmal hop)
    (hg : (g : Equiv.Perm 𝐆𝐒) = 𝐋𝐇 (plusOccValue X Cp r Y a (𝐄𝐯 z))) :
    plusKeyLab X r hE words hK (aoKey (Y, a)) z = plusCodeG X hmal hop hG g' ↔ g = g' := by
  rw [plusKeyLab_aoKey_eq_codeG X r hE words hmal hop hK hG hY ha hk hz g hg]
  exact (plusCodeG_injective X hmal hop hG).eq_iff

end SymPlGH.Paper.Section14Record
