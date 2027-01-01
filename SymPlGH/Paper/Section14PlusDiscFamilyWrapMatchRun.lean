module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapMatchPlus
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapMatchCarrier
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlotName
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDt
public import SymPlGH.Paper.Section14PlusWrapQuery

/-!
# The inverse matching and occurrence name at an actual wrap (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The slot width of the expansion. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slot of a fixed slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The operation of the datum. -/
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The Mal'tsev property of the operation. -/
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The operation preserves the family. -/
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The bijections of the strings. -/
local notation "𝐆" => plusG X 𝐡𝐦 𝐡𝐟
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
/-- The list of a bijection of the strings. -/
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
/-- The summands: pairs of a lift and a block. -/
local notation "𝛀" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The visible classes, and none. -/
local notation "𝐊𝐜" => Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes)
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The letters of the names. -/
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
/-- The chosen block. -/
local notation "𝐜₀" => Classical.arbitrary (Fin (plusML X (routeTyping X) (concExtra X)).blocks)
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The letters of the nodes are line letters. -/
local notation "𝐡𝐱" => plusLineLetterOf_isLine X S (plusOldLetter X) (plusOldLetter_isLine X)

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐚" => (𝐥) (dualLetter x)
local notation "𝐨" => leftLift (𝐓𝐋𝐔).σ [(𝐚)] ρ
local notation "𝐅" => plusStrG X S Cp₀ finite hcoupon input r t words hpos
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
local notation "𝐯" => plusOccValue X Cp r Y xo (List.ofFn (plusCodes (𝐰) t.hE z))

set_option maxHeartbeats 6000000

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- A line leaf of the run is read at its actual letter. -/
theorem plusWrapMatch_letter {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) {Y : ℕ} {x : Letter}
    (hletter : (𝐰).getD Y .empty = .letter x.1 x.2)
    (hx : ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l ((𝐥) x))) : (𝐥𝐭) input Y = (𝐥) x := by
  have he : plusLetterOf X (Cp := Cp) r Y = (𝐥) x := by
    unfold plusLetterOf
    change (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (nodeLetter ((𝐰).getD Y .empty)) = _
    rw [hletter]
    rfl
  exact (plusLineLetterOf_outcome X S (plusOldLetter X) h Y (he.symm ▸ hx)).trans he

/-- The occurrence identifies the number of the dual reader. It suffices to identify
its sort and number at a turn carried by that occurrence. -/
theorem plusWrapMatch_run {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    (hO : PlusOneStart X (𝐰) (𝐜𝐭)) {m : ℕ} (hm : m < (𝐰𝐜).length)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (𝐯))
    (Mch : (𝐅).StringMatch) (ς : 𝐎𝐟) (x : Letter)
    (hletter : (𝐰).getD Y .empty = .letter x.1 x.2) (hx : ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l ((𝐥) x)))
    (ρ : 𝐎𝐟) (c : Fin (𝐌).blocks) (j : Fin ((𝐫𝐝) (𝐚)))
    {b : Fin (𝐓𝐃).letters} (hk : (𝐓𝐋𝐔).kindAt 1 t.E (𝐰𝐜)[m] = .reader b)
    (hs : (𝐓𝐃).letterSort b = (𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (𝐨) (𝐚)))
    (hj : j.val = (plusRouteHid X r t z (𝐰𝐜)[m]).val) :
    ∃ c₂, (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐨) (𝐚) j] c = some c₂ ∧
      (Mch.m Y g z ς).symm (ρ, c) = ((𝐨), c₂) := by
  obtain ⟨a, ha, hlt, hname⟩ := plusWrapSlot_name X S h t words (fun s => ⟨0, hpos s⟩)
    (plusZeroSl X) hO hm hY hlab hxo hcar hz
  have he : (g • (𝐅).nu Y z) =
      (⟨(𝐓𝐃).letterSort a, ⟨(plusRouteHid X r t z (𝐰𝐜)[m]).val, hlt⟩⟩ : 𝐆𝐒) := by
    change (g : Equiv.Perm 𝐆𝐒) ((𝐅).nu Y z) = _
    rw [hg]
    exact hname
  have hty := plusWrap_carrier_sort t.hE hm hcar ha hk
  apply plusWrapMatch_symm X Mch hY g z ς x (plusWrapMatch_letter X S h hletter hx) ρ c j
  · change (g • (𝐅).nu Y z).1 = _
    rw [he]
    exact hty.trans hs
  · change (g • (𝐅).nu Y z).2.val = _
    rw [he]
    exact hj.symm


end SymPlGH.Paper.Section14Record
