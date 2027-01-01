module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapMatchRun
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlotRun

/-!
# The actual string matching of a wrap and the right front position (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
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


local notation "𝐅𝐭" => plusFAt X S Cp₀ finite hcoupon words input (some ⟨r, t⟩)
local notation "𝐌𝐭" => plusMAt X S Cp₀ finite hcoupon words input (some ⟨r, t⟩)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐊𝐩" => plusKinds (concreteCat X) (Record.program r)
local notation "𝐢" => [x].length + (d.front (𝐊𝐩)).length
local notation "𝐣" => plusFrontVarNums X r t (plusRouteHid X r t) fv z (𝐢) (𝐚)

/-- Inverse matching for a prescribed number read at a turn of the actual occurrence.
The sort and number may be taken from a different turn if the two readings agree. -/
theorem plusWrapMatch_at {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode)
    {m : ℕ} (hm : m < (𝐰𝐜).length)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (𝐯))
    (x : Letter)
    (hletter : (𝐰).getD Y .empty = .letter x.1 x.2) (hx : ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l ((𝐥) x)))
    (ρ : 𝐎𝐟) (c : Fin (𝐌).blocks) (j : Fin ((𝐫𝐝) (𝐚)))
    {b : Fin (𝐓𝐃).letters} (hk : (𝐓𝐋𝐔).kindAt 1 t.E (𝐰𝐜)[m] = .reader b)
    (hs : (𝐓𝐃).letterSort b = (𝐓𝐃).letterSort ((𝐓𝐋𝐔).lo (𝐨) (𝐚)))
    (hj : j.val = (plusRouteHid X r t z (𝐰𝐜)[m]).val) :
    ∀ Mch : (𝐅𝐭).StringMatch, ∃ c₂, (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐨) (𝐚) j] c = some c₂ ∧
      (Mch.m Y g z (𝐨)).symm (ρ, c) = ((𝐨), c₂) := by
  have hpos := plusPosAt_of_inv X t words hz
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact plusWrapMatch_run X S Cp₀ finite hcoupon h t words hpos (plusOneStart_holds X S h ⟨_, _, t.hE⟩)
    hm hY hlab hxo hcar hz g hg Mch (𝐨) x hletter hx ρ c j hk hs hj

/-- For the right front coordinate of the wrap, the inverse of the matching on the full text
has exactly the block and lift used by the row identity. -/
theorem plusWrapMatch_front {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode)
    {m : ℕ} (hm : m < (𝐰𝐜).length)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (𝐯))
    (x : Letter)
    (hletter : (𝐰).getD Y .empty = .letter x.1 x.2) (hx : ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l ((𝐥) x)))
    (ρ : 𝐎𝐟) (c : Fin (𝐌).blocks)
    {u : Word} {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u [x] χ d).front (𝐊𝐩)).map (𝐗).letterOf) fv)
    (hcoord : fv.getD (𝐢) 0 = (𝐰𝐜)[m]) :
    ∃ c₂, (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐨) (𝐚) (𝐣)] c = some c₂ ∧
      ((𝐌𝐭).m Y g z (𝐨)).symm (ρ, c) = ((𝐨), c₂) := by
  have hpos := plusPosAt_of_inv X t words hz
  have hk := plusWrapSlot_kind X r t ρ x d fv hfront hm hcoord
  have hj := plusWrapSlot_val X r t ρ x d fv hfront hm hcoord words (fun s => ⟨0, hpos s⟩) hz
  exact plusWrapMatch_at X S Cp₀ finite hcoupon h t words hm hY hlab hxo hcar hz g hg
    x hletter hx ρ c (𝐣) hk rfl hj (𝐌𝐭)


end SymPlGH.Paper.Section14Record
