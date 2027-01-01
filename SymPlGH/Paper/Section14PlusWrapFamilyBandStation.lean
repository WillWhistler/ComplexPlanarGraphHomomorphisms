module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandPos
public import SymPlGH.Paper.Section14PlusWrapFamilyBandSel
public import SymPlGH.Paper.Section14PlusWrapFamilyBandOwn
public import SymPlGH.Paper.Section14PlusWrapFamilyBandAny

/-!
# Lemma 14.36: the station of the wrapped disc of a wrap by a band through the matching of its key

At an entry of a closed record of the run that is a wrap by a band `Xs` whose key is the occurrence `o` of the node
`Y_n`, the image of the station `(ρ, c)` under the inverse of the matching of `Y_n` with the names `a_o` of `o` (when
`Xs` is the word of `Y_n`), or under the matching itself (when `Xs` is the reversed word of the duals), is the right
lift and the station of the wrapped disc at the front numbers of the right letters of the band (`bandInLift`,
`bandInStation`), when a turn carried by each letter of `o` stands at the coordinate of its right letter
(`plusWrapBand_station_false`, `plusWrapBand_station_true`; the identity of the selected words, Rule 2 of the proof
of Lemma 14.36, from `visMatch_symm_band_of_pos`, `visMatch_fwd_band_of_pos`, `plusWrap_bandWord_false`,
`plusWrap_bandWord_true`, `plusWrapBand_pos_false`, `plusWrapBand_pos_true`).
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
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul

local notation "𝐅𝐭" => plusFAt X S Cp₀ finite hcoupon words input (some ⟨r, t⟩)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐊𝐩" => plusKinds (concreteCat X) (Record.program r)
local notation "𝐰𝐫" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐥𝐗" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The lists of the leaves read in the bijections of the strings. -/
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)
/-- The names of the leaves. -/
local notation "𝐧𝐮" => plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))
/-- The right front of a wrap by the band `Xs` read off the front numbers. -/
local notation "𝐭𝐅" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusFrontVarNums X r t (plusRouteHid X r t) fv z (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - m)))

set_option maxHeartbeats 16000000

/-- **The station of the wrapped disc of a wrap by a band through the inverse matching of its key**: at a node `Y_n`
whose word is the band `Xs`, the image of `(ρ, c)` under the inverse of the matching of `Y_n` with the names `a_o` is
the right lift and the station of the wrapped disc at the front numbers of the right letters. -/
theorem plusWrapBand_station_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, false))
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ ς : 𝐎𝐟) (c : Fin (𝐌).blocks) {u : Word} {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗) fv)
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      fv.getD (Xs.length + (d.front (𝐊𝐩)).length + (Xs.length - 1 - j)) 0 = (𝐰𝐜)[m] ∧
      (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    ∀ Mch : (𝐅𝐭).StringMatch, (Mch.m Yn g z ς).symm (ρ, c) =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐅) ρ, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐅) ρ c) := by
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact visMatch_symm_band_of_pos (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (plusML_isLine_dual X (routeTyping X) (concExtra X)) Mch
    Yn g z ς ρ c _ (plusWrap_bandWord_false X S h hYn hword hold _)
    (plusWrapBand_pos_false X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ d fv hfront hcar)

/-- **The station of the wrapped disc of a wrap by a band through the matching of its key**: at a node `Y_n` whose
word read reversed with the duals is the band `Xs`, the image of `(ρ, c)` under the matching of `Y_n` with the names
`a_o` is the right lift and the station of the wrapped disc at the front numbers of the right letters. -/
theorem plusWrapBand_station_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program) {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, true))
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ ς : 𝐎𝐟) (c : Fin (𝐌).blocks) {u : Word} {χ : Term Letter 𝐀} (d : Disc Letter 𝐀) (fv : List ℕ)
    (hfront : PlusFrontVarsKinds X r t ρ (((Disc.wrap u Xs χ d).front (𝐊𝐩)).map 𝐥𝐗) fv)
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      fv.getD (Xs.length + (d.front (𝐊𝐩)).length + j) 0 = (𝐰𝐜)[m] ∧
      (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    ∀ Mch : (𝐅𝐭).StringMatch, Mch.m Yn g z ς (ρ, c) =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐅) ρ, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐅) ρ c) := by
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact visMatch_fwd_band_of_pos (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (plusML_isLine_dual X (routeTyping X) (concExtra X)) Mch
    Yn g z ς ρ c _ (plusWrap_bandWord_true X S h hYn hword hold _)
    (plusWrapBand_pos_true X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ d fv hfront hcar)


/-- The coordinates of the readers of the duals of the letters of the band at a cup standing at `p`. -/
local notation "𝐂𝐩" => fun m => offAt t.E p + (3 * (2 * Xs.length - 1 - m) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) Xs)))
/-- The right front of the band read off the numbers prescribed at those readers. -/
local notation "𝐭𝐏" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z ((𝐂𝐩) m))

/-- **The station of the wrapped disc of a wrap by a band at an own cup through the inverse matching of its key**: at a
cup `(Y_n, false)` standing at the position `p` of the compressed text, its read cup standing at the right lift `ρ`,
the image of `(ρ, c)` under the inverse of the matching of `Y_n` with the names of its own occurrence is the right lift
and the station of the wrapped disc at the numbers prescribed at the readers of the duals of the letters. -/
theorem plusWrapBand_station_ownAt_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p : List Step} {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program)
    (hp : compressedSub (runText X Cp r) p = some (.cup (Yn, false)))
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, false)) (hne : Xs ≠ [])
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn
      ([], encB (⟨compressedBase (runText X Cp r) p 0, 0, 0, false⟩ : OccBlock)) (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ ς : 𝐎𝐟) (c : Fin (𝐌).blocks) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) Xs)}
    {lab0 : Z → Expr.Labels G' rds t.E} {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) Xs) lab 1 t.E lab0 p W O ρ) :
    ∀ Mch : (𝐅𝐭).StringMatch, (Mch.m Yn g z ς).symm (ρ, c) =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐏) ρ, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐏) ρ c) := by
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact visMatch_symm_band_of_pos (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (plusML_isLine_dual X (routeTyping X) (concExtra X)) Mch
    Yn g z ς ρ c _ (plusWrap_bandWord_false X S h hYn hword hold _)
    (plusWrapBand_ownAt_false X S Cp₀ finite hcoupon h t words hpos hz hYn rfl hp hword hne hold g hg ρ hD)

/-- **The station of the wrapped disc of a wrap by a band at an own cup read along the dual side through the matching
of its key**: at a cup `(Y_n, true)` standing at the position `p` of the compressed text, its read cup standing at the
right lift `ρ`, the image of `(ρ, c)` under the matching of `Y_n` with the names of its own occurrence is the right lift
and the station of the wrapped disc at the numbers prescribed at the readers of the duals of the letters. -/
theorem plusWrapBand_station_ownAt_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p : List Step} {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program)
    (hp : compressedSub (runText X Cp r) p = some (.cup (Yn, true)))
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) (Yn, true)) (hne : Xs ≠ [])
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn
      ([], encB (⟨compressedBase (runText X Cp r) p 0, 0, 0, true⟩ : OccBlock)) (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρ ς : 𝐎𝐟) (c : Fin (𝐌).blocks) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) Xs)}
    {lab0 : Z → Expr.Labels G' rds t.E} {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) Xs) lab 1 t.E lab0 p W O ρ) :
    ∀ Mch : (𝐅𝐭).StringMatch, Mch.m Yn g z ς (ρ, c) =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐏) ρ, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐏) ρ c) := by
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact visMatch_fwd_band_of_pos (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (plusML_isLine_dual X (routeTyping X) (concExtra X)) Mch
    Yn g z ς ρ c _ (plusWrap_bandWord_true X S h hYn hword hold _)
    (plusWrapBand_ownAt_true X S Cp₀ finite hcoupon h t words hpos hz hYn rfl hp hword hne hold g hg ρ hD)


/-- The string of the key: the port word of its node on the side of its occurrence. -/
local notation "𝐗𝐨" => portWordAt (𝐰𝐫) (Yn, (Record.occOf 𝐂 𝐊 r o).rev)
/-- The coordinates of the readers of the duals of the letters of the band in the read cup. -/
local notation "𝐂𝐨" => fun m => offAt t.E p' + (3 * (2 * (portWordAt (𝐰) q).length - 1 -
  ((Record.occOf 𝐂 𝐊 r o).off + m)) + 2 + (1 + Expr.arity (wordCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) q))))
/-- The lift past the duals of the letters of the port of the cup before the occurrence. -/
local notation "𝐫𝐨" => leftLift (𝐓𝐋𝐔).σ ((((portWordAt (𝐰) q) ++ WordNode.dualWord (portWordAt (𝐰) q)).map (𝐥)).drop
  (2 * (portWordAt (𝐰) q).length - (Record.occOf 𝐂 𝐊 r o).off)) ρc
/-- The right front of the wrap read off the numbers prescribed at those readers. -/
local notation "𝐭𝐎" => frontOfNums ((𝐗𝐨).map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z ((𝐂𝐨) m))

/-- **The station of the wrapped disc of a wrap by a band through the inverse matching of its key, at any cup**: the
occurrence `o` of the key at the cup `q` standing at `p'` read as it stands, the read cup standing at the lift `ρc`,
the image of `(𝐫𝐨, c)` under the inverse of the matching of `Y_n` with the names of `o` is the right lift and the
station of the wrapped disc at the numbers prescribed at the readers of the duals of the letters. -/
theorem plusBandAny_station_false {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p' : List Step} {q : ℕ × Bool} (hp' : compressedSub (runText X Cp r) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (hYn : Yn < (𝐂).n0 r.program) (ho : o ∈ (𝐃𝐠).path Yn)
    (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (runText X Cp r) p' 0)
    (hbit : (Record.occOf 𝐂 𝐊 r o).rev = false)
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρc ς : 𝐎𝐟) (c : Fin (𝐌).blocks) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) q))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) q)) lab 1 t.E lab0 p' W O ρc) :
    ∀ Mch : (𝐅𝐭).StringMatch, (Mch.m Yn g z ς).symm (𝐫𝐨, c) =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐎) (𝐫𝐨), bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐎) (𝐫𝐨) c) := by
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact visMatch_symm_band_of_pos (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (plusML_isLine_dual X (routeTyping X) (concExtra X)) Mch
    Yn g z ς _ c _ (plusWrap_bandWord_false X S h hYn (by rw [hbit]) hold _)
    (plusBandAny_pos_false X S Cp₀ finite hcoupon h t words hpos hz hp' hYn ho hleaf hbit hold g hg ρc hD)

/-- **The station of the wrapped disc of a wrap by a band through the matching of its key, at any cup**: as
`plusBandAny_station_false`, for an occurrence read reversed, the image of `(𝐫𝐨, c)` under the matching of `Y_n`. -/
theorem plusBandAny_station_true {input : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run input).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {p' : List Step} {q : ℕ × Bool} (hp' : compressedSub (runText X Cp r) p' = some (.cup q)) {Yn : ℕ} {o : Occ}
    (hYn : Yn < (𝐂).n0 r.program) (ho : o ∈ (𝐃𝐠).path Yn)
    (hleaf : (Record.occOf 𝐂 𝐊 r o).leaf = compressedBase (runText X Cp r) p' 0)
    (hbit : (Record.occOf 𝐂 𝐊 r o).rev = true)
    (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames)
    (g : 𝐆𝐋) (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (ρc ς : 𝐎𝐟) (c : Fin (𝐌).blocks) {Z G' : Type} {rds : Fin (𝐔).letters → ℕ}
    {lab : Z → Expr.Labels G' rds (readCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) q))} {lab0 : Z → Expr.Labels G' rds t.E}
    {W : List (Fin (𝐔).letters)} {O : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ (readCup (𝐥) (𝐜𝐮) (portWordAt (𝐰) q)) lab 1 t.E lab0 p' W O ρc) :
    ∀ Mch : (𝐅𝐭).StringMatch, Mch.m Yn g z ς (𝐫𝐨, c) =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (𝐭𝐎) (𝐫𝐨), bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (𝐭𝐎) (𝐫𝐨) c) := by
  rw [plusFAt_some, plusFSome, dite_eq_left hpos]
  intro Mch
  exact visMatch_fwd_band_of_pos (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X))
    (plusML_dualLines X (routeTyping X) (concExtra X)) (plusML_isLine_dual X (routeTyping X) (concExtra X)) Mch
    Yn g z ς _ c _ (plusWrap_bandWord_true X S h hYn (by rw [hbit]) hold _)
    (plusBandAny_pos_true X S Cp₀ finite hcoupon h t words hpos hz hp' hYn ho hleaf hbit hold g hg ρc hD)

end SymPlGH.Paper.Section14Record
