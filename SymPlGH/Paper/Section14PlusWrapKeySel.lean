module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandPos
public import SymPlGH.Paper.Section14PlusWrapFoldKey
public import SymPlGH.Paper.Section14PlusWrapRawEffect

/-!
# Lemma 14.36: the selected word of the key of a wrap by a band is the word of the band with its right end numbers

At the key `(Y_n, o)` of a wrap by a band `Xs` the table of the band reads the selected word of `Y_n` with the names
`a_o`: forwards standing at `π_{Y_n} ρ` when the occurrence is ordinary, reversed and dualised standing at `ρ` when it
is a dual (`WrapNodes.keySelected`). Its letters are the letters of the band, since the word of `Y_n` is the band or its
dual (`plusNodeWord_word_run`), and its numbers are the numbers of the right ends of the band, since the numbers of the
selected word are the front numbers of the right letters (`plusWrapBand_pos_false_at`, `plusWrapBand_pos_true_at`).
So the list of the table is the selected word of the band (`plusWrapSel`).

* `plusWrap_keySel_false`, `plusWrap_keySel_true`: from the numbers of the selected word;
* `plusWrap_keySel_false_at`, `plusWrap_keySel_true_at`: **at a closed record of the run and a point of `Inv`**, with the
  right end numbers prescribed at the coordinates `Cf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- Pairing the images of a list with a list of numbers read off a second list. -/
theorem zip_map_eq_map_zip {α β γ : Type*} (f : β → α) (g : γ → ℕ) :
    ∀ (Xs : List β) (tR : List γ) (N : List ℕ), tR.length = Xs.length → N.length = Xs.length →
      (∀ j < Xs.length, N[j]? = tR[j]?.map g) → (Xs.map f).zip N = (Xs.zip tR).map fun xt => (f xt.1, g xt.2)
  | [], _, [], _, _, _ => by simp
  | [], _, _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | x :: Xs, t :: tR, n :: N, h1, h2, h => by
      have h0 := h 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h0
      simp only [List.map_cons, List.zip_cons_cons, h0, List.cons.injEq, true_and]
      exact zip_map_eq_map_zip f g Xs tR N (by simpa using h1) (by simpa using h2)
        fun j hj => by simpa using h (j + 1) (by simp; omega)

/-- The reversed pairs with the first entries moved. -/
theorem rev_zip_map {α : Type*} (dl : α → α) (Lw : List α) (N : List ℕ) (hl : Lw.length = N.length) :
    (Lw.zip N).reverse.map (Prod.map dl id) = (Lw.reverse.map dl).zip N.reverse := by
  rw [List.zip_map_left]
  congr 1
  exact List.reverse_zipWith hl

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

/-- The numbers of a selected word are its slot numbers. -/
theorem map_getElem?_posOf {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (sw : SelWord R) (j : ℕ) (hj : j < sw.length) : (sw.map fun s => s.2.val)[j]? = some (R.posOf sw j) := by
  simp [RecordDatum.posOf, List.getElem?_eq_getElem hj]

/-- The numbers of a typed selection are its slot numbers. -/
theorem map_getElem?_pos {n : ℕ} {readers : Fin n → ℕ} (tw : TSel readers) (j : ℕ) (hj : j < tw.length) :
    tw[j]?.map (fun s => s.2.val) = some (tw.pos j) := by
  simp [TSel.pos, List.getElem?_eq_getElem hj]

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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐰𝐫" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐰" => runWs X Cp r
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)
local notation "𝐧𝐮" => plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))
/-- The selected word of the key at the names `g` standing at `l`. -/
local notation "𝐬𝐞𝐥" l:max => stringSelOf (𝐃𝐠) 𝐥𝐯 𝐧𝐮 (𝐥𝐭 input) (plusSlotOfName X (𝐥𝐭 input))
  (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z l
/-- The list of the table of the key. -/
local notation "𝐤𝐬" side:max => WrapNodes.keySelected dualAt (𝐃𝐠) (𝐥𝐭 input) 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
  (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) z Yn side g ρ

variable {input : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run input).outcome = some (r, root))
  (t : PlusClosedText X Cp r) (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
  (z : PlusTextTuple X r t) {Yn : ℕ} (hYn : Yn < (𝐂).n0 r.program)
  (hold : ∀ l ∈ (𝐰𝐫).word Yn, l.1 ∈ (𝐂).oldNames) (g : 𝐆𝐋) (ρ : 𝐎𝐟) {Xs : List Letter} (tR : TSel (𝐫𝐝))
  (htR : tR.letters = Xs.map fun x => (𝐥) (dualLetter x))

include h hYn hold htR in
/-- **At an ordinary key the list of the table is the selected word of the band**, when the numbers of the selected
word of the key standing at `π_{Y_n} ρ` are the right end numbers `tR` of the band. -/
theorem plusWrap_keySel_false (hword : Xs = portWordAt (𝐰𝐫) (Yn, false))
    (hp : ∀ j < tR.length, (𝐓𝐃).posOf (𝐬𝐞𝐥 (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)) j = tR.pos j) :
    𝐤𝐬 false = plusWrapSel X Xs tR := by
  have hw := plusNodeWord_word_run X S h hYn hold
  have hX : ((𝐰𝐫).word Yn) = Xs := by rw [hword]; simp [portWordAt]
  rw [hX] at hw
  have htl : tR.length = Xs.length := by simpa [TSel.letters] using congrArg List.length htR
  have hn := WrapNodes.numbers_length (𝐃𝐠) (𝐥𝐭 input) dualAt 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
    (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)
  rw [hw] at hn
  replace hn := (List.length_map _).symm.trans hn
  simp only [WrapNodes.keySelected, Bool.false_eq_true, ↓reduceIte, WrapNodes.selected, hw]
  refine zip_map_eq_map_zip _ (fun s => s.2.val) Xs tR _ htl hn.symm fun j hj => ?_
  have hjs : j < (𝐬𝐞𝐥 (nodePerm (T := 𝐓𝐋) (𝐃𝐠) (𝐥𝐭 input) Yn * ρ)).length := by
    have := hn; unfold WrapNodes.numbers at this; rw [List.length_map] at this; omega
  unfold WrapNodes.numbers
  rw [map_getElem?_posOf _ j hjs, map_getElem?_pos tR j (by omega), hp j (by omega)]

include h hYn hold htR in
/-- **At a dual key the list of the table is the selected word of the band**, when the numbers of the selected word of
the key standing at `ρ` are the right end numbers `tR` of the band in the reversed order. -/
theorem plusWrap_keySel_true (hword : Xs = portWordAt (𝐰𝐫) (Yn, true))
    (hp : ∀ j < tR.length, (𝐓𝐃).posOf (𝐬𝐞𝐥 ρ) j = tR.pos (tR.length - 1 - j)) :
    𝐤𝐬 true = plusWrapSel X Xs tR := by
  have hw := plusNodeWord_word_run X S h hYn hold
  have hX : Xs.map 𝐥 = (((𝐰𝐫).word Yn).map 𝐥).reverse.map dualAt := by
    have e := plusNodeWord_dual_map X ((𝐰𝐫).word Yn)
    rw [hword]
    simp only [portWordAt, ↓reduceIte]
    exact e
  have htl : tR.length = Xs.length := by simpa [TSel.letters] using congrArg List.length htR
  have hXl : Xs.length = ((𝐰𝐫).word Yn).length := by rw [hword]; simp [portWordAt, WordNode.dualWord]
  have hn := WrapNodes.numbers_length (𝐃𝐠) (𝐥𝐭 input) dualAt 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
    (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z ρ
  rw [hw] at hn
  replace hn := (List.length_map _).symm.trans hn
  simp only [WrapNodes.keySelected, ↓reduceIte, WrapNodes.selected, hw]
  refine (rev_zip_map dualAt _ _ ((List.length_map _).trans hn)).trans ?_
  erw [← hX]
  have hnl : (WrapNodes.numbers (𝐃𝐠) (𝐥𝐭 input) 𝐥𝐯 𝐧𝐮 (plusSlotOfName X (𝐥𝐭 input))
      (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Yn g z ρ).length = Xs.length := by omega
  refine zip_map_eq_map_zip _ (fun s => s.2.val) Xs tR _ htl (List.length_reverse.trans hnl) fun j hj => ?_
  have hjs : Xs.length - 1 - j < (𝐬𝐞𝐥 ρ).length := by
    have := hn; unfold WrapNodes.numbers at this; rw [List.length_map] at this; omega
  rw [List.getElem?_reverse (by omega), hnl]
  unfold WrapNodes.numbers
  rw [map_getElem?_posOf _ _ hjs, map_getElem?_pos tR j (by omega), hp _ (by omega)]
  congr 2
  omega

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (runText X Cp r) 0 0
/-- The right front of a wrap by the band `Xs` read off the numbers prescribed at the coordinates `Cf`. -/
local notation "𝐭𝐂" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))

set_option maxHeartbeats 4000000 in
include h hYn hold in
/-- **At an ordinary key of a closed record of the run the list of the table is the selected word of the band** with
the right end numbers prescribed at the coordinates `Cf` (`plusWrapBand_pos_false_at`): at a point of `Inv`, an
occurrence `o` on the path of `Y_n` and the names `g = a_o`, for coordinates carrying the right letters. -/
theorem plusWrap_keySel_false_at {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn) (hword : Xs = portWordAt (𝐰𝐫) (Yn, false))
    (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf j) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse ρ) ((𝐥) (dualLetter Xs[j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf j = (𝐰𝐜)[m] ∧ (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    𝐤𝐬 false = plusWrapSel X Xs 𝐭𝐂 :=
  plusWrap_keySel_false X S Cp₀ finite hcoupon h t words hpos z hYn hold g ρ 𝐭𝐂 (frontOfNums_letters _ _) hword
    (plusWrapBand_pos_false_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ Cf hkind hcar)

set_option maxHeartbeats 4000000 in
include h hYn hold in
/-- **At a dual key of a closed record of the run the list of the table is the selected word of the band** with the
right end numbers prescribed at the coordinates `Cf` (`plusWrapBand_pos_true_at`). -/
theorem plusWrap_keySel_true_at {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z)
    {o : Occ} (ho : o ∈ (𝐃𝐠).path Yn) (hword : Xs = portWordAt (𝐰𝐫) (Yn, true))
    (hg : (g : Equiv.Perm 𝐆𝐒) = (𝐋𝐇) (plusOccValue X Cp r Yn o (List.ofFn (plusCodes (𝐰) t.hE z))))
    (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf (Xs.length - 1 - j)) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) ρ) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf (Xs.length - 1 - j) = (𝐰𝐜)[m] ∧ (blockLetter (𝐰𝐫) Yn (Record.occOf 𝐂 𝐊 r o) j, m) ∈ (𝐓𝐬)) :
    𝐤𝐬 true = plusWrapSel X Xs 𝐭𝐂 :=
  plusWrap_keySel_true X S Cp₀ finite hcoupon h t words hpos z hYn hold g ρ 𝐭𝐂 (frontOfNums_letters _ _) hword
    (plusWrapBand_pos_true_at X S Cp₀ finite hcoupon h t words hpos hz hYn ho hword hold g hg ρ Cf hkind hcar)

end SymPlGH.Paper.Section14Record
