module

public import SymPlGH.Paper.Section14PlusWrapKeyTab
public import SymPlGH.Paper.Section14PlusWrapKeySel

/-!
# Lemma 14.36: the table of the band of a wrap at the data of its letters

The table of the band of the wrap of an entry (`plusWrapKeyTabP`) at the data of the letters of a band
(`plusWrapOuter`, `plusWrapReadB`) is, at a closed record of the run and a point of `Inv`, the effect of the selected
word of the band (`plusWrapSel`): the key of the entry is read at `a_o(z)`, and the list of the table is the word of the
band with the numbers of its right ends (`plusWrap_keySel_false_at`, `plusWrap_keySel_true_at`).

* `plusWrapBandTabP`: the table at the data of the letters;
* `plusWrapBandTabP_run_false`, `plusWrapBandTabP_run_true`: **the table is the effect of the selected word of the
  band**, at an ordinary and at a dual key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace SymPlGH.Paper.StepsDiscs

/-- The numbers of a front depend only on the numbers at its positions. -/
theorem frontOfNums_eq_of_nums {n : ℕ} {readers : Fin n → ℕ} :
    ∀ (ls : List (Fin n)) (f f' : ℕ → ∀ a, Fin (readers a)), (∀ m < ls.length, f m = f' m) →
      frontOfNums ls f = frontOfNums ls f'
  | [], _, _, _ => rfl
  | a :: w, f, f', h => by
      change (⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1))) = ⟨a, f' 0 a⟩ :: frontOfNums w (fun k => f' (k + 1))
      rw [h 0 (by simp), frontOfNums_eq_of_nums w _ _ fun m hm => h (m + 1) (by simp; omega)]

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

open SymPlGH.Paper.StepsDiscs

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
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
/-- The lifts. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The entries of the list of the discs. -/
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
/-- The input of a query. -/
local notation "𝐐" => (Input D × ℕ) × List (Fin 𝐝)
/-- The encoding of the input of a query. -/
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))
/-- The letters of the names. -/
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
/-- The letters of the nodes, read as line letters. -/
local notation "𝐥𝐭" => plusLineLetterOf X S (plusOldLetter X)
/-- The lists of the leaves read in the bijections of the strings. -/
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)
/-- The names of the leaves. -/
local notation "𝐧𝐮" => plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) {U : Type} [Fintype U] [DecidableEq U] (upd : U → PlusWrapRawR X → U)

/-- **The table of the band of the wrap of the entry of a query at the data of its letters**: `plusWrapKeyTabP` at the
dual letters, the lift of the inside moved by a letter and its dual (`plusWrapOuter`) and the data of a letter read at
the lift of its inside (`plusWrapReadB`). -/
def plusWrapBandTabP : Program 𝐐 (WrapEffect 𝐎𝐟 U) 𝐐𝐁 (finTypeBits _) :=
  plusWrapKeyTabP X S Cp₀ finite hcoupon ep e₀ dualAt (plusWrapOuter X) (plusWrapReadB X) upd

variable {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
  (t : PlusClosedText X Cp r) (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
  {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) (tq : ℕ)

local notation "𝐰𝐫" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (runText X Cp r) 0 0
/-- The key of the occurrence of the string of the entry `tq`. -/
local notation "𝐤" => (plusWrapKeyDP X).run ((tq, (ep.run x).getD tq e₀), x)
/-- The right lift of the station of the entry `tq`. -/
local notation "𝛒" => ((ep.run x).getD tq e₀).2.1
/-- The right front of the band read off the numbers prescribed at the coordinates `Cf`. -/
local notation "𝐭𝐂" => frontOfNums (Xs.map fun x => (𝐥) (dualLetter x))
  (fun m => plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m))

set_option maxHeartbeats 4000000 in
include h hz hpos in
/-- **At an ordinary key the table of the band is the effect of the selected word of the band** (Rule 2 of the proof
of Lemma 14.36): at a closed record of the run, a point of `Inv` and an entry whose key `(Y_n, o)` is an ordinary
occurrence on the path of `Y_n` whose word is the band `Xs` of old letters, the table at the query is the effect of
the letters of the band with the right end numbers prescribed at coordinates `Cf` carrying the right letters. -/
theorem plusWrapBandTabP_run_false (hY : (𝐤).1 < (𝐃𝐠).nNodes) (ho : ((𝐤).2.1, (𝐤).2.2) ∈ (𝐃𝐠).path (𝐤).1)
    (hside : (plusWrapSideOP X S).run ((tq, (ep.run x).getD tq e₀), x) = false)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) ((𝐤).1, false))
    (hold : ∀ l ∈ (𝐰𝐫).word (𝐤).1, l.1 ∈ (concreteCat X).oldNames) (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf j) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse 𝛒) ((𝐥) (dualLetter Xs[j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf j = (𝐰𝐜)[m] ∧ (blockLetter (𝐰𝐫) (𝐤).1 (Record.occOf 𝐂 𝐊 r ((𝐤).2.1, (𝐤).2.2)) j, m) ∈ (𝐓𝐬)) :
    (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ upd).run ((x, tq), List.ofFn z) =
      WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) upd (plusWrapSel X Xs 𝐭𝐂) := by
  have hYn : (𝐤).1 < (concreteCat X).n0 r.program := by rw [← nNodes_rd]; exact hY
  rw [plusWrapBandTabP, plusWrapKeyTabP_run X S Cp₀ finite hcoupon ep e₀ dualAt (plusWrapOuter X)
    (plusWrapReadB X) upd h t words hpos hz tq (fun b => EvenDatumCore.dualAt_dualAt b) hY ho, hside]
  congr 1
  exact plusWrap_keySel_false_at X S Cp₀ finite hcoupon h t words hpos hYn hold _ 𝛒 hz ho hword
    (plusAOcc_coe X S Cp₀ finite hcoupon h t words hz _ _ _) Cf hkind hcar

set_option maxHeartbeats 4000000 in
include h hz hpos in
/-- **At a dual key the table of the band is the effect of the selected word of the band** (Rule 2 of the proof of
Lemma 14.36), with the right end numbers prescribed at coordinates `Cf` carrying the right letters. -/
theorem plusWrapBandTabP_run_true (hY : (𝐤).1 < (𝐃𝐠).nNodes) (ho : ((𝐤).2.1, (𝐤).2.2) ∈ (𝐃𝐠).path (𝐤).1)
    (hside : (plusWrapSideOP X S).run ((tq, (ep.run x).getD tq e₀), x) = true)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) ((𝐤).1, true))
    (hold : ∀ l ∈ (𝐰𝐫).word (𝐤).1, l.1 ∈ (concreteCat X).oldNames) (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf (Xs.length - 1 - j)) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) 𝛒) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf (Xs.length - 1 - j) = (𝐰𝐜)[m] ∧
        (blockLetter (𝐰𝐫) (𝐤).1 (Record.occOf 𝐂 𝐊 r ((𝐤).2.1, (𝐤).2.2)) j, m) ∈ (𝐓𝐬)) :
    (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ upd).run ((x, tq), List.ofFn z) =
      WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) upd (plusWrapSel X Xs 𝐭𝐂) := by
  have hYn : (𝐤).1 < (concreteCat X).n0 r.program := by rw [← nNodes_rd]; exact hY
  rw [plusWrapBandTabP, plusWrapKeyTabP_run X S Cp₀ finite hcoupon ep e₀ dualAt (plusWrapOuter X)
    (plusWrapReadB X) upd h t words hpos hz tq (fun b => EvenDatumCore.dualAt_dualAt b) hY ho, hside]
  congr 1
  exact plusWrap_keySel_true_at X S Cp₀ finite hcoupon h t words hpos hYn hold _ 𝛒 hz ho hword
    (plusAOcc_coe X S Cp₀ finite hcoupon h t words hz _ _ _) Cf hkind hcar

set_option maxHeartbeats 4000000 in
include h hz hpos in
/-- **At an ordinary key the table of the band is the effect of the selected word of the band with the right end
numbers `F`**, when the numbers prescribed at the coordinates `Cf` are `F` at the letters of the band. -/
theorem plusWrapBandTabP_sel_false (hY : (𝐤).1 < (𝐃𝐠).nNodes) (ho : ((𝐤).2.1, (𝐤).2.2) ∈ (𝐃𝐠).path (𝐤).1)
    (hside : (plusWrapSideOP X S).run ((tq, (ep.run x).getD tq e₀), x) = false)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) ((𝐤).1, false))
    (hold : ∀ l ∈ (𝐰𝐫).word (𝐤).1, l.1 ∈ (concreteCat X).oldNames) (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf j) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).take (j + 1)).reverse 𝛒) ((𝐥) (dualLetter Xs[j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf j = (𝐰𝐜)[m] ∧ (blockLetter (𝐰𝐫) (𝐤).1 (Record.occOf 𝐂 𝐊 r ((𝐤).2.1, (𝐤).2.2)) j, m) ∈ (𝐓𝐬))
    (F : ℕ → ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
    (hF : ∀ m < Xs.length, plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m) = F m) :
    (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ upd).run ((x, tq), List.ofFn z) =
      WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) upd
        (plusWrapSel X Xs (frontOfNums (Xs.map fun x => (𝐥) (dualLetter x)) F)) := by
  rw [plusWrapBandTabP_run_false X S Cp₀ finite hcoupon ep e₀ upd h t words hpos hz tq hY ho hside hword hold Cf
    hkind hcar, frontOfNums_eq_of_nums _ _ _ (fun m hm => hF m (by simpa using hm))]

set_option maxHeartbeats 4000000 in
include h hz hpos in
/-- **At a dual key the table of the band is the effect of the selected word of the band with the right end numbers
`F`**, when the numbers prescribed at the coordinates `Cf` are `F` at the letters of the band. -/
theorem plusWrapBandTabP_sel_true (hY : (𝐤).1 < (𝐃𝐠).nNodes) (ho : ((𝐤).2.1, (𝐤).2.2) ∈ (𝐃𝐠).path (𝐤).1)
    (hside : (plusWrapSideOP X S).run ((tq, (ep.run x).getD tq e₀), x) = true)
    {Xs : List Letter} (hword : Xs = portWordAt (𝐰𝐫) ((𝐤).1, true))
    (hold : ∀ l ∈ (𝐰𝐫).word (𝐤).1, l.1 ∈ (concreteCat X).oldNames) (Cf : ℕ → ℕ)
    (hkind : ∀ j (hj : j < Xs.length), (𝐓𝐋𝐔).kindAt 1 t.E (Cf (Xs.length - 1 - j)) = .reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ
        ((Xs.map fun x => (𝐥) (dualLetter x)).reverse.drop j) 𝛒) ((𝐥) (dualLetter Xs[Xs.length - 1 - j]))))
    (hcar : ∀ j < Xs.length, ∃ m, ∃ hm : m < (𝐰𝐜).length,
      Cf (Xs.length - 1 - j) = (𝐰𝐜)[m] ∧
        (blockLetter (𝐰𝐫) (𝐤).1 (Record.occOf 𝐂 𝐊 r ((𝐤).2.1, (𝐤).2.2)) j, m) ∈ (𝐓𝐬))
    (F : ℕ → ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
    (hF : ∀ m < Xs.length, plusPresNum (𝐰) t.hE (plusRouteHid X r t) z (Cf m) = F m) :
    (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ upd).run ((x, tq), List.ofFn z) =
      WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) upd
        (plusWrapSel X Xs (frontOfNums (Xs.map fun x => (𝐥) (dualLetter x)) F)) := by
  rw [plusWrapBandTabP_run_true X S Cp₀ finite hcoupon ep e₀ upd h t words hpos hz tq hY ho hside hword hold Cf
    hkind hcar, frontOfNums_eq_of_nums _ _ _ (fun m hm => hF m (by simpa using hm))]

end SymPlGH.Paper.Section14Record
