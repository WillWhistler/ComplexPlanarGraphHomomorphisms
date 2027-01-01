module

public import SymPlGH.Paper.Section14PlusWrapNameBij
public import SymPlGH.Paper.Section14PlusWrapFoldKey
public import SymPlGH.Paper.Section14PlusWrapFamilySide
public import SymPlGH.Paper.Section14PlusWrapFamilyOffset
public import SymPlGH.Paper.Section14PlusTableChoose

/-!
# Lemma 14.36: the table of the band of a wrap at the key of its entry, as a program

At a query `((x, t), z)` the entry `t` of the discs of the root carries the key `(Y_n, s, o)` of the occurrence of
the string of its band and the right lift `ρ` of its station. The table of the selected word of `Y_n` (Rule 2 of the
proof of Lemma 14.36, along the program: a concatenation composes its parts, a dual runs its part reversed) is read at
the bijection `a_o(z)` of the occurrence, at the side of the occurrence and at `ρ` (`effKeyP`). Its parameters at the
nodes are the bijections of the slots and the names of the leaves at the tuple (`plusWrapSlotBijP`,
`plusWrapLeafNameP`), the node permutations and the letters of the nodes of `D⁺`.

* `plusWrapKeyTabP`: **the table of the band of the wrap of an entry**, for every effect of a letter;
* `plusWrapKeyTabP_run`: **at a point of `Inv` it is the effect of the selected word of the key**, at `a_o(z)`, the
  side of the occurrence and the right lift of the station.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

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
  (e₀ : 𝐄𝐭)
  {K U A : Type} [Fintype K] [Fintype U] [DecidableEq K] [DecidableEq U]
  (dualL : 𝐍𝐦 → 𝐍𝐦) (outer : 𝐍𝐦 × ℕ → K → K) (readB : 𝐍𝐦 × ℕ → K → A) (upd : U → A → U)

/-- The input of a query. -/
def plusWrapQxP : Program 𝐐 (Input D) 𝐐𝐁 (InputBits D) := (projectFirst _ _).comp (projectFirst _ _)

/-- The tuple of a query. -/
def plusWrapQzP : Program 𝐐 (List (Fin 𝐝)) 𝐐𝐁 (listBitEncoding (finBitEncoding 𝐝)) := projectSecond _ _

/-- The key of the occurrence of the string of the entry of a query. -/
def plusWrapQKeyP : Program 𝐐 WrapKey 𝐐𝐁 wrapKeyBits := (plusWrapKeyDP X).comp (plusEntryQP X ep e₀)

/-- The bijection `a_o(z)` of the occurrence of the key of the entry of a query. -/
def plusWrapQAoP : Program 𝐐 𝐆𝐋 𝐐𝐁 (finTypeBits 𝐆𝐋) :=
  plusWrapOccBijP X S Cp₀ finite hcoupon (plusWrapQxP X) (plusWrapQzP X)
    ((projectFirst _ _).comp (plusWrapQKeyP X ep e₀))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (plusWrapQKeyP X ep e₀)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (plusWrapQKeyP X ep e₀)))

/-- **The table of the band of the wrap of the entry of a query**: the table of the selected word of the node of the
key (`effKeyP`) at the bijection `a_o(z)`, the side of the occurrence and the right lift of the station. -/
def plusWrapKeyTabP : Program 𝐐 (WrapEffect K U) 𝐐𝐁 (finTypeBits _) :=
  WrapNodes.effKeyP ((plusRibbonCodeP X S).comp (plusWrapQxP X))
    ((plusLineLetterP X S (plusOldLetter X)).comp (((plusWrapQxP X).comp (projectFirst _ _)).fanout
      (projectSecond _ _)))
    (fun c => plusWrapSlotBijP X S Cp₀ finite hcoupon (plusWrapQxP X) (plusWrapQzP X) c)
    (plusWrapLeafNameP X S (plusWrapQxP X) (plusWrapQzP X)) (𝐓𝐋).σ dualL
    (fun e m h => (plusSlotOfName X (fun _ => e) 0 m h).val) outer readB upd
    ((plusWrapNodeP X).comp (plusEntryQP X ep e₀)) ((plusWrapSideOP X S).comp (plusEntryQP X ep e₀))
    (plusWrapQAoP X S Cp₀ finite hcoupon ep e₀) ((plusWrapRhoP X).comp (plusEntryQP X ep e₀))

variable {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
  (t : PlusClosedText X Cp r) (words : List GroupWordNode) (hpos : PlusPosAt X r t words)
  {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) (tq : ℕ)

/-- The key of the occurrence of the string of the entry `tq`. -/
local notation "𝐤" => (plusWrapKeyDP X).run ((tq, (ep.run x).getD tq e₀), x)

set_option maxHeartbeats 4000000 in
include h hz in
/-- **The table of the band of the wrap of an entry is the effect of the selected word of its key** (Rule 2 of the
proof of Lemma 14.36, Lemma 14.47): at a closed record of the run, a point `z` of `Inv` and an entry whose key
`(Y_n, s, o)` is an occurrence on the path of `Y_n`, the table at the query is the effect of the selected word of `Y_n`
with the names `a_o(z)` of the occurrence, at the side of the occurrence and at the right lift `ρ` of the station: the
word standing at `π_{Y_n} ρ`, or its reversed dual standing at `ρ`. -/
theorem plusWrapKeyTabP_run (hd : Function.Involutive dualL) (hY : (𝐤).1 < (𝐃𝐠).nNodes)
    (ho : ((𝐤).2.1, (𝐤).2.2) ∈ (𝐃𝐠).path (𝐤).1) :
    (plusWrapKeyTabP X S Cp₀ finite hcoupon ep e₀ dualL outer readB upd).run ((x, tq), List.ofFn z) =
      WrapEffect.ofList outer readB upd
        (WrapNodes.keySelected dualL (𝐃𝐠) (𝐥𝐭 x) (𝐥𝐯) (𝐧𝐮) (plusSlotOfName X (𝐥𝐭 x))
          (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) z (𝐤).1
          ((plusWrapSideOP X S).run ((tq, (ep.run x).getD tq e₀), x))
          ((𝐃𝐠).aOcc ((𝐥𝐯) z) (𝐤).1 (𝐤).2.1 (𝐤).2.2) ((ep.run x).getD tq e₀).2.1) := by
  have hxq : (plusWrapQxP X).run ((x, tq), List.ofFn z) = x := rfl
  have hzq : (plusWrapQzP X).run ((x, tq), List.ofFn z) = List.ofFn z := rfl
  have hent : (plusEntryQP X ep e₀).run ((x, tq), List.ofFn z) = ((tq, (ep.run x).getD tq e₀), x) :=
    plusEntryQP_run X ep e₀ x tq (List.ofFn z)
  have hkey : (plusWrapQKeyP X ep e₀).run ((x, tq), List.ofFn z) = 𝐤 := by
    rw [plusWrapQKeyP, Program.comp_run, hent]
  have hnode : (plusWrapNodeP X).run ((tq, (ep.run x).getD tq e₀), x) = (𝐤).1 := by
    rw [plusWrapNodeP_run]
    rfl
  have hao := (plusWrapOccBijP_run X S Cp₀ finite hcoupon (plusWrapQxP X) (plusWrapQzP X) h t words hz
    ((x, tq), List.ofFn z) hxq hzq ((projectFirst _ _).comp (plusWrapQKeyP X ep e₀))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (plusWrapQKeyP X ep e₀)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (plusWrapQKeyP X ep e₀)))
    (by simpa only [Program.comp_run, projectFirst_run, hkey] using hY)
    (by simpa only [Program.comp_run, projectFirst_run, projectSecond_run, hkey] using ho)).1
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, hkey] at hao
  have hrun := WrapNodes.effKeyP_run ((plusRibbonCodeP X S).comp (plusWrapQxP X))
    ((plusLineLetterP X S (plusOldLetter X)).comp (((plusWrapQxP X).comp (projectFirst _ _)).fanout
      (projectSecond _ _)))
    (fun c => plusWrapSlotBijP X S Cp₀ finite hcoupon (plusWrapQxP X) (plusWrapQzP X) c)
    (plusWrapLeafNameP X S (plusWrapQxP X) (plusWrapQzP X)) (𝐓𝐋).σ dualL
    (fun e m h => (plusSlotOfName X (fun _ => e) 0 m h).val) outer readB upd (𝐃𝐠) (𝐥𝐭 x) (𝐥𝐯) (𝐧𝐮)
    (plusSlotOfName X (𝐥𝐭 x)) (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) z
    ((plusWrapNodeP X).comp (plusEntryQP X ep e₀)) ((plusWrapSideOP X S).comp (plusEntryQP X ep e₀))
    (plusWrapQAoP X S Cp₀ finite hcoupon ep e₀) ((plusWrapRhoP X).comp (plusEntryQP X ep e₀)) hd rfl
    (fun i m l => rfl) ((x, tq), List.ofFn z)
    (by rw [Program.comp_run, hxq, plusRibbonCodeP_run X S h])
    (fun i => by
      rw [Program.comp_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, hxq,
        plusLineLetterP_run])
    (fun i c j hc => plusWrapSlotBijP_run X S Cp₀ finite hcoupon (plusWrapQxP X) (plusWrapQzP X) h t words hz
      ((x, tq), List.ofFn z) hxq hzq hc)
    (fun i hi => plusWrapLeafNameP_run X S (plusWrapQxP X) (plusWrapQzP X) h t words hz ((x, tq), List.ofFn z)
      hxq hzq hpos (RibbonDiagram.lt_nNodes_of_leaf hi))
  rw [plusWrapKeyTabP, hrun]
  simp only [Program.comp_run, hent, hnode, plusWrapRhoP_run]
  rw [show (plusWrapQAoP X S Cp₀ finite hcoupon ep e₀).run ((x, tq), List.ofFn z) =
    (𝐃𝐠).aOcc ((𝐥𝐯) z) (𝐤).1 (𝐤).2.1 (𝐤).2.2 from hao]

end SymPlGH.Paper.Section14Record
