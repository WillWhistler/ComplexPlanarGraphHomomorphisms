module

public import SymPlGH.Paper.Section14PlusWrapBandTab
public import SymPlGH.Paper.Section14PlusWrapLettersDecR
public import SymPlGH.Paper.Section14PlusWrapFoldCrossLayout

/-!
# Lemma 14.36 at the table of `D⁺`: the choice at a band by the table of its node program

The string of a band is the word of a node of the program, of any length. Its choice is printed by the table of the node
program (`plusWrapBandTabP` at the data of the letters), the state of the fold being the station, moved by the letters
read off a tuple, and the maps of the letters those of the band (`plusWrapLetterMapTR`): `plusWrapBandChooseP`. Where
the value of the band is a nonzero multiple of the composite of the maps of the letters at the value of the wrapped disc
(Rule 2 applied once for each letter, Lemma 14.51), the choice is `(H, f)` with `f` acting as the map of the band
(`plusWrapBandChooseP_act`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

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
  (e₀ : 𝐄𝐭)

local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms

variable {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → (𝐌).PRow)
  (tops : Fin nP → 𝐏) (insideP : Program 𝐐 𝐎𝐟 𝐐𝐁 (finTypeBits 𝐎𝐟)) {Cls : Type} [Fintype Cls]
  (hrC : Fintype.card Cls * (nR * nP) ^ (nR * nP) ≤ r') (clOf : 𝐎 → Cls)

/-- **The update of the fold of a band**: the station and the map of the codes of the directions moved by a letter read
off a tuple, with the maps of the letters of the band. -/
abbrev plusWrapBandUpd : 𝐎 × (Fin (nR * nP) → Fin (nR * nP)) → PlusWrapRawR X → 𝐎 × (Fin (nR * nP) → Fin (nR * nP)) :=
  plusWrapFoldUpd (plusWrapLetterNextR X) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapTR X tops))

/-- **The choice at a band** (Rule 2 of the proof of Lemma 14.36 along the string, by the table of its node program):
the class of the station at the inside and the run of the steps of the codes of the directions under the maps of the
letters of the band. -/
def plusWrapBandChooseP : Program 𝐐 (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  plusWrapTableChooseP (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ (plusWrapBandUpd X dirs tops)) insideP
    (plusWrapStationP X ep e₀) hrC clOf

set_option maxHeartbeats 4000000 in
/-- **The choice at a band acts on the codes as the map of the band** (Rule 2 along the string, Lemma 14.51): when the
table of the entry is the effect of a word `bs` of selected letters whose data at the lift of the inside are `l`, at
the station `st` of the entry, and the value of the band is a nonzero multiple of the composite of the maps of the
letters at the value of the wrapped disc at every top code of the top of the wrapped disc, with the closure of the
directions along the suffixes, the choice is `(H, f)` with `H` the class of the station at the inside and `f` acting as
the map of the band. -/
theorem plusWrapBandChooseP_act (q : 𝐐) (bs : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters × ℕ))
    (l : List (PlusWrapRawR X)) (st : 𝐎)
    (ht : (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ (plusWrapBandUpd X dirs tops)).run q =
      WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) (plusWrapBandUpd X dirs tops) bs)
    (hlabs : WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run q) = l)
    (hs : (plusWrapStationP X ep e₀).run q = st)
    {vw vi : (𝐌).PRow} {kw ki : 𝐏} (hrep : ki ∈ Set.range tops) (hk : kw = ki)
    (hl : l ≠ [] ∨ ∀ j, lineDir 𝐊𝐤 (dirs j) = dirs j)
    (hfac : ∀ g, tops g = ki → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      vw = a • linComp (threadMaps (plusWrapLetterNextR X) (fun b o => plusWrapLetterMapTR X tops b o g) l st) vi)
    (hclose : ∀ g, tops g = ki → ∀ j < l.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X) (fun b o => plusWrapLetterMapTR X tops b o g) l st).drop
        j) vi) ∈ Set.range dirs) :
    ∃ f : Fin (nR * nP) → Fin (nR * nP),
      (plusWrapBandChooseP X S Cp₀ finite hcoupon ep e₀ dirs tops insideP hrC clOf).run q =
        plusWrapChoiceOf hrC (clOf (threadNext (plusWrapLetterNextR X) l st)) f ∧
      WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) 𝐊𝐤 f vw vi kw ki :=
  plusWrapTableChooseP_gateFac hD hP hR dirs tops (plusWrapLetterNextR X) (plusWrapLetterMapTR X tops)
    (plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ (plusWrapBandUpd X dirs tops)) insideP (plusWrapStationP X ep e₀) hrC
    clOf (plusWrapOuter X) (plusWrapReadB X) q bs l st ht hlabs hs hrep hk hl hfac hclose

end SymPlGH.Paper.Section14Record
