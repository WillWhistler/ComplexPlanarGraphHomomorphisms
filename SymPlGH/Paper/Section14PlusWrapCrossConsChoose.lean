module

public import SymPlGH.Paper.Section14PlusWrapBandTab
public import SymPlGH.Paper.Section14PlusWrapCrossChoose

/-!
# Lemma 14.36 at the table of `D⁺`: the choice at a crossing wrap by a nonempty string

The string of a crossing wrap is the word of a node of the program, of any length. Its choice is printed by the table of
the node program (`plusWrapBandTabP` at the data of the letters), with the state of the fold carrying the crossings of
the entry read off its port (`PlusCrossShp`) beside its station, and the maps of the letters at the crossings
(`plusWrapConsChooseP`). Where the value of the wrap is a nonzero multiple of the composite of the maps of the letters
at the value of the wrapped disc (Rule 2 applied once for each letter, the crossings included, Lemma 14.s.crossing), the
choice is `(H, f)` with `f` acting as the map of the wrap (`plusWrapConsChooseP_act`).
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

/-- **The state moved by a letter of a crossing wrap**: the crossings are kept, the station moves as at a letter of a
band read off a tuple (`plusWrapLetterNextR`). -/
abbrev plusWrapShpNext (a : PlusWrapRawR X) (p : PlusCrossShp × 𝐎) : PlusCrossShp × 𝐎 :=
  (p.1, plusWrapLetterNextR X a p.2)

/-- **The map of a letter of a crossing wrap at the crossings of the state.** -/
abbrev plusWrapShpMap {nP : ℕ} (mapX : PlusCrossShp → PlusWrapRawR X → 𝐎 → Fin nP → ((𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow))
    (a : PlusWrapRawR X) (p : PlusCrossShp × 𝐎) (g : Fin nP) : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow :=
  mapX p.1 a p.2 g

theorem threadNext_plusWrapShpNext (s : PlusCrossShp) :
    ∀ (l : List (PlusWrapRawR X)) (o : 𝐎),
      threadNext (plusWrapShpNext X) l (s, o) = (s, threadNext (plusWrapLetterNextR X) l o)
  | [], _ => rfl
  | a :: l, o => threadNext_plusWrapShpNext s l (plusWrapLetterNextR X a o)

theorem threadMaps_plusWrapShpNext {nP : ℕ}
    (mapX : PlusCrossShp → PlusWrapRawR X → 𝐎 → Fin nP → ((𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow)) (g : Fin nP)
    (s : PlusCrossShp) : ∀ (l : List (PlusWrapRawR X)) (o : 𝐎),
      threadMaps (plusWrapShpNext X) (fun b st => plusWrapShpMap X mapX b st g) l (s, o) =
        threadMaps (plusWrapLetterNextR X) (fun b st => mapX s b st g) l o
  | [], _ => rfl
  | a :: l, o => by
      change mapX s a o g :: threadMaps (plusWrapShpNext X) (fun b st => plusWrapShpMap X mapX b st g) l
          (s, plusWrapLetterNextR X a o) = mapX s a o g :: threadMaps (plusWrapLetterNextR X) (fun b st => mapX s b st g) l
          (plusWrapLetterNextR X a o)
      rw [threadMaps_plusWrapShpNext mapX g s l]

variable {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → (𝐌).PRow)
  (tops : Fin nP → 𝐏) (mapX : PlusCrossShp → PlusWrapRawR X → 𝐎 → Fin nP → ((𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow))
  (insideP : Program 𝐐 𝐎𝐟 𝐐𝐁 (finTypeBits 𝐎𝐟)) {Cls : Type} [Fintype Cls]
  (hrC : Fintype.card Cls * (nR * nP) ^ (nR * nP) ≤ r') (clOf : 𝐎 → Cls)

/-- **The update of the fold of a crossing wrap**: the state with the crossings and the map of the codes of the
directions moved by a letter read off a tuple. -/
abbrev plusWrapConsUpd : (PlusCrossShp × 𝐎) × (Fin (nR * nP) → Fin (nR * nP)) → PlusWrapRawR X →
    (PlusCrossShp × 𝐎) × (Fin (nR * nP) → Fin (nR * nP)) :=
  plusWrapFoldUpd (plusWrapShpNext X) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapShpMap X mapX))

/-- **The table of a crossing wrap by a nonempty string**: the table of the string of the wrap of the entry at the data
of its letters (`plusWrapBandTabP`), with the update of the fold of a crossing wrap. -/
def plusWrapConsTabP : Program 𝐐 (WrapEffect 𝐎𝐟 ((PlusCrossShp × 𝐎) × (Fin (nR * nP) → Fin (nR * nP)))) 𝐐𝐁
    (finTypeBits _) :=
  plusWrapBandTabP X S Cp₀ finite hcoupon ep e₀ (plusWrapConsUpd X dirs mapX)

/-- **The initial state of a crossing wrap**: the crossings read off the port of the entry and its station. -/
def plusWrapConsInitP : Program 𝐐 (PlusCrossShp × 𝐎) 𝐐𝐁 (finTypeBits (PlusCrossShp × 𝐎)) :=
  (ofFiniteDomain (prodBitEncoding (finTypeBits PlusCrossShp) (finTypeBits 𝐎)) (finTypeBits (PlusCrossShp × 𝐎)) id).comp
    (((plusCrossShpP X).comp (plusEntryQP X ep e₀)).fanout (plusWrapStationP X ep e₀))

theorem plusWrapConsInitP_run (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) :
    (plusWrapConsInitP X ep e₀).run ((x, t), zs) =
      (plusCrossShpOf X ((ep.run x).getD t e₀).1.2.1, ((ep.run x).getD t e₀).2) := by
  simp only [plusWrapConsInitP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, id, plusEntryQP_run,
    plusCrossShpP_run, plusWrapStationP_run]
  rfl

/-- **The choice at a crossing wrap by a nonempty string** (Rule 2 of the proof of Lemma 14.36 along the string, by
the table of its node program): the class of the station at the inside and the run of the steps of the codes of the
directions under the maps of the letters at the crossings of the entry. -/
def plusWrapConsChooseP : Program 𝐐 (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  plusWrapTableChooseP (plusWrapConsTabP X S Cp₀ finite hcoupon ep e₀ dirs mapX) insideP (plusWrapConsInitP X ep e₀)
    hrC (fun p => clOf p.2)

set_option maxHeartbeats 4000000 in
/-- **The choice at a crossing wrap by a nonempty string acts on the codes as the map of the wrap** (Rule 2 along the
string, Lemma 14.51): when the table of the entry is the effect of a word `bs` of selected letters whose data at the
lift of the inside are `l`, at the crossings `shp` and the station `st` of the entry, and the value of the wrap is a
nonzero multiple of the composite of the maps of the letters at the value of the wrapped disc at every top code of the
top of the wrapped disc (the factorisation of the gate, Lemma 14.s.crossing), with the closure of the directions along
the suffixes, the choice is `(H, f)` with `H` the class of the station at the inside and `f` acting as the map of the
wrap. -/
theorem plusWrapConsChooseP_act (q : 𝐐) (bs : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters × ℕ))
    (l : List (PlusWrapRawR X)) (shp : PlusCrossShp) (st : 𝐎)
    (ht : (plusWrapConsTabP X S Cp₀ finite hcoupon ep e₀ dirs mapX).run q =
      WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) (plusWrapConsUpd X dirs mapX) bs)
    (hlabs : WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run q) = l)
    (hs : (plusWrapConsInitP X ep e₀).run q = (shp, st))
    {vw vi : (𝐌).PRow} {kw ki : 𝐏} (hrep : ki ∈ Set.range tops) (hk : kw = ki)
    (hl : l ≠ [] ∨ ∀ j, lineDir 𝐊𝐤 (dirs j) = dirs j)
    (hfac : ∀ g, tops g = ki → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      vw = a • linComp (threadMaps (plusWrapLetterNextR X) (fun b o => mapX shp b o g) l st) vi)
    (hclose : ∀ g, tops g = ki → ∀ j < l.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X) (fun b o => mapX shp b o g) l st).drop j) vi) ∈
        Set.range dirs) :
    ∃ f : Fin (nR * nP) → Fin (nR * nP),
      (plusWrapConsChooseP X S Cp₀ finite hcoupon ep e₀ dirs mapX insideP hrC clOf).run q =
        plusWrapChoiceOf hrC (clOf (threadNext (plusWrapLetterNextR X) l st)) f ∧
      WrapCodeAct hD (plusCodeDir hP hR dirs) (plusCodeTop hP tops) 𝐊𝐤 f vw vi kw ki := by
  obtain ⟨f, hf, hact⟩ := plusWrapTableChooseP_gateFac hD hP hR dirs tops (plusWrapShpNext X) (plusWrapShpMap X mapX)
    (plusWrapConsTabP X S Cp₀ finite hcoupon ep e₀ dirs mapX) insideP (plusWrapConsInitP X ep e₀) hrC
    (fun p => clOf p.2) (plusWrapOuter X) (plusWrapReadB X) q bs l (shp, st) ht hlabs hs hrep hk hl
    (fun g hg => by rw [threadMaps_plusWrapShpNext]; exact hfac g hg)
    (fun g hg j hj => by rw [threadMaps_plusWrapShpNext]; exact hclose g hg j hj)
  refine ⟨f, ?_, hact⟩
  rw [plusWrapConsChooseP, hf, threadNext_plusWrapShpNext]

end SymPlGH.Paper.Section14Record
