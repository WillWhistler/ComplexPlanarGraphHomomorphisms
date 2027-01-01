module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCodes
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsStrings
public import SymPlGH.Paper.Section14PlusFoldEnvSgC

/-!
# The data of the strings at every input (proof of Lemma 14.36)

At every input the segment of the classes reached reads the data of the strings (`PlusClsData`). At an input with a
closed text they are the data of the strings of `D⁺` at the diagram of its record (`plusStrF`), the lists of the
leaves read on the global slots (`plusGL`), the names `plusNu`, the letters of the nodes read as line letters; at the
other inputs the diagram is empty (`plusDgAt`, `plusFAt`). The programs are those of the nodes (empty off the outcome,
`plusNodesDP`), of the offsets (`offRP`, `offDP`), of the names of the leaves (`leafNamesP`, with `plusLeafG`) and of
the places of the keys of the names and of the slots in the catalogue (`plusPosNameP`, `plusPosBP`); the maps of the
first part are those of the catalogue (`plusLabMap`).

* `plusDt`: **the data of the strings at every input**, for a layout whose label keys are read at their places in the
  catalogue and whose keys of the second part are those of the nodes;
* `plusFoldLy`, `plusDtLy`: such a layout, with the keys of the discs given, and the data at it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

attribute [local instance] Classical.propDecidable

/-- The entry of a mapped list is the image of the entry. -/
theorem plusList_get_map {α β : Type*} (f : α → β) (l : List α) (i : Fin (l.map f).length) :
    (l.map f).get i = f (l.get (Fin.cast (by simp) i)) := by
  simp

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

/-! ## The diagram and the data of the strings at a closed text -/

/-- The empty diagram. -/
def plusEmptyDiagram : RibbonDiagram := ⟨[], [], [], [], [], []⟩

/-- **The diagram at a closed text**: that of its record; the empty diagram without one. -/
def plusDgAt : Option (Σ r : Record, PlusClosedText X Cp r) → RibbonDiagram
  | some ⟨r, _⟩ => Record.ribbonDiagram 𝐂 𝐊 r
  | none => plusEmptyDiagram

/-- The size of the code of every start of the layout of a closed text is positive. -/
abbrev PlusPosAt (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode) : Prop :=
  ∀ s, 0 < ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
    ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words).code s)

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- At a point of `Inv` every start has a position. -/
theorem plusPosAt_of_inv {r : Record} (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    {z : Fin (plusTextArity X (some ⟨r, t⟩)) → Fin 𝐝}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z) :
    PlusPosAt X r t words := by
  obtain ⟨lists, pos, -, -⟩ := hz.1
  exact fun s => lt_of_le_of_lt (Nat.zero_le _) (pos s).isLt

/-- **The data of the strings of `D⁺` at a closed text, on the global slots**: those of `plusStrF`, the lists of the
leaves read on the global slots. -/
abbrev plusStrG (x : Input D) (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    (hpos : PlusPosAt X r t words) :=
  plusStringReach X (routeTyping X) (concExtra X) (Record.ribbonDiagram 𝐂 𝐊 r) 𝐜₀
    (fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ))
    (plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X))) (𝐥𝐭 x) (𝐡𝐱 x)
    (plusSlotOfName X (𝐥𝐭 x))

/-- **The sets of the classes reached on the global slots** at the list of a bijection of the strings are those of
`plusStrF` at the bijection. -/
theorem plusStrG_stringSet (x : Input D) (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)
    (hpos : PlusPosAt X r t words) (Inv : (Fin (plusTextArity X (some ⟨r, t⟩)) → Fin 𝐝) → Prop) (Y : ℕ) (b : 𝐆)
    (ς : 𝐎𝐟) (ω : 𝛀) (H : 𝐊𝐜) :
    (plusStrG X S Cp₀ finite hcoupon x r t words hpos).stringSet Inv Y (𝐇 b) ς ω H =
      (plusStrF X Cp₀ finite hcoupon r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X)) 𝐜₀
        (𝐥𝐭 x) (𝐡𝐱 x)).stringSet Inv Y b ς ω H :=
  StringReach.stringSet_map _ _ 𝐇 (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) Inv Y b ς ω H

variable (words : List GroupWordNode)

/-- **The data of the strings at an input and a closed text of a record**: `plusStrG` when every start has a
position, the same data with a constant name otherwise. -/
def plusFSome (x : Input D) (r : Record) (t : PlusClosedText X Cp r) :
    StringReach (Record.ribbonDiagram 𝐂 𝐊 r) (Fin (plusTextArity X (some ⟨r, t⟩)) → Fin 𝐝) 𝛀 𝐊𝐜 𝐆𝐋 𝐆𝐒 𝐎𝐟 :=
  if hpos : PlusPosAt X r t words then plusStrG X S Cp₀ finite hcoupon x r t words hpos
  else plusStringReach X (routeTyping X) (concExtra X) (Record.ribbonDiagram 𝐂 𝐊 r) 𝐜₀
    (fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)) (fun _ _ => 𝐬𝐟 (plusZeroSl X)) (𝐥𝐭 x) (𝐡𝐱 x)
    (plusSlotOfName X (𝐥𝐭 x))

/-- **The data of the strings at an input and a closed text**: `plusFSome`; on the empty diagram without a closed
text. -/
def plusFAt (x : Input D) : (o : Option (Σ r : Record, PlusClosedText X Cp r)) →
    StringReach (plusDgAt X o) (Fin (plusTextArity X o) → Fin 𝐝) 𝛀 𝐊𝐜 𝐆𝐋 𝐆𝐒 𝐎𝐟
  | some ⟨r, t⟩ => plusFSome X S Cp₀ finite hcoupon words x r t
  | none => plusStringReach X (routeTyping X) (concExtra X) plusEmptyDiagram 𝐜₀ (fun _ _ => 1)
      (fun _ _ => 𝐬𝐟 (plusZeroSl X)) (𝐥𝐭 x) (𝐡𝐱 x) (plusSlotOfName X (𝐥𝐭 x))

theorem plusFAt_some (x : Input D) (r : Record) (t : PlusClosedText X Cp r) :
    plusFAt X S Cp₀ finite hcoupon words x (some ⟨r, t⟩) = plusFSome X S Cp₀ finite hcoupon words x r t := rfl

/-- **The matchings of the strings at an input and a closed text** (`plusStringMatch`). -/
def plusMAt (x : Input D) : (o : Option (Σ r : Record, PlusClosedText X Cp r)) →
    (plusFAt X S Cp₀ finite hcoupon words x o).StringMatch
  | some ⟨r, t⟩ => by
      rw [plusFAt_some]
      unfold plusFSome
      split
      · exact plusStringMatch X (routeTyping X) (concExtra X) _ _ _ _ _ _ _
      · exact plusStringMatch X (routeTyping X) (concExtra X) _ _ _ _ _ _ _
  | none => plusStringMatch X (routeTyping X) (concExtra X) _ _ _ _ _ _ _

/-- The reference data of the strings, with the fixed classes, stations and representatives. -/
abbrev plusRefSR :=
  plusStringReach X (routeTyping X) (concExtra X) plusEmptyDiagram 𝐜₀ (G := 𝐆𝐋) (m := 0) (fun _ _ => 1)
    (fun _ _ => 𝐬𝐟 (plusZeroSl X)) (fun _ => plusOldLetter X) (fun _ => plusOldLetter_isLine X)
    (plusSlotOfName X (fun _ => plusOldLetter X))

/-- **The matching of a letter by a name**, at a line letter; the identity at the other letters. -/
def plusLeafG (a : 𝐍𝐦) (v : 𝐆𝐒) (ς : 𝐎𝐟) (p : 𝛀) : 𝛀 :=
  if h : plusLine X a then
    (plusStringReach X (routeTyping X) (concExtra X) plusEmptyDiagram 𝐜₀ (G := 𝐆𝐋) (m := 0) (fun _ _ => 1)
      (fun _ _ => v) (fun _ => a) (fun _ => h) (plusSlotOfName X (fun _ => a))).lm 0 v ς p
  else p

theorem plusFAt_cls (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) :
    (plusFAt X S Cp₀ finite hcoupon words x o).cls = (plusRefSR X Cp₀ finite hcoupon).cls := by
  rcases o with _ | ⟨r, t⟩
  · rfl
  · rw [plusFAt_some]
    unfold plusFSome
    split <;> rfl

theorem plusFAt_station (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) :
    (plusFAt X S Cp₀ finite hcoupon words x o).station = (plusRefSR X Cp₀ finite hcoupon).station := by
  rcases o with _ | ⟨r, t⟩
  · rfl
  · rw [plusFAt_some]
    unfold plusFSome
    split <;> rfl

theorem plusFAt_rep (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) :
    (plusFAt X S Cp₀ finite hcoupon words x o).rep = (plusRefSR X Cp₀ finite hcoupon).rep := by
  rcases o with _ | ⟨r, t⟩
  · rfl
  · rw [plusFAt_some]
    unfold plusFSome
    split <;> rfl

theorem plusFAt_offR (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) :
    (plusFAt X S Cp₀ finite hcoupon words x o).offR =
      fun Y ς => (nodePerm (T := 𝐓𝐋) (plusDgAt X o) (𝐥𝐭 x) Y)⁻¹ * ς := by
  rcases o with _ | ⟨r, t⟩
  · rfl
  · rw [plusFAt_some]
    unfold plusFSome
    split <;> rfl

theorem plusFAt_offD (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) :
    (plusFAt X S Cp₀ finite hcoupon words x o).offD =
      fun Y ς => nodePerm (T := 𝐓𝐋) (plusDgAt X o) (𝐥𝐭 x) Y * ς := by
  rcases o with _ | ⟨r, t⟩
  · rfl
  · rw [plusFAt_some]
    unfold plusFSome
    split <;> rfl

/-- The matchings of the leaves of the data of the strings at line letters are those of their letters. -/
theorem plusStringReach_lm_leafG (Dg : RibbonDiagram) {m : ℕ} (lv : (Fin m → Fin 𝐝) → ℕ → 𝐆𝐋)
    (nu : ℕ → (Fin m → Fin 𝐝) → 𝐆𝐒) (lo : ℕ → 𝐍𝐦)
    (hx : ∀ Y l, (plusML X (routeTyping X) (concExtra X)).isLine ((𝐓𝐋).lo l (lo Y))) (Y : ℕ) :
    (plusStringReach X (routeTyping X) (concExtra X) Dg 𝐜₀ lv nu lo hx (plusSlotOfName X lo)).lm Y =
      plusLeafG X Cp₀ finite hcoupon (lo Y) := by
  funext v ς p
  unfold plusLeafG
  rw [dif_pos (show plusLine X (lo Y) from fun l => hx Y l)]
  rfl

theorem plusFAt_lm (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) (Y : ℕ) :
    (plusFAt X S Cp₀ finite hcoupon words x o).lm Y = plusLeafG X Cp₀ finite hcoupon (𝐥𝐭 x Y) := by
  rcases o with _ | ⟨r, t⟩
  · exact plusStringReach_lm_leafG X Cp₀ finite hcoupon _ _ _ _ _ Y
  · rw [plusFAt_some]
    unfold plusFSome
    split
    · exact plusStringReach_lm_leafG X Cp₀ finite hcoupon _ _ _ _ _ Y
    · exact plusStringReach_lm_leafG X Cp₀ finite hcoupon _ _ _ _ _ Y

/-! ## The programs -/

/-- **The codes of the nodes, as a program**: those of the diagram at the outcome, none off the outcome. -/
def plusNodesDP : Program (Input D) (List NodeC) (InputBits D) (listBitEncoding NodeB) :=
  ifProgram ((optionIsSome (prodBitEncoding recordData natBitEncoding)).comp (plusOutP X S)) (plusNodesP X S)
    (constant _ _ [])

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
/-- Without a closed text the run has no outcome. -/
theorem plusOutcome_of_text_none {x : Input D} (ho : plusFoldText X S x = none) : (S.pieces.run x).outcome = none := by
  rcases hh : (S.pieces.run x).outcome with _ | ⟨r, root⟩
  · rfl
  · exfalso
    obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X S hh
    rw [plusFoldText_eq X S hh hE] at ho
    cases ho

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
theorem plusNodesDP_at (x : Input D) :
    ∀ o, plusFoldText X S x = o → (plusNodesDP X S).run x = (plusDgAt X o).nodes.map PNode.code
  | none, ho => by
      have hout := plusOutcome_of_text_none X S ho
      simp only [plusNodesDP, ifProgram_run, Program.comp_run, optionIsSome_run, plusOutP_run, hout]
      rfl
  | some ⟨r, t⟩, ho => by
      obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      simp only [plusNodesDP, ifProgram_run, Program.comp_run, optionIsSome_run, plusOutP_run, hout]
      rw [plusDiagram_nodes, plusDiagram_outcome X S hout]
      rfl

/-- The offsets to the right, as a program. -/
abbrev plusOffRP := offRP (𝐓𝐋).σ (plusNodesDP X S) (plusLineLetterP X S (plusOldLetter X))

/-- The offsets to the dual side, as a program. -/
abbrev plusOffDP := offDP (𝐓𝐋).σ (plusNodesDP X S) (plusLineLetterP X S (plusOldLetter X))

/-- The names of the leaves matched into the class of a key, as a program. -/
abbrev plusLeafNamesDP := leafNamesP (G := 𝐆𝐋) (plusRefSR X Cp₀ finite hcoupon).cls (plusLeafG X Cp₀ finite hcoupon) (plusLineLetterP X S (plusOldLetter X))

/-! ## The identities at a closed text -/

variable (x₀ : 𝐒𝐥) (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)
  (Ly : PlusFoldLayout (Input D))
  (hLcode : ∀ x i (hi : i < (Ly.labKeys x).length), Ly.labCode (Ly.labKeys x)[i] = i)
  (hLlen : ∀ x, (Ly.labKeys x).length = ((plusCatP X S x₀ restP).run x).length)

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
include hK hK1 in
theorem plusCodeN_bound : (𝐓𝐃).slotWidth ^ 1 ≤ r' :=
  le_trans (Nat.pow_le_pow_right (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) hK1) hK

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
include hK hKS in
theorem plusCodeG_bound : (𝐓𝐃).slotWidth ^ (plusSlotsL X).length ≤ r' :=
  le_trans (Nat.pow_le_pow_right (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) hKS) hK

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
include hLlen in
theorem plusPosName_at (x : Input D) : ∀ o, plusFoldText X S x = o → ∀ Y < (plusDgAt X o).nNodes,
    (plusDgAt X o).progNode Y = .leaf → Y < (Ly.labKeys x).length
  | none, _, Y, hY, _ => absurd hY (by simp [plusDgAt, plusEmptyDiagram, RibbonDiagram.nNodes])
  | some ⟨r, t⟩, ho, Y, hY, _ => by
      obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      have hY' : Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes := hY
      rw [hLlen, length_plusCatP X S x₀ restP hout]
      omega

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
include hLlen in
theorem plusPosB_at (x : Input D) : ∀ o, plusFoldText X S x = o → ∀ Y < (plusDgAt X o).nNodes, ∀ c ch,
    (plusDgAt X o).slotChild Y c = some ch → (plusPosBP X S).run (x, ((Y, c), ch)) < (Ly.labKeys x).length
  | none, _, Y, hY, _, _, _ => absurd hY (by simp [plusDgAt, plusEmptyDiagram, RibbonDiagram.nNodes])
  | some ⟨r, t⟩, ho, Y, hY, c, ch, hch => by
      obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      have hY' : Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes := hY
      have hc := RibbonDiagram.slotChild_lt_two hch
      rw [hLlen, length_plusCatP X S x₀ restP hout, plusPosBP_run X S hout, plusPosB]
      omega

include hLcode hK1 in
theorem plusNu_at (x : Input D) : ∀ o, plusFoldText X S x = o → ∀ Y < (plusDgAt X o).nNodes,
    (plusDgAt X o).progNode Y = .leaf → ∀ z, plusTextDom X words o z → ∀ _h : Y < (Ly.labKeys x).length,
    plusTextLab X hK words ((plusCatP X S x₀ restP).run x) o (Ly.labCode (Ly.labKeys x)[Y]) z =
      plusCodeN X (plusCodeN_bound X hK hK1) ((plusFAt X S Cp₀ finite hcoupon words x o).nu Y z)
  | none, _, Y, hY, _, _, _, _ => absurd hY (by simp [plusDgAt, plusEmptyDiagram, RibbonDiagram.nNodes])
  | some ⟨r, t⟩, ho, Y, hY, _, z, hz, hlt => by
      obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      have hpos := plusPosAt_of_inv X t words hz
      have hY' : Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes := hY
      rw [hLcode x Y hlt]
      show plusKeyLab X r t.hE words hK (((plusCatP X S x₀ restP).run x).getD Y []) z = _
      rw [plusCatP_run X S x₀ restP hout,
        show (plusCatNS X (Cp := Cp) x₀ r ++ restP.run x).getD Y [] =
          plusNameKey X x₀ Y (Record.startVar 𝐂 𝐊 r Y) from plusCatNS_name X x₀ r (restP.run x) hY']
      rw [plusFAt_some]
      unfold plusFSome
      rw [dif_pos hpos]
      unfold plusKeyLab plusCodeN
      rw [dif_pos (show (plusNameKey X x₀ Y (Record.startVar 𝐂 𝐊 r Y)).length ≤ K from hK1)]
      refine finTupleCode_eq_of rfl _ _ _ _ fun i => ?_
      obtain ⟨_ | k, hk⟩ := i
      · exact plusNameAtom X S r t.hE words hout hpos x₀ hY' z
      · exact absurd hk (by simp [plusNameKey])

include hLcode hKS in
theorem plusBv_at (x : Input D) : ∀ o, plusFoldText X S x = o → ∀ Y < (plusDgAt X o).nNodes, ∀ c ch,
    (plusDgAt X o).slotChild Y c = some ch → ∀ z, plusTextDom X words o z →
    ∀ _h : (plusPosBP X S).run (x, ((Y, c), ch)) < (Ly.labKeys x).length,
    plusTextLab X hK words ((plusCatP X S x₀ restP).run x) o
        (Ly.labCode (Ly.labKeys x)[(plusPosBP X S).run (x, ((Y, c), ch))]) z =
      plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)
        ((plusDgAt X o).bSlot ((plusFAt X S Cp₀ finite hcoupon words x o).lv z) Y c ch)
  | none, _, Y, hY, _, _, _, _, _, _ => absurd hY (by simp [plusDgAt, plusEmptyDiagram, RibbonDiagram.nNodes])
  | some ⟨r, t⟩, ho, Y, hY, c, ch, hch, z, hz, hlt => by
      obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      have hpos := plusPosAt_of_inv X t words hz
      have hY' : Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes := hY
      have hch' : (Record.ribbonDiagram 𝐂 𝐊 r).slotChild Y c = some ch := hch
      rw [hLcode x _ hlt]
      show plusKeyLab X r t.hE words hK (((plusCatP X S x₀ restP).run x).getD
        ((plusPosBP X S).run (x, ((Y, c), ch))) []) z = _
      rw [plusPosBP_run X S hout, plusCatP_run X S x₀ restP hout,
        plusCatNS_slot X x₀ r (restP.run x) hY' (RibbonDiagram.slotChild_lt_two hch') hch']
      rw [plusFAt_some]
      unfold plusFSome
      rw [dif_pos hpos]
      show _ = plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)
        ((Record.ribbonDiagram 𝐂 𝐊 r).bSlot (fun ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)) Y c ch)
      rw [RibbonDiagram.bSlot_map 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z) Y c ch]
      unfold plusKeyLab plusCodeG
      rw [dif_pos (show (plusSlotKey X Y c ch).length ≤ K by rw [plusSlotKey, List.length_map]; exact hKS)]
      refine finTupleCode_eq_of (by rw [plusSlotKey, List.length_map]) _ _ _ _ fun i => ?_
      rw [show (plusSlotKey X Y c ch).get i = ((2, Y, [], c, ch), (false, 0,
          (plusSlotsL X).get (Fin.cast (by simp [plusSlotKey]) i))) from plusList_get_map _ _ i, plusSlotAtom X r t.hE words hpos hY' hch',
        ← plusLvG_bSlot X S 𝐡𝐦 𝐡𝐟 r t.hE words hout hz Y c ch]
      rfl

theorem plusPres_at (x : Input D) : ∀ o, plusFoldText X S x = o → ∀ Y < (plusDgAt X o).nNodes,
    ∀ (a : 𝐆𝐋) (ς : 𝐎𝐟) (ω : 𝛀), (plusFAt X S Cp₀ finite hcoupon words x o).station ς ω → ∀ H : 𝐊𝐜,
    PreservesRelation 𝛗 ((plusFAt X S Cp₀ finite hcoupon words x o).stringSet (plusTextDom X words o) Y a ς ω H)
  | none, _, Y, hY, _, _, _, _, _ => absurd hY (by simp [plusDgAt, plusEmptyDiagram, RibbonDiagram.nNodes])
  | some ⟨r, t⟩, ho, Y, _, a, ς, ω, hst, H => by
      obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      by_cases hpos : PlusPosAt X r t words
      · rw [plusFAt_some] at hst ⊢
        unfold plusFSome at hst ⊢
        rw [dif_pos hpos] at hst ⊢
        obtain ⟨b, rfl⟩ := plusGLHom_surjective X 𝐡𝐦 𝐡𝐟 a
        refine (congrArg (PreservesRelation 𝛗)
          (plusStrG_stringSet X S Cp₀ finite hcoupon x r t words hpos _ Y b ς ω H)).mpr ?_
        exact plusStrF_pres X S Cp₀ finite hcoupon r t.hE words (fun s => ⟨0, hpos s⟩)
          (plusStS X r t.hE words (plusZeroSl X)) 𝐜₀ (𝐥𝐭 x) (𝐡𝐱 x) hout Y b ς ω hst H
      · intro z₁ _ _ h₁ _ _
        exact absurd (plusPosAt_of_inv X t words h₁.1) hpos

/-! ## The data of the strings at every input -/

variable (kc : Ly.ClsKey → ℕ × (𝐆𝐋 × 𝐎𝐟 × 𝛀 × 𝐊𝐜))
  (hkc : ∀ x, (Ly.clsKeys x).map kc = plusClsKeys (G := 𝐆𝐋) (Off := 𝐎𝐟) (Ω := 𝛀) (K := 𝐊𝐜)
    ((plusNodesDP X S).run x).length)

/-- **The data of the strings at every input** (Lemma 14.36): at a layout whose label keys are read at their places in
the catalogue `plusCatP` and whose keys of the second part are those of the nodes (`plusClsKeys`, through `kc`), the
diagram and the data of the strings of the closed text of the input, with the programs of the nodes, of the places of
the keys of the names and of the slots, of the offsets and of the names of the leaves; the maps of the first part are
those of the catalogue (`plusLabMap`), the names coded by their global slots (`plusCodeN`) and the bijections by the
global slots of the images of the fixed slots (`plusCodeG`). -/
def plusDt (x : Input D) :
    PlusClsData (InputBits D) Ly 𝛗 (plusFoldDom X S words)
      (plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x) (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
      (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1)) (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS))
      (plusNodesDP X S) plusPosNameP (plusPosBP X S) (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) x where
  Dg := plusDgAt X (plusFoldText X S x)
  F := plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)
  hcls := plusFAt_cls X S Cp₀ finite hcoupon words x _
  hst := plusFAt_station X S Cp₀ finite hcoupon words x _
  hrep := plusFAt_rep X S Cp₀ finite hcoupon words x _
  hleaf Y κ := leafNamesP_run (G := 𝐆𝐋) (plusRefSR X Cp₀ finite hcoupon).cls (plusLeafG X Cp₀ finite hcoupon) (plusLineLetterP X S (plusOldLetter X))
    (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).lm (𝐥𝐭 x) x
    (plusLineLetterP_run X S (plusOldLetter X) x) (plusFAt_lm X S Cp₀ finite hcoupon words x _) Y κ
  hnodes := plusNodesDP_at X S x _ rfl
  posName Y := Y
  posB Y c ch := (plusPosBP X S).run (x, ((Y, c), ch))
  hname _ := rfl
  hb _ _ _ := rfl
  hR Y o := by
    rw [offRP_run (𝐓𝐋).σ (plusNodesDP X S) (plusLineLetterP X S (plusOldLetter X)) (T := 𝐓𝐋) rfl
      (fun x => plusDgAt X (plusFoldText X S x)) 𝐥𝐭 (fun x => plusNodesDP_at X S x _ rfl)
      (plusLineLetterP_run X S (plusOldLetter X)) x Y o, plusFAt_offR]
  hD Y o := by
    rw [offDP_run (𝐓𝐋).σ (plusNodesDP X S) (plusLineLetterP X S (plusOldLetter X)) (T := 𝐓𝐋) rfl
      (fun x => plusDgAt X (plusFoldText X S x)) 𝐥𝐭 (fun x => plusNodesDP_at X S x _ rfl)
      (plusLineLetterP_run X S (plusOldLetter X)) x Y o, plusFAt_offD]
  M := plusMAt X S Cp₀ finite hcoupon words x _
  kc := kc
  hkeys := by
    have hn : ((plusNodesDP X S).run x).length = (plusDgAt X (plusFoldText X S x)).nNodes := by
      rw [plusNodesDP_at X S x _ rfl, List.length_map]
      rfl
    rw [hkc x, hn, ← List.map_id (plusClsKeys _)]
    exact plusClsKeys_map_id
  hposName := plusPosName_at X S x₀ restP Ly hLlen x _ rfl
  hnu := plusNu_at X S Cp₀ finite hcoupon words x₀ restP hK hK1 Ly hLcode x _ rfl
  hposB := plusPosB_at X S x₀ restP Ly hLlen x _ rfl
  hbv := plusBv_at X S Cp₀ finite hcoupon words x₀ restP hK hKS Ly hLcode x _ rfl
  hpres := plusPres_at X S Cp₀ finite hcoupon words x _ rfl

/-! ## A layout with the catalogue and the keys of the nodes -/

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] in
variable {X S Cp₀ finite hcoupon} in
/-- **A layout of the fold with the catalogue and the keys of the nodes**: the label keys are the places of the
catalogue `plusCatP`, read at themselves; the keys of the second part are those of the nodes (`plusClsKeys`); the keys
of the discs, the number of direction codes and the place of the root are given. -/
def plusFoldLy (DiscKey : Type) (discKeys : Input D → List DiscKey) (nDir : ℕ) (rootPos : Input D → ℕ) :
    PlusFoldLayout (Input D) where
  LabKey := ℕ
  ClsKey := ℕ × (𝐆𝐋 × 𝐎𝐟 × 𝛀 × 𝐊𝐜)
  DiscKey := DiscKey
  labKeys x := List.range ((plusCatP X S x₀ restP).run x).length
  clsKeys x := plusClsKeys (G := 𝐆𝐋) (Off := 𝐎𝐟) (Ω := 𝛀) (K := 𝐊𝐜) ((plusNodesDP X S).run x).length
  discKeys := discKeys
  labCode k := k
  nDir := nDir
  rootPos := rootPos

/-- **The data of the strings at every input, at the layout `plusFoldLy`** (Lemma 14.36). -/
def plusDtLy (DiscKey : Type) (discKeys : Input D → List DiscKey) (nDir : ℕ) (rootPos : Input D → ℕ)
    (x : Input D) :
    PlusClsData (InputBits D) (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP DiscKey discKeys
      nDir rootPos) 𝛗
      (plusFoldDom X S words) (plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x)
      (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
      (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
      (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
      (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) x :=
  plusDt X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS
    (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP DiscKey discKeys
      nDir rootPos)
    (fun _ _ _ => by simp only [plusFoldLy, List.getElem_range]) (fun _ => by simp only [plusFoldLy, List.length_range]) id
    (fun _ => by simp only [plusFoldLy, List.map_id]) x

end SymPlGH.Paper.Section14Record
