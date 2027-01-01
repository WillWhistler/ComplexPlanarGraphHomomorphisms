module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDecode
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsLines
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsLeafNames
public import SymPlGH.Paper.Section14PlusStringPlus
public import SymPlGH.Paper.Section14PlusStringNames

/-!
# The data of the strings of `D⁺` at every input, with the programs that read them (proof of Lemma 14.36)

At every input the data of the strings are read at the diagram of the printed code (`plusDiagram`), with the letters
of the nodes read as line letters (`plusLineLetterOf`): a letter is a line letter when its typed letters are lines of
the expansion at every lift (`plusLine`). The data (`plusStrAt`) are those of `plusStringReach`, the names of the
leaves matched at the slots of their names (`plusSlotOfName`). The programs of the codes of the nodes, of the offsets
and of the names of the leaves matched into a class compute them at every input:

* `plusStrAt_offR`, `plusStrAt_offD`: **the offsets along the nodes**;
* `plusStrAt_leaf`: **the names of the leaves matched into the class of a key**;
* `plusLineLetterOf_outcome`: at a node of `D⁺` of the outcome whose letter is a line letter, the letter of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit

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

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The Morita lines of the expansion. -/
local notation "𝐌𝐋" => plusML X (routeTyping X) (concExtra X)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The letters of the names. -/
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)

/-- **A line letter**: its typed letters are lines of the expansion at every lift. -/
def plusLine (a : 𝐍𝐦) : Prop := ∀ l, (𝐌𝐋).isLine ((𝐓𝐋).lo l a)

/-- **An old letter of the route read as a letter of the names**: the letter of the first old letter. -/
def plusOldLetter : 𝐍𝐦 := (plusCore X (routeTyping X) (concExtra X)).lo (0, false)

/-- **The old letter is a line letter** (the old letters of the route are lines of the expansion at every lift). -/
theorem plusOldLetter_isLine : plusLine X (plusOldLetter X) := fun l => by
  have h0 : (0 : ℕ) ∈ (routeTable X (routeTyping X)).oldLetters := by
    show 0 ∈ List.range _
    exact List.mem_range.mpr Fintype.card_pos
  have hu : (untypedLetter (plusOldLetter X)).1 = 0 := by
    rw [plusOldLetter, untypedLetter_lo (plusCore X (routeTyping X) (concExtra X))
      (routeNames_old X (routeTyping X) _ h0)]
  exact SymPlGH.Paper.MovingNames.plusLifted_isLine_old X (routeTyping X) (concExtra X) l _ (by rw [hu]; exact h0)

variable (a₀ : 𝐍𝐦) (h₀ : plusLine X a₀)

/-- The letters of the nodes of `D⁺` of the outcome, as letters of the names, as a program. -/
def plusLetterNP : Program (Input D × ℕ) 𝐍𝐦 (prodBitEncoding (InputBits D) CompileProg.NB) (finBitEncoding _) :=
  plusLetterP X S

/-- **The letters of the nodes read as line letters** at an input: the letter of the node when it is a line letter,
the letter `a₀` otherwise. -/
def plusLineLetterOf (x : Input D) (Y : ℕ) : 𝐍𝐦 := lineLetter (plusLine X) a₀ ((plusLetterNP X S).run (x, Y))

include h₀ in
theorem plusLineLetterOf_isLine (x : Input D) (Y : ℕ) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (𝐌𝐋).isLine ((𝐓𝐋).lo l (plusLineLetterOf X S a₀ x Y)) :=
  lineLetter_isLine (plusLine X) a₀ h₀ _ l

/-- The line letters of the nodes, as a program. -/
def plusLineLetterP : Program (Input D × ℕ) 𝐍𝐦 (prodBitEncoding (InputBits D) CompileProg.NB) (finBitEncoding _) :=
  lineLetterP (plusLine X) a₀ (plusLetterNP X S)

theorem plusLineLetterP_run (x : Input D) (Y : ℕ) :
    (plusLineLetterP X S a₀).run (x, Y) = plusLineLetterOf X S a₀ x Y := by
  rw [plusLineLetterP, lineLetterP_run]; rfl

/-- At the outcome, a node whose letter is a line letter is read at its letter. -/
theorem plusLineLetterOf_outcome {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y : ℕ) (hY : plusLine X (plusLetterOf X (Cp := Cp) r Y)) :
    plusLineLetterOf X S a₀ x Y = plusLetterOf X (Cp := Cp) r Y := by
  rw [plusLineLetterOf, show (plusLetterNP X S).run (x, Y) = plusLetterOf X (Cp := Cp) r Y from plusLetterP_run X S h Y]
  exact lineLetter_of _ _ hY

variable {m : ℕ} {G : Type} [Group G] [SMul G 𝐆𝐒] (c₀ : Fin (𝐌𝐋).blocks)
  (lv : (Fin m → Fin (𝐓𝐃).slotWidth) → ℕ → G) (nu : ℕ → (Fin m → Fin (𝐓𝐃).slotWidth) → 𝐆𝐒)

/-- **The data of the strings of `D⁺` at an input**: `plusStringReach` at the diagram of the input, the line letters
of its nodes and the slots of the names. -/
abbrev plusStrAt (x : Input D) :=
  plusStringReach X (routeTyping X) (concExtra X) (plusDiagram X S x) c₀ lv nu (plusLineLetterOf X S a₀ x)
    (plusLineLetterOf_isLine X S a₀ h₀ x) (plusSlotOfName X (plusLineLetterOf X S a₀ x))

/-- **The offset along a node to the right at every input.** -/
theorem plusStrAt_offR (x : Input D) (Y : ℕ) (o : Equiv.Perm (ClassVariant D DL DR C)) :
    (offRP (𝐓𝐋).σ (plusNodesP X S) (plusLineLetterP X S a₀)).run ((x, Y), o) =
      (plusStrAt X S a₀ h₀ c₀ lv nu x).offR Y o := by
  rw [offRP_run (𝐓𝐋).σ (plusNodesP X S) (plusLineLetterP X S a₀) (T := 𝐓𝐋) rfl (plusDiagram X S)
    (plusLineLetterOf X S a₀) (plusDiagram_nodes X S) (plusLineLetterP_run X S a₀) x Y o]
  rfl

/-- **The offset along a node to the dual side at every input.** -/
theorem plusStrAt_offD (x : Input D) (Y : ℕ) (o : Equiv.Perm (ClassVariant D DL DR C)) :
    (offDP (𝐓𝐋).σ (plusNodesP X S) (plusLineLetterP X S a₀)).run ((x, Y), o) =
      (plusStrAt X S a₀ h₀ c₀ lv nu x).offD Y o := by
  rw [offDP_run (𝐓𝐋).σ (plusNodesP X S) (plusLineLetterP X S a₀) (T := 𝐓𝐋) rfl (plusDiagram X S)
    (plusLineLetterOf X S a₀) (plusDiagram_nodes X S) (plusLineLetterP_run X S a₀) x Y o]
  rfl

end SymPlGH.Paper.Section14Record
