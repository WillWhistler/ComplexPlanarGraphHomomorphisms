module

public import SymPlGH.Paper.Section14PlusDirEntries
public import SymPlGH.Paper.Section14PlusTableRead
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsStrings
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDt

/-!
# The entries of the nodes at `D⁺`, read at the input of the query of the fold (proof of Lemma 14.36)

At `D⁺` the entries of the nodes of the program (`nodeEntry`) are read at the input `((x, t), zs)` of the query of the
labels of the fold: the codes of the nodes of the diagram (`plusNodesDP`), the labels of the catalogue at the places
of the names (`plusPosNameP`) and of the slots (`plusPosBP`) through the query of the maps of the catalogue
(`plusLabQP`), and the line letters of the nodes (`plusLineLetterP`) as factors (`plusDirEntriesP`). When the labels
at these places are the codes of the names of the leaves and of the bijections of the slots (the facts `hnu`, `hbv` of
the layout of the fold), the program prints the entries of the nodes (`plusDirEntriesP_eq`, the fact `hent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
local notation "𝐍" => natBitEncoding
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding)
  (listBitEncoding (finBitEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))

/-- The number of a code below `n`. -/
def finValP (n : ℕ) : Program (Fin n) ℕ (finBitEncoding n) 𝐍 := ofFiniteDomain (finBitEncoding n) 𝐍 Fin.val

@[simp] theorem finValP_run (n : ℕ) (v : Fin n) : (finValP n).run v = v.val := rfl

variable (x₀ : 𝐒𝐥) (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (a₀ : 𝐍𝐦)

/-- The input of the fold, at the input of the query. -/
def qX : Program (((Input D × ℕ) × List (Fin 𝐝)) × ℕ) (Input D) (prodBitEncoding (𝐐𝐁) 𝐍) (InputBits D) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))

/-- **The codes of the nodes at the input of the query.** -/
def plusDirNodesP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List (ℕ × ℕ × ℕ)) (𝐐𝐁)
    (listBitEncoding (prodBitEncoding 𝐍 (prodBitEncoding 𝐍 𝐍))) :=
  (plusNodesDP X S).comp ((projectFirst _ _).comp (projectFirst _ _))

/-- **The label of the catalogue at a place, at the input of the query**, through the query of the maps of the
catalogue. -/
def plusDirLabP : Program (((Input D × ℕ) × List (Fin 𝐝)) × ℕ) ℕ (prodBitEncoding (𝐐𝐁) 𝐍) 𝐍 :=
  (finValP r').comp ((plusLabQP X S x₀ restP hK).comp
    (((qX X).fanout (projectSecond _ _)).fanout ((projectSecond _ _).comp (projectFirst _ _))))

/-- **The place of the name key of a node, at the input of the query.** -/
def plusDirPosNameP : Program (((Input D × ℕ) × List (Fin 𝐝)) × ℕ) ℕ (prodBitEncoding (𝐐𝐁) 𝐍) 𝐍 :=
  (plusPosNameP (D := D)).comp ((qX X).fanout (projectSecond _ _))

/-- **The place of the slot key of a node, at the input of the query.** -/
def plusDirPosBP : Program (((Input D × ℕ) × List (Fin 𝐝)) × ((ℕ × ℕ) × ℕ)) ℕ
    (prodBitEncoding (𝐐𝐁) (prodBitEncoding (prodBitEncoding 𝐍 𝐍) 𝐍)) 𝐍 :=
  (plusPosBP X S).comp (((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))).fanout
    (projectSecond _ _))

/-- **The factor of a node, at the input of the query**: the number of its line letter. -/
def plusDirFacP : Program (((Input D × ℕ) × List (Fin 𝐝)) × ℕ) ℕ (prodBitEncoding (𝐐𝐁) 𝐍) 𝐍 :=
  (finValP _).comp ((plusLineLetterP X S a₀).comp ((qX X).fanout (projectSecond _ _)))

/-- **The entries of the nodes at `D⁺`, at the input of the query.** -/
def plusDirEntriesP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List (List ℕ)) (𝐐𝐁)
    (listBitEncoding (listBitEncoding 𝐍)) :=
  dirEntriesP (plusDirNodesP X S)
    (dirNodeEntP (plusDirNodesP X S) (plusDirLabP X S x₀ restP hK) (plusDirPosNameP X) (plusDirPosBP X S)
      (plusDirFacP X S a₀))

variable {G Nm Z : Type*} [Group G] [SMul G Nm] {nG nN : ℕ}

/-- **The entries of the nodes at `D⁺` are printed** (the fact `hent` of `dirQueryP_run_eq`): at an input `x` whose run
has an outcome, with the diagram `Dg` of the outcome, the places `posName`, `posB` of the keys, the labels of the
catalogue at the places of the names of the leaves the codes of their names and at the places of the slots with a child
the codes of their bijections (the facts `hnu`, `hbv` of the layout of the fold), the program prints the entries of the
nodes of the diagram, with the numbers of the line letters of the nodes as factors. -/
theorem plusDirEntriesP_eq (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) (Dg : RibbonDiagram)
    (hnodes : (plusNodesDP X S).run x = Dg.nodes.map PNode.code) (posB : ℕ → ℕ → ℕ → ℕ)
    (hb : ∀ Y c ch, (plusPosBP X S).run (x, ((Y, c), ch)) = posB Y c ch)
    (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (codeG : G → Fin nG) (codeN : Nm → Fin nN) (z : Z)
    (hnu : ∀ Y, Dg.progNode Y = .leaf →
      ((plusLabQP X S x₀ restP hK).run ((x, plusPosName Y), zs)).val = codeN (nu Y z))
    (hbv : ∀ Y c ch, Dg.slotChild Y c = some ch →
      ((plusLabQP X S x₀ restP hK).run ((x, posB Y c ch), zs)).val = codeG (Dg.bSlot (lv z) Y c ch)) :
    (plusDirEntriesP X S x₀ restP hK a₀).run ((x, t), zs) =
      (List.range Dg.nodes.length).map
        (nodeEntry Dg lv nu codeG codeN (fun Y => ((plusLineLetterP X S a₀).run (x, Y)).val) z) := by
  refine dirEntriesP_eq ((x, t), zs) z plusPosName posB ?_ (fun Y => ?_) (fun Y c ch => ?_) (fun Y hY => ?_)
    (fun Y c ch h => ?_) (fun Y => ?_)
  · simp only [plusDirNodesP, Program.comp_run, projectFirst_run, hnodes]
  · simp only [plusDirPosNameP, Program.comp_run, Program.fanout_run, qX, projectFirst_run, projectSecond_run,
      plusPosNameP_run]
  · simp only [plusDirPosBP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hb]
  · simp only [plusDirLabP, Program.comp_run, Program.fanout_run, qX, projectFirst_run, projectSecond_run,
      finValP_run]
    exact hnu Y hY
  · simp only [plusDirLabP, Program.comp_run, Program.fanout_run, qX, projectFirst_run, projectSecond_run,
      finValP_run]
    exact hbv Y c ch h
  · simp only [plusDirFacP, Program.comp_run, Program.fanout_run, qX, projectFirst_run, projectSecond_run,
      finValP_run]

end SymPlGH.Paper.Section14Record
