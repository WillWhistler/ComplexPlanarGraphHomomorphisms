module

public import SymPlGH.Paper.Section14PlusHidReindex
public import SymPlGH.Paper.Section14PlusDiscFamilyRootAtomProgram

/-!
# The names from the search in the reindexed names of the root (Lemma 14.36, Lemma 14.55 (b))

The reindexed names of the root at the names from the search (`hidR` at `plusHidR`) are the reindexed names and codes
of the search (`plusHidRR_eq_hidR`). The program of the reindexed names at the program of the names from the search
(`plusHidRootP`) prints them on the domain of every closed text of an outcome (`plusHidRootP_hhid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run addP addP_run
  subP subP_run ltP ltP_run leP leP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run takeP takeP_run enumProgram enumProgram_run)

section Route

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The slot width of the expansion. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))
/-- The input of the program: an input, a turn index and a tuple. -/
local notation "𝐉𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐬𝐰))

variable (x₀ : 𝐒𝐥)

/-- **The reindexed names and codes of the search are the reindexed names of the root at the names from the search.** -/
theorem plusHidRR_eq_hidR (r : Record) (t : PlusClosedText X Cp r) (z : PlusTextTuple X r t) (n : ℕ) :
    plusHidRR X x₀ r t z n = hidR X (plusHidR X x₀) r t z n := by
  unfold plusHidRR hidR plusRootAtom
  rfl

/-- **The program of the reindexed names of the root at the program of the names from the search.** -/
def plusHidRootP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Fin 𝐝) 𝐉𝐁 (finBitEncoding 𝐝) :=
  hidRP X S (plusHidP X S (plusKDP X S) x₀)

/-- **The program prints the reindexed names of the root at the names from the search** (the fact `hhid` of the query
of the fold through the component `H`), on the domain of every closed text of an outcome. -/
theorem plusHidRootP_hhid (words : List GroupWordNode) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z →
        ∀ j, (plusHidRootP X S x₀).run ((x, j), List.ofFn z) = hidR X (plusHidR X x₀) r t z j :=
  hidRP_hhid X S (plusHidR X x₀) (plusHidP X S (plusKDP X S) x₀) words
    (plusHidP_hhid X S (plusKDP X S) x₀ (plusKDP_run X S) words)

end Route

end SymPlGH.Paper.Section14Record
