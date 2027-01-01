module

public import SymPlGH.Even.Direct.NodeSortsP
public import SymPlGH.Even.Direct.Route.RouteWordTabs

/-!
# The sort nodes of the program of the word tables at the route

Lemma 14.36, with the keys of the typed tables (Lemma 14.37: a key is kept only when its sort action sends the
start sorts to the prescribed global reader sorts; Section 13: the global sort of a reading leg is the sort of its
typed letter).

At the route a typed letter has the readers of its untyped letter at every lift (`routeTD_readerCount_lifted`), so the
letters of a node read as many slots as the sorts of the start readers of their labels exactly when each letter and its
dual have as many readers as the untyped start reader of its label. The start readers of the labels are read off the
start marks and the start readers of the marks, the letters of the labels in the program at the labels without a start
(`envStart`, `routeWordLabelStarts`); the table of the flags of the nodes is computed by the mask of the passing letter
nodes and one pass of the line table (`routeSortProgram`, `routeSortProgram_getD`): the input `SFP` and its fact `hSF` of the word
tables of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

variable {Ctx : Type} {bits : BitEncoding Ctx} (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (st : Ctx → MacroState) (mk : Ctx → StartMarks) (PP : Program Ctx DecoProgram bits decoProgramBits)
  (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))

set_option hygiene false in
/-- The word program of the state of a context. -/
local notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

set_option hygiene false in
/-- The compressed expression of the state of a context. -/
local notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

/-- **The environment of the start readers at the route as a program**: the labels of the start marks, the start
readers of the marks and the program. -/
abbrev routeSortEnvProgram : Program Ctx (TEnv 𝔘 (Equiv.Perm (ClassVariant D DL DR C))) bits
    (tenvBits 𝔘 (Equiv.Perm (ClassVariant D DL DR C))) :=
  (constant _ (liftTableBits (Equiv.Perm (ClassVariant D DL DR C))) []).fanout
    ((constant _ (listBitEncoding (liftBits (Equiv.Perm (ClassVariant D DL DR C)))) []).fanout
      ((routeWordSkProgram MKP).fanout ((routeWordSvProgram X stP cutsP NTP PP MKP).fanout PP)))

/-- **The table of the sort nodes of the program of the word tables at the route**: the flags of the nodes whose
letters and their duals have as many readers as the start readers of their labels. -/
def routeSortProgram : Program Ctx (List Bool) bits (listBitEncoding BB) :=
  (sortFlagTableProgram (tenvBits 𝔘 (Equiv.Perm (ClassVariant D DL DR C)))
    (startSortGoodProgram 𝔛 (nameLetterProgram (routeKeyData X (routeTyping X)).names) (𝔘).readerCount)).comp
    (PP.fanout (routeSortEnvProgram X stP cutsP NTP PP MKP))

variable (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
  (hMK : ∀ x, MKP.run x = (mk x).1)

include hst hcutsP hb hMK in
/-- **The environment computed reads the start readers of the labels at the route** (`routeWordLabelStarts`). -/
theorem envStart_routeSortEnvP (x : Ctx) :
    envStart 𝔛 ((routeSortEnvProgram X stP cutsP NTP PP MKP).run x) = routeWordLabelStarts X st mk PP x := by
  have h1 := routeTokensWordsProgram_run (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
    (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) stP st hst cutsP hcutsP NTP hb x
  have e2 : (routeWordSkProgram MKP).run x = (mk x).1.map Prod.fst := by
    simp only [routeWordSkProgram, Program.comp_run, mapFramedList_run, hMK x]
    rfl
  have e3 : (routeWordSvProgram X stP cutsP NTP PP MKP).run x =
      startReaders (labelDefault 𝔛 (PP.run x)) (CExpr.liftOffsets 𝔗 𝔛 (𝔴 x) (𝔠 x)) (mk x).1 := by
    simp only [routeWordSvProgram, Program.comp_run, Program.fanout_run]
    erw [h1, liftOffsetsProgram_run, hMK x, startReadersProgram_run _ _ (routeWordLetter_run X)]
  funext lab
  simp only [routeSortEnvProgram, Program.fanout_run, constant_run, envStart, e2, e3]
  exact startReaders_lookup (labelDefault 𝔛 (PP.run x)) (CExpr.liftOffsets 𝔗 𝔛 (𝔴 x) (𝔠 x)) lab (mk x).1

include hst hcutsP hb hMK in
/-- **The table of the sort nodes reads the sort nodes** (`hSF` of the word tables of the route): at every node of the
program the flag is `true` exactly when every letter of the node and its dual read as many slots as the sort of the
start reader of its label, typed at its lift. -/
theorem routeSortProgram_getD (x : Ctx) : ∀ i < (PP.run x).length,
    ((routeSortProgram X stP cutsP NTP PP MKP).run x).getD i false = true ↔
      ∀ d ∈ (PP.run x).word i,
        (𝔘).readerCount ((𝔛).letterOf d.1) = (routeTDatum X).slots ((routeTDatum X).letterSort
          ((𝔗).lo (routeWordLabelStarts X st mk PP x d.2.1).1 (routeWordLabelStarts X st mk PP x d.2.1).2)) ∧
        (𝔘).readerCount ((𝔛).letterOf (dualLetter d.1)) = (routeTDatum X).slots ((routeTDatum X).letterSort
          ((𝔗).lo (routeWordLabelStarts X st mk PP x d.2.1).1 (routeWordLabelStarts X st mk PP x d.2.1).2)) := by
  intro i hi
  have hrc : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (𝔘).letters),
      (routeTDatum X).slots ((routeTDatum X).letterSort ((𝔗).lo l a)) = (𝔘).readerCount a :=
    fun l a => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X) l a
  have hrun : (routeSortProgram X stP cutsP NTP PP MKP).run x = sortFlagTable (startSortGood 𝔛 (𝔘).readerCount
      ((routeSortEnvProgram X stP cutsP NTP PP MKP).run x)) (PP.run x) :=
    sortFlagTableProgram_run _ _ _ (startSortGoodProgram_run 𝔛 _ (routeWordLetter_run X) (𝔘).readerCount) _ _
  rw [hrun, sortFlagTable_getD _ (startSortGood_dual 𝔛 (𝔘).readerCount _) _ hi]
  refine forall₂_congr fun d _ => ?_
  rw [startSortGood, decide_eq_true_iff, envStart_routeSortEnvP X stP cutsP NTP st mk PP MKP hst hcutsP hb hMK x,
    hrc]
  rfl

/-- **The letters of a node read as many slots as the sorts of the start readers of their labels at the route** when
each letter and its dual have as many readers as the untyped start reader of its label (`routeTD_readerCount_lifted`):
the condition `TabNodeSorts` of the keys of the word tables from the readers of the untyped letters. -/
theorem routeSorts_of_readers (P : DecoProgram) (st' : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (𝔘).letters)
    {i : ℕ} (h : ∀ d ∈ P.word i, (𝔘).readerCount ((𝔛).letterOf d.1) = (𝔘).readerCount (st' d.2.1).2 ∧
      (𝔘).readerCount ((𝔛).letterOf (dualLetter d.1)) = (𝔘).readerCount (st' d.2.1).2) :
    ∀ d ∈ P.word i,
      (𝔘).readerCount ((𝔛).letterOf d.1) = (routeTDatum X).slots ((routeTDatum X).letterSort
          ((𝔗).lo (st' d.2.1).1 (st' d.2.1).2)) ∧
        (𝔘).readerCount ((𝔛).letterOf (dualLetter d.1)) = (routeTDatum X).slots ((routeTDatum X).letterSort
          ((𝔗).lo (st' d.2.1).1 (st' d.2.1).2)) := by
  intro d hd
  have hrc : (routeTDatum X).slots ((routeTDatum X).letterSort ((𝔗).lo (st' d.2.1).1 (st' d.2.1).2)) =
      (𝔘).readerCount (st' d.2.1).2 :=
    routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X) _ _
  rw [hrc]
  exact h d hd

end Route

end SymPlGH.Record.Direct
