module

public import SymPlGH.Even.Direct.NodeLinesP
public import SymPlGH.Even.Direct.Route.RouteWordTabs

/-!
# The line nodes of the program of the word tables at the route

Lemma 13.23 and Section 14 (Section 13: the lines of the
route are the old letters), with the keys of the typed tables at the line nodes (Lemma 14.37).

At the route a typed letter is a line exactly when its untyped name is an old letter (`routeLifted_isLine_iff`). So the
letters of a node of the decorated program are lines at every lift, with their duals (`TabNodeLines`), exactly when
every letter of the erased word of the node and its dual carry old names; the table of these flags is computed by one
pass over the erased program (`routeLineProgram`, `routeLineProgram_getD`): the input `LNP` and its fact `hLN` of the word tables
of the route. A node whose letters carry old names, as the strip and core words do, is a line node
(`tabNodeLines_of_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB nameLetterProgram eraseProgram eraseProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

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

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))

include hML in
/-- **A typed letter of the route is a line exactly when its untyped name is an old letter** (Lemma 13.23,
`routeTD_isLine_iff`). -/
theorem routeLifted_isLine_iff (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) :
    M.isLine ((𝔗).lo l a) ↔ (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  rw [hML]
  show EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X (routeTyping X)))
    ((routeTD X (routeTyping X)).lo (typedLetter (routePerm X) (untypedLetter a) l)) ↔ _
  rw [routeTD_isLine_iff, routeTD_name_lo X (routeTyping X) (routePerm X) _ (List.getElem_mem _)]

/-- **The test of the old letters**: the untyped name of the datum letter of a letter is an old letter. -/
def routeOldGood (y : Letter) : Bool :=
  decide ((untypedLetter ((𝔛).letterOf y)).1 ∈ (routeTable X (routeTyping X)).oldLetters)

/-- **The test of the old letters as a program**: the datum letter, then a fixed table of the letters. -/
def routeOldGoodProgram : Program (ℕ × Bool) Bool PB BB :=
  (selectFramedListGetD BB false).comp ((nameLetterProgram (routeKeyData X (routeTyping X)).names).fanout
    (constant PB (listBitEncoding BB) (List.ofFn fun a : Fin (2 * (routeKeyData X (routeTyping X)).names.length) =>
      decide ((untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters))))

/-- Running the program `routeOldGoodProgram X` on `y` returns `routeOldGood X y`. -/
theorem routeOldGoodProgram_run (y : Letter) : (routeOldGoodProgram X).run y = routeOldGood X y := by
  simp only [routeOldGoodProgram, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    routeWordLetter_run X y]
  simp only [List.getElem?_ofFn]
  have hlt : ((𝔛).letterOf y : ℕ) < 2 * (routeKeyData X (routeTyping X)).names.length :=
    ((𝔛).letterOf y).isLt
  simp only [hlt, ↓reduceDIte, Option.getD_some]
  rfl

variable {Ctx : Type} {bits : BitEncoding Ctx} (PP : Program Ctx DecoProgram bits decoProgramBits)

/-- **The line table of the program of the word tables at the route**: the flags of the erased words of its nodes. -/
def routeLineProgram : Program Ctx (List Bool) bits (listBitEncoding BB) :=
  (lineTableProgram (routeOldGood X) (routeOldGoodProgram X) (routeOldGoodProgram_run X)).comp (eraseProgram.comp PP)

include hML in
/-- **The line table reads the line nodes** (`hLN` of the word tables of the route): at every node of the program the
flag is `true` exactly when the letters of the node and their duals are lines at every lift. -/
theorem routeLineProgram_getD (x : Ctx) : ∀ i < (PP.run x).length,
    ((routeLineProgram X PP).run x).getD i false = true ↔ TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) i := by
  intro i hi
  have hlen : i < (lineTable (routeOldGood X) (eraseDecorated (PP.run x))).length := by
    have h := foldl_lineFlagStep (routeOldGood X) (eraseDecorated (PP.run x)) []
    simp only [List.map_nil] at h
    rw [lineTable, h, List.length_map, WordProgram.length_readsFrom]
    simp [eraseDecorated, hi]
  simp only [routeLineProgram, Program.comp_run, eraseProgram_run, lineTableProgram_run]
  rw [List.getD_eq_getElem _ _ hlen, ← List.getD_eq_getElem _ true hlen, lineTable_getD, lineFlag_iff,
    ← word_eraseDecorated]
  unfold TabNodeLines
  constructor
  · intro h y hy l
    obtain ⟨h1, h2⟩ := h y hy
    exact ⟨(routeLifted_isLine_iff X M hML l _).mpr (of_decide_eq_true h1),
      (routeLifted_isLine_iff X M hML l _).mpr (of_decide_eq_true h2)⟩
  · intro h y hy
    obtain ⟨h1, h2⟩ := h y hy 1
    exact ⟨decide_eq_true ((routeLifted_isLine_iff X M hML 1 _).mp h1),
      decide_eq_true ((routeLifted_isLine_iff X M hML 1 _).mp h2)⟩

/-- **The letters of old names pass the test of the old letters**, with their duals. -/
theorem routeOldGood_of_old {y : Letter} (hy : y.1 ∈ (routeTable X (routeTyping X)).oldLetters) :
    routeOldGood X y = true ∧ routeOldGood X (dualLetter y) = true := by
  have key : ∀ y' : Letter, y'.1 = y.1 → routeOldGood X y' = true := fun y' e => by
    unfold routeOldGood
    rw [decide_eq_true_eq]
    have h := untypedLetter_lo (routeDatumAt X (routeTyping X)) (x := y')
      (by rw [e]; exact routeNames_old X (routeTyping X) _ hy)
    change (untypedLetter ((routeDatumAt X (routeTyping X)).lo y')).1 ∈ _
    rw [h, e]
    exact hy
  exact ⟨key y rfl, key _ rfl⟩

/-- **A letter and its dual pass the test of the old letters together**: the dual has the name of the letter. -/
theorem routeOldGood_dual (y : Letter) : routeOldGood X (dualLetter y) = routeOldGood X y := by
  have e : (untypedLetter ((𝔛).letterOf (dualLetter y))).1 = (untypedLetter ((𝔛).letterOf y)).1 := by
    show (untypedLetter ((routeDatumAt X (routeTyping X)).lo (dualLetter y))).1 =
      (untypedLetter ((routeDatumAt X (routeTyping X)).lo y)).1
    rw [EvenDatumCore.lo_dual]
    simp [untypedLetter, nameOf_dualAt]
  unfold routeOldGood
  rw [e]

end Route

end SymPlGH.Record.Direct
