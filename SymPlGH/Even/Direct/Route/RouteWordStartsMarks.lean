module

public import SymPlGH.Even.Direct.Route.RouteWordTabsWalk
public import SymPlGH.Even.Direct.FinalStartMarksEnv
public import SymPlGH.Even.Direct.Route.RouteLetterSorts

/-!
# The starts of the word tables of the route at the letters of the program

Lemmas 14.34 and 14.37: every strand of the expansion (Lemma 14.23) has a chosen start with a variable `x_τ`, a
position of the code of its reader.

The guarded reading of the starts of the start marks reads a label at a letter as the reading of the marks does,
whenever the letter fits the first start of the label and the code of that start lies below the readers of the letter
(`guardStarts_startsReading_marks`). At the route, a letter reading as many slots as the start reader of its label
fits it, so the starts of the word tables read every such letter as the reading of the start marks at the codes of the
tuple (`routeWordStarts_start_marks`); and they start dual letters alike, a letter and its dual having one sort
(`routeWordStarts_start_dual`).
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

/-! ## The guarded starts of the marks -/

section Guard

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}

/-- **The guarded reading of the starts of the start marks reads a label at a letter as the reading of the marks**
(Lemma 14.34) when the marks start no turn, the test holds at the letter whenever the label has a start, and the code of
the first start of the label lies below the readers of the letter. -/
theorem guardStarts_startsReading_marks (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
    (hslot0 : ∀ a, (slot0 a : ℕ) = 0) {mk : StartMarks} (h2 : mk.2 = []) (c : CExpr R.signature)
    (y : List (Fin d)) (decoVal vals : ℕ → R.Perms) (g : ℕ × ℕ → Fin R.letters → Bool) (lab : ℕ × ℕ)
    (a : Fin R.letters)
    (hg : ∀ s, mk.1.find? (fun s => s.1 == lab) = some s →
      g lab a = true ∧ ∀ t, y[s.2]? = some t → (t : ℕ) < R.readerCount a) :
    ((guardStarts (startsReading X ws letterCup hpos mk c y [] decoVal) g hpos).start lab a : ℕ) =
      ((marksReading X.letterOf slot0 mk.1 y vals).start lab a : ℕ) := by
  have e := startsReading_start_marksReading X ws letterCup hpos slot0 hslot0 h2 c y decoVal vals lab a
    (fun s hs => (hg s hs).2)
  rw [guardStarts_start_val, e]
  cases hf : mk.1.find? (fun s => s.1 == lab) with
  | none =>
      rw [marksReading_start_of_find?_none X.letterOf slot0 mk.1 y vals hf, hslot0]
      split_ifs <;> rfl
  | some s => rw [ite_eq_left (hg s hf).1]

end Guard

/-! ## The starts of the word tables of the route -/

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
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

set_option hygiene false in
/-- The matrices of the coupons of the route. -/
local notation "𝔪" => routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "𝔥" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The copy reorders of the route. -/
local notation "𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

set_option hygiene false in
/-- The laws of the typed datum of the route. -/
local notation "𝔩" => routeTD_laws X (routeTyping X)

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

variable {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘) (st : Ctx → MacroState)

set_option hygiene false in
/-- The word program of the state of a context. -/
local notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

set_option hygiene false in
/-- The compressed expression of the state of a context. -/
local notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

set_option hygiene false in
/-- The values of the group words at a tuple at the route. -/
local notation "𝔭" => routeWordPV X arity stP cutsP NTP KDP S

variable (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])
  (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (PP : Program Ctx DecoProgram bits decoProgramBits)

set_option hygiene false in
/-- The reading of the starts at a tuple at the route. -/
local notation "𝔡" => routeWordStarts X arity stP cutsP NTP KDP S st mk letterCup hpos₀

set_option hygiene false in
/-- The start readers of the labels at the route. -/
local notation "𝔯" => routeWordLabelStarts X st mk PP


/-- **A letter and its dual read the same start of every label in the word tables of the route** (Lemma 14.34): they
have one sort, so they fit the first start of a label alike and read as many slots. -/
theorem routeWordStarts_start_dual (x : Ctx) (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) (lab : ℕ × ℕ)
    (y : Letter) :
    ((𝔡 x z).start lab ((𝔛).letterOf (dualLetter y)) : ℕ) = ((𝔡 x z).start lab ((𝔛).letterOf y) : ℕ) := by
  have hrc : (𝔘).readerCount ((𝔛).letterOf (dualLetter y)) = (𝔘).readerCount ((𝔛).letterOf y) := by
    show (𝔘).slots ((𝔘).letterSort _) = (𝔘).slots ((𝔘).letterSort _)
    rw [(routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table y]
  have hg : startFits (𝔘).readerCount ((routeWordOffsProgram X stP cutsP NTP).run x) (mk x).1 lab
      ((𝔛).letterOf (dualLetter y)) =
      startFits (𝔘).readerCount ((routeWordOffsProgram X stP cutsP NTP).run x) (mk x).1 lab ((𝔛).letterOf y) := by
    unfold startFits
    rw [hrc]
  rw [routeWordStarts_start_val, routeWordStarts_start_val, hg, hrc]

end Route

end SymPlGH.Record.Direct
