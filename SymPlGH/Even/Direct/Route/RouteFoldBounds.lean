module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteCutsAt
public import SymPlGH.Even.Direct.Replay.ReplayRespellProgram
public import SymPlGH.Even.Direct.Route.RouteReplayLedger
public import SymPlGH.Even.Direct.Route.RouteLabelledOp

/-!
# The state of the text and the bounds of the labels of the fold at the route

Lemma 14.36 (the labels of the fold), Lemmas 14.36 and 14.37 (Theorem 14.1:
the programs of the walk), with the quotient lemma, Lemma 12.4.

The state of the text at an input is the respelled final state of the replay of the design of the route, computed by
the program of the replay followed by the respelling (`routeTextStProgram`, `routeTextStProgram_run`). The labels of the fold take
their values in `Fin (routeFoldR X n)`, a bound above the slot width, the number of the text labels, the slots of the
readers of the typed and the untyped letters, the twisted products of the slot permutations by the lifts and `n`
(`routeFoldR_slotWidth` and the other bounds).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators


attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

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
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)

/-- **The twisted product of the slot permutations by the lifts is finite**, through its pairs. -/
abbrev routeFoldGFintype : Fintype 𝔊 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

attribute [local instance] routeFoldGFintype

/-- **The bound of the labels of the fold at the route**: above the slot width, the number of the text labels, the
slots of the readers of the typed and the untyped letters, the twisted products and `n`. -/
def routeFoldR (n : ℕ) : ℕ :=
  (routeTDatum X).slotWidth + textLabelCount (routeTDatum X) +
    Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) +
    Fintype.card (Σ a : Fin (𝐂₀.datum 𝐟 𝐜).letters, Fin (routeReaders X a)) + Fintype.card 𝔊 + n + 1

variable (n : ℕ)

/-- The fold bound is positive. -/
theorem routeFoldR_pos : 0 < routeFoldR X n := by unfold routeFoldR; omega

/-- The fold bound is nonzero. -/
instance routeFoldR_neZero : NeZero (routeFoldR X n) := ⟨(routeFoldR_pos X n).ne'⟩

/-- The fold bound dominates the slot width. -/
theorem routeFoldR_slotWidth : (routeTDatum X).slotWidth ≤ routeFoldR X n := by unfold routeFoldR; omega

/-- The fold bound dominates the number of text labels. -/
theorem routeFoldR_textLabels : textLabelCount (routeTDatum X) ≤ routeFoldR X n := by unfold routeFoldR; omega

/-- The fold bound dominates the number of slots. -/
theorem routeFoldR_slots :
    Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ routeFoldR X n := by
  unfold routeFoldR; omega

/-- The fold bound dominates the number of readers. -/
theorem routeFoldR_readers :
    Fintype.card (Σ a : Fin (𝐂₀.datum 𝐟 𝐜).letters, Fin (routeReaders X a)) ≤ routeFoldR X n := by
  unfold routeFoldR; omega

/-- The fold bound dominates the number of twists. -/
theorem routeFoldR_twists : Fintype.card 𝔊 ≤ routeFoldR X n := by unfold routeFoldR; omega

/-- The fold bound dominates `n + 1`. -/
theorem routeFoldR_extra : n + 1 ≤ routeFoldR X n := by unfold routeFoldR; omega

/-- The first label value. -/
def routeFoldDfl : Fin (routeFoldR X n) := ⟨0, routeFoldR_pos X n⟩

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {m : ℕ}
  (Cp : FramedCyclicPresentation D m) (finite : Cp.HasFiniteRawType)

/-- **The program of the state of the text**: the final state of the replay of the design of the route, respelled. -/
def routeTextStProgram : Program (Input D) MacroState (InputBits D) macroStateBits :=
  respellStateProgram.comp
    ((projectFirst macroStateBits (scalarLedgerBits (routeReplayLedger X d).G (routeReplayLedger X d).k)).comp
      (routeDesignAt X d Cp finite).replay)

/-- Running the program `routeTextStProgram X d Cp finite` on `x` returns `respellState ((routeDesignAt X
d Cp finite).replay.run x).1`. -/
theorem routeTextStProgram_run (x : Input D) :
    (routeTextStProgram X d Cp finite).run x = respellState ((routeDesignAt X d Cp finite).replay.run x).1 := by
  simp only [routeTextStProgram, Program.comp_run, projectFirst_run, respellStateProgram_run]

end Route

end SymPlGH.Record.Direct
