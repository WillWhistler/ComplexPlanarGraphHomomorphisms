module

public import SymPlGH.Even.Direct.Route.RouteWordStartsAgree

/-!
# The starts of the word tables of the route at the letters of chosen nodes of a decorated program

Lemmas 14.34 and 14.37.

The agreement of the starts of the word tables with a reading of the decorations (`routeWordStarts_agree`) asks the
letters of the program to read as many slots as the letters of the marks of their labels. At the nodes of a chosen set
`good` (the word nodes read by the terms) it needs that only there (`routeWordStarts_agree_on`): a letter of a node
outside the set, such as a placeholder letter of a unit node of a value word, need not carry the name of a letter of
the decorated replay.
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

/-- **The starts of the word tables of the route are those of a reading of the decorations at the letters of the
chosen nodes of a decorated program** (Lemma 14.34): `routeWordStarts_start_marks_of` at every letter of a
node of `good`, whose letters read as many slots as the letters of the marks of their labels (`hsortP`). -/
theorem routeWordStarts_agree_on (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b) (x : Ctx)
    (z : Fin (arity x) → Fin (routeTDatum X).slotWidth)
    (slot0 : (a : Fin (𝔘).letters) → Fin ((𝔘).readerCount a)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0)
    (vals : ℕ → (𝔘).Perms) (hmk2 : (mk x).2 = [])
    (hkind : ∀ s ∈ (mk x).1, ∃ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a'))
    (hdec : ∀ s ∈ (mk x).1, ∀ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a') →
      ∀ t, ((routeWordCodesProgram X KDP).run (x, List.ofFn z))[s.2]? = some t → (t : ℕ) < (𝔘).readerCount a')
    (Ps : DecoProgram) (good : ℕ → Prop)
    (hsortP : ∀ i, good i → ∀ u ∈ Ps.word i, ∀ s ∈ (mk x).1, s.1 = u.2.1 → ∀ a',
      (CExpr.varKinds (𝔠 x))[s.2]? = some (some a') → (𝔘).readerCount ((𝔛).letterOf u.1) = (𝔘).readerCount a')
    (Dr : DecoReading 𝔘)
    (hD : ∀ lab a, (Dr.start lab a : ℕ) =
      ((marksReading (𝔛).letterOf slot0 (mk x).1 ((routeWordCodesProgram X KDP).run (x, List.ofFn z)) vals).start lab a :
        ℕ)) :
    ∀ i, good i → ∀ u ∈ Ps.word i,
      ((𝔡 x z).start u.2.1 ((𝔛).letterOf u.1) : ℕ) = (Dr.start u.2.1 ((𝔛).letterOf u.1) : ℕ) :=
  fun i hi u hu => (routeWordStarts_start_marks_of X arity stP cutsP NTP KDP S st mk letterCup hpos₀ hst hcutsP hb x
    z slot0 hslot0 vals hmk2 hkind hdec u.2.1 ((𝔛).letterOf u.1) (hsortP i hi u hu)).trans (hD _ _).symm

end Route

end SymPlGH.Record.Direct
