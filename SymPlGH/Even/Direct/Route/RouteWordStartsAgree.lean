module

public import SymPlGH.Even.Direct.Route.RouteWordStartsMarks
public import SymPlGH.Even.Direct.Route.RouteTextLayout

/-!
# The starts of the word tables of the route and the starts of the decorations of the walk

Lemmas 14.34 and 14.37: every strand of the expansion (Lemma 14.23) has a chosen start with a variable `x_τ`, a
position of the code of its reader.

The starts of the word tables of the route read a letter as the reading of the start marks at the codes of the tuple
when every mark is a reader variable of the compressed expression (its kind a letter), the codes at the marks lie
below the readers of those letters, and the letter reads as many slots as the letter of every mark of its label
(`routeWordStarts_start_marks_of`): the lifted offsets have the kinds of the variables as first components
(`map_fst_liftOffsets`). So at every letter of a decorated program whose letters read as many slots as the letters
of the marks of their labels, the starts of the word tables are those of any reading of the decorations with the
starts of the reading of the marks (`routeWordStarts_agree`), the hypothesis `hag` of the parts of the fold at the
reading of the decorations of the walk. The reading of the start marks reads the tuple only at the variables of the
marks (`marksReading_start_congr`).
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

section Marks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}

end Marks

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

/-- **The starts of the word tables of the route read a letter as the reading of the start marks at the codes of the
tuple** (Lemma 14.34) when the marks start no turn, every mark is a variable of the compressed expression of
the kind of a letter (`hkind`), the code at the mark lies below the readers of that letter (`hdec`), and the letter
reads as many slots as the letter of every mark of the label (`hsort`). -/
theorem routeWordStarts_start_marks_of (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b) (x : Ctx)
    (z : Fin (arity x) → Fin (routeTDatum X).slotWidth)
    (slot0 : (a : Fin (𝔘).letters) → Fin ((𝔘).readerCount a)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0)
    (vals : ℕ → (𝔘).Perms) (hmk2 : (mk x).2 = [])
    (hkind : ∀ s ∈ (mk x).1, ∃ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a'))
    (hdec : ∀ s ∈ (mk x).1, ∀ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a') →
      ∀ t, ((routeWordCodesProgram X KDP).run (x, List.ofFn z))[s.2]? = some t → (t : ℕ) < (𝔘).readerCount a')
    (lab : ℕ × ℕ) (a : Fin (𝔘).letters)
    (hsort : ∀ s ∈ (mk x).1, s.1 = lab → ∀ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a') →
      (𝔘).readerCount a = (𝔘).readerCount a') :
    ((𝔡 x z).start lab a : ℕ) =
      ((marksReading (𝔛).letterOf slot0 (mk x).1 ((routeWordCodesProgram X KDP).run (x, List.ofFn z)) vals).start lab a :
        ℕ) := by
  refine guardStarts_startsReading_marks 𝔛 (𝔴 x) letterCup hpos₀ slot0 hslot0 hmk2 (𝔠 x)
    ((routeWordCodesProgram X KDP).run (x, List.ofFn z)) _ vals _ lab a fun s hf => ?_
  have hmem := List.mem_of_find?_eq_some hf
  have hlab : s.1 = lab := by simpa using List.find?_some hf
  obtain ⟨a', ha'⟩ := hkind s hmem
  have hk := congrArg (fun l => l[s.2]?) (map_fst_liftOffsets 𝔗 𝔛 (𝔴 x) (𝔠 x))
  simp only [List.getElem?_map, ha'] at hk
  obtain ⟨⟨k, π⟩, ho, hk'⟩ := Option.map_eq_some_iff.mp hk
  simp only at hk'
  subst hk'
  have hsort' : (𝔘).readerCount a = (𝔘).readerCount a' := hsort s hmem hlab a' ha'
  refine ⟨?_, fun t ht => hsort' ▸ hdec s hmem a' ha' t ht⟩
  unfold startFits
  rw [routeWordOffsProgram_run X stP cutsP NTP st hst hcutsP hb x, hf]
  simp only [List.getD_eq_getElem?_getD, ho, Option.getD_some, hsort', beq_self_eq_true]

end Route

end SymPlGH.Record.Direct
