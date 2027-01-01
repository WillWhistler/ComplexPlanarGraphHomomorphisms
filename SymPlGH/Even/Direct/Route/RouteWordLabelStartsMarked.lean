module

public import SymPlGH.Even.Direct.Route.RouteWordTabs

/-!
# The start readers of the marked labels of the route

Lemmas 14.34 and 14.37: every strand of the expansion (Lemma 14.23) has a chosen start with a variable `x_τ`, a
position of the code of its reader.

When the labels of the start marks are distinct, the start reader of the label of a mark is the letter of the kind of
its variable, at its lift offset (`routeStart_of_mark`). At the route the start reader of the label of a mark reads as
many slots as the kind of its variable (`routeWordLabelStarts_marked`): the typed letters read the readers of their
untyped letters. A letter of a node passing the sort condition of the keys (`TabNodeSorts`) therefore reads as many
slots as the letter of every mark of its label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The start reader of the label of a mark is the letter of the kind of its variable** at its lift offset, when the
labels of the marks are distinct. -/
theorem routeStart_of_mark (c : CExpr R₀.signature) (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (hnd : (mk.1.map Prod.fst).Nodup) {s : (ℕ × ℕ) × ℕ} (hs : s ∈ mk.1) {a' : Fin R₀.letters}
    (ha : (CExpr.varKinds c)[s.2]? = some (some a')) :
    ∃ π, routeStart T X ws c mk a₀ s.1 = (π, a') := by
  have hfind : mk.1.find? (fun t => t.1 == s.1) = some s := by
    cases h : mk.1.find? (fun t => t.1 == s.1) with
    | none =>
        have := List.find?_eq_none.mp h s hs
        simp at this
    | some s₀ =>
        have hm := List.mem_of_find?_eq_some h
        have hp := List.find?_some h
        simp only [beq_iff_eq] at hp
        exact congrArg some (List.inj_on_of_nodup_map hnd hm hs hp)
  have hl := congrArg (fun l => l[s.2]?) (map_fst_liftOffsets T X ws c)
  simp only [List.getElem?_map] at hl
  rw [ha] at hl
  cases hk : (CExpr.liftOffsets T X ws c)[s.2]? with
  | none => rw [hk] at hl; cases hl
  | some kπ =>
      obtain ⟨k, π⟩ := kπ
      rw [hk] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      refine ⟨π, ?_⟩
      unfold routeStart
      rw [hfind]
      simp only [hk]

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable {Ctx : Type} {bits : BitEncoding Ctx} (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (PP : Program Ctx DecoProgram bits decoProgramBits) (x : Ctx)

/-- **The start reader of the label of a mark at the route reads as many slots as the kind of its variable**
(Lemmas 14.34 and 14.37): when the labels of the marks are distinct, the start reader of the label
of a mark with a reader variable of kind `a'` is the letter `a'` at a lift, and the typed letters read the readers of
their untyped letters (`routeTD_readerCount_lifted`). -/
theorem routeWordLabelStarts_marked (hnd : ((mk x).1.map Prod.fst).Nodup) :
    ∀ s ∈ (mk x).1, ∀ a', (CExpr.varKinds ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
      (routeTableSide X).NT (routeCutsOf X) (st x)))[s.2]? = some (some a') →
      ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).slots
        (((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterSort
          ((routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))).lo
              (routeWordLabelStarts X st mk PP x s.1).1 (routeWordLabelStarts X st mk PP x s.1).2)) =
        ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).readerCount a' := by
  intro s hs a' ha
  obtain ⟨π, hπ⟩ := routeStart_of_mark (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X)))
    ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
    (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) _ (mk x)
    (labelDefault ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (PP.run x)) hnd hs ha
  have e : routeWordLabelStarts X st mk PP x s.1 = (π, a') := hπ
  rw [e]
  exact routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) π a'

end Route

end SymPlGH.Record.Direct
