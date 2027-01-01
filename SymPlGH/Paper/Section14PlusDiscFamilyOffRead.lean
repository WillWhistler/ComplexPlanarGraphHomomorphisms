module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Paper.Section14PlusExpCoords

/-! Arity of genuine bends with their reader layers in the concrete expansion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner


section Read
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))

theorem coAr_wordCup (w : Word) :
    Expr.arity (wordCup lo (letterCupOf lo hd) w) = 6 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordCup, arity_castTarget]
    simp only [Expr.arity, ih, letterCupOf, arity_castTarget, arity_castSource, List.length_cons]
    omega

theorem coAr_wordCap (w : Word) :
    Expr.arity (wordCap lo (letterCapOf lo hd) w) = 6 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordCap, arity_castSource]
    simp only [Expr.arity, ih, letterCapOf, arity_castTarget, arity_castSource, List.length_cons]
    omega

theorem coAr_readCup (w : Word) :
    Expr.arity (readCup lo (letterCupOf lo hd) w) = 12 * w.length + 3 := by
  rw [readCup, Expr.arity, coAr_wordCup, arity_readsOn_ec]
  simp only [List.length_map, List.length_append, WordNode.dualWord, List.length_reverse]
  omega

theorem coAr_readCap (w : Word) :
    Expr.arity (readCap lo (letterCapOf lo hd) w) = 12 * w.length + 3 := by
  rw [readCap, Expr.arity, coAr_wordCap, arity_readsOn_ec]
  simp only [List.length_map, List.length_append, WordNode.dualWord, List.length_reverse]
  omega

end Read

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)


theorem coAr_cup_map (w : Word) :
    ((plusX X R ex).cup w).map Expr.arity = some (12 * w.length + 3) :=
  congrArg some (coAr_readCup (R := plusRD X R ex) (plusLo X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) w)

theorem coAr_cap_map (w : Word) :
    ((plusX X R ex).cap w).map Expr.arity = some (12 * w.length + 3) := by
  simp only [plusX, datumExpansionAt, wordCapAt_noRail, Option.map_some]
  exact congrArg some (coAr_readCap (R := plusRD X R ex) (plusLo X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) w)

theorem coAr_cup (w : Word) {e} (he : (plusX X R ex).cup w = some e) :
    Expr.arity e = 12 * w.length + 3 := by
  have h := coAr_cup_map X R ex w
  rw [he, Option.map_some] at h
  exact Option.some.inj h

theorem coAr_cap (w : Word) {e} (he : (plusX X R ex).cap w = some e) :
    Expr.arity e = 12 * w.length + 3 := by
  have h := coAr_cap_map X R ex w
  rw [he, Option.map_some] at h
  exact Option.some.inj h


end SymPlGH.Paper.Section14Composite
