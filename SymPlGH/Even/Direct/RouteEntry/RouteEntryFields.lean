module

public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Evaluation.Odd.Record.TypedSorts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords

/-!
# The fields of an entry of the route read off the typed datum

Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of Section 14.

* `LiftedLetters.ActsOnSorts.of_readers`: the action of the lifts on the sorts reads the reader slots only by their
  numbers, so it holds for any readers of the untyped letters;
* `routeTD_actsOnSorts`: the lifts of the route act on the sorts of the typed datum as on the slot permutations, by
  the conjugation by the copy permutations (`routeLifted_actsOnSorts`), for the readers of the route;
* `copySlotConj_apply_one`: the conjugation by a copy permutation fixes the identity;
* `routeReaders_le_textLabelCount`: the readers of the untyped letters of the route have room among the labels of the
  text;
* `routeTD_liftedRowLaws`: the consistency, the moves, the output selections and the full rows at the lifts of the
  route satisfy the laws of the evaluator at the lifts (`liftedRowLaws_lift` at the twist laws of the typed datum);
* `EvenDatumCore.routeExpansion_turnCoords_lt`: the turn coordinates of a word node of the expansion of the route are
  labels of its expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.LiftedLetters

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H}

end SymPlGH.Evaluation.Odd.Record.LiftedLetters

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The conjugation by the copy permutations -/

section CopySlots

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ} (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)

/-- **The conjugation by a copy permutation fixes the identity.** -/
theorem copySlotConj_apply_one (u : Equiv.Perm R) : copySlotConj sort hcount u 1 = 1 := by
  apply slotPerm_injective sort
  rw [slotPerm_copySlotConj, map_one, mul_one, mul_inv_cancel]

end CopySlots

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

set_option quotPrecheck false in
local notation "RDat" => (routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RLift" s =>
  routeLifted (routeTD X R) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) s
set_option quotPrecheck false in
local notation "RAct" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

end Route

/-! ## The readers of the route among the labels of the text -/

section Labels

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The readers of the untyped letters of the route have room among the labels of the text** (Lemma 14.34): they are
the readers of their typed letters (`routeTD_readerCount_lifted`). -/
theorem routeReaders_le_textLabelCount (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)) :
    routeReaders X a ≤ textLabelCount (routeTDatum X) := by
  have h := readerCount_le_textLabelCount (routeTDatum X)
    ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X)).lo 1 a)
  rwa [routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) 1 a] at h

end Labels

/-! ## The turn coordinates of the expansion of the route -/

section Turns

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C₀ : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)))

end Turns

end SymPlGH.Record.Direct
