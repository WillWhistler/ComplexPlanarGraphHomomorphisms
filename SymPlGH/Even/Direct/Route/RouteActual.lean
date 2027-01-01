module

public import SymPlGH.Even.Direct.Route.RouteDatumAt
public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.Even.EvenIslandInputs
public import SymPlGH.Even.Direct.Even.EvenReplayLaws
public import SymPlGH.Even.Direct.CornerLaws

/-!
# The replay table of the route is actual

See Section 14.

At every typing the replay table of the route is actual (`routeActualFor`): its old letters are actual, its old coupons
are nonzero multiples of compressions of actual placed gadgets at their own types, made of old letters and zero off
them, and the passages of the codes through its letters are nonzero multiples of compressions of actual placed
crossings. The physical words and the currents of the old letters are those of the packets of their keys
(`routeFine_key`, `routeCurrent_key`), and every old letter is the letter of its key (`routeOldLetters_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The replay table of the route is actual** (for Lemma 14.13). -/
theorem routeActualFor :
    ReplayTable.ActualFor D.residuePalette (routeLetters X).ι (routeTable X R) (routeLetters X).fine
      (routeLetters X).embed (routeLetters X).current (routeTableInputs X).couponType (routeLetters X).codeWord
      (routeLetters X).codeCurrent (routeLetters X).codeEmbed where
  letter x hx := (routeTableInputs X).replayTable_actualLetter (route_fd X) R x hx
  coupons l hl := by
    obtain ⟨G, σ, hσ, hG⟩ := (routeTableInputs X).tableCoupon_actual l hl
    have hold := (routeTableInputs X).tableCoupon_typeLetters l hl
    exact ⟨G, σ, hσ, fun o i vo vi => hG o i ((routeTable X R).valid_old_dim hold.2 vo)
      ((routeTable X R).valid_old_dim hold.1 vi)⟩
  typeLetters l hl := (routeTableInputs X).tableCoupon_typeLetters l hl
  offType l hl U V h o i := (routeTableInputs X).tableCoupon_offType l hl U V h o i
  codes c _ x hx o := by
    obtain ⟨k, rfl⟩ := ((routeLetters X).mem_oldLetters x).mp hx
    exact (routeLetters X).codeCrossing c k o
  codeMate c _ x hx j i a b := (routeLetters X).codeMate c (x, false) hx j i a b

/-- Every old letter of the table is the letter of its key. -/
theorem routeOldLetters_keys : ∀ x ∈ (routeTable X R).oldLetters,
    tableLetterIndex D DL DR ((routeLetters X).keyOf x) = x :=
  fun _ hx => (routeLetters X).index_keyOf hx

/-- **The physical word of an old letter is that of the packet of its key** (for Lemma 14.13). -/
theorem routeFine_key : ∀ x ∈ (routeTable X R).oldLetters,
    (routeLetters X).fine x = List.ofFn (entranceTableSegment D DL DR C ((routeLetters X).keyOf x)).word := by
  intro x hx
  conv_lhs => rw [← routeOldLetters_keys X R x hx]
  exact (routeLetters X).fine_key _

/-- **The currents of an old letter are those of the packet of its key** (for Lemma 14.13). -/
theorem routeCurrent_key : ∀ x ∈ (routeTable X R).oldLetters,
    (routeLetters X).current x = List.ofFn (entranceTableSegment D DL DR C ((routeLetters X).keyOf x)).currents := by
  intro x hx
  conv_lhs => rw [← routeOldLetters_keys X R x hx]
  exact (routeLetters X).current_key _

end SymPlGH.Record.Direct
