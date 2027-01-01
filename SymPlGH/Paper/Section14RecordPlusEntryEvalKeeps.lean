module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalHtrans
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Route.RouteTransportCode
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps

/-!
# The transports of the states of `D⁺` keep the slots of their travelling letters

The bank currents of a transport and of its new current have the same number of readers (`plusCurrentCountsT`), so a
coupon output that reads the transports of the states by kind outputs the slot of the current at the new current, then
the travelling letter at its slot (`plusTransportKeepsT`, the field `keeps` of the facts of the walk).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- The typed letters of letters of the names of one sort have the same number of readers at the typed datum of
`D⁺`. -/
theorem plusTD_readerCount_congr {y y' : Letter} (hy : y.1 ∈ 𝐍) (hy' : y'.1 ∈ 𝐍)
    (hs : routeNameSort X y.1 = routeNameSort X y'.1) (l l' : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTDatum X R ex).readerCount ((plusTD X R ex).lo (typedLetter 𝐬 y l)) =
      (plusTDatum X R ex).readerCount ((plusTD X R ex).lo (typedLetter 𝐬 y' l')) := by
  have p1 := readerCount_typedLetter (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 𝐬
    (fun a => ((plusCore X R ex).datum 𝐟 𝐜).readerCount a) (plusTD_readerCount_lifted X R ex 𝐟 𝐜 _) hy l
  have p2 := readerCount_typedLetter (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 𝐬
    (fun a => ((plusCore X R ex).datum 𝐟 𝐜).readerCount a) (plusTD_readerCount_lifted X R ex 𝐟 𝐜 _) hy' l'
  refine p1.trans (Eq.trans ?_ p2.symm)
  show (routeDatumAt X R).family.slotCount (routeDatumAt X R).sort ((routeDatumAt X R).letterSort _ _) =
    (routeDatumAt X R).family.slotCount (routeDatumAt X R).sort ((routeDatumAt X R).letterSort _ _)
  rw [(routeDatumAt X R).full, (routeDatumAt X R).full]
  refine Fintype.card_congr (Equiv.cast ?_)
  change (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf ((routeDatumAt X R).lo y))).sort
      (orientOf ((routeDatumAt X R).lo y)))) =
    (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf ((routeDatumAt X R).lo y'))).sort
      (orientOf ((routeDatumAt X R).lo y'))))
  rw [routeNameCarriers_sort, routeNameCarriers_sort, (routeDatumAt X R).names_nameOf_lo hy,
    (routeDatumAt X R).names_nameOf_lo hy', hs]

/-- **The current of a state and the current after a transition have the same number of readers** (the bank currents
of one shore have one sort). -/
theorem plusCurrentCountsT :
    CurrentCounts (R := plusTDatum X R ex) (stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X))
      (stateTr (routeKeyData X R) 𝐬 (RouteCurTD X) (routeM₀ X)) := by
  intro x N
  have hmb : stateCur (RouteCurTD X) (routeM₀ X) N ∈ (routeLetters X).bankLetterList :=
    cur_stateCur (routeM₀_mem X) N
  have hNb := routeCur_closed X R _ hmb x
  have hc₁ : canonLetter 𝐍 (routeTr (routeKeyData X R) x (stateCur (RouteCurTD X) (routeM₀ X) N), false) =
      (routeTr (routeKeyData X R) x (stateCur (RouteCurTD X) (routeM₀ X) N), false) :=
    Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hNb))) rfl
  have hc₂ : canonLetter 𝐍 (stateCur (RouteCurTD X) (routeM₀ X) N, false) =
      (stateCur (RouteCurTD X) (routeM₀ X) N, false) :=
    Prod.ext (canonName_of_mem (routeNames_old X R _ (routeBankLetter_old X R hmb))) rfl
  unfold stateCl stateTr
  rw [stateCur_typedName (cur := RouteCurTD X) hNb, stateLift_typedName, hc₁, hc₂]
  exact plusTD_readerCount_congr X R ex (routeNames_old X R _ (routeBankLetter_old X R hNb))
    (routeNames_old X R _ (routeBankLetter_old X R hmb)) (routeNameSort_routeTr X R x hmb) _ _

/-- **A coupon output reading the transports of the states by kind keeps the slots of the travelling letters**: it outputs the slot of the current at the new current, then the travelling letter at its slot. -/
theorem plusTransportKeepsT (hpos : ∀ a, 0 < (plusTDatum X R ex).readerCount a)
    (couponOut : Fin (plusTDatum X R ex).signature.coupons → (plusTDatum X R ex).Perms →
      SelWord (plusTDatum X R ex) → SelWord (plusTDatum X R ex))
    (hk : ∀ y N g su, couponOut (plusStateTpT X R ex y N) g su =
      kindOutSel (plusTDatum X R ex) hpos ((plusTDatum X R ex).signature.input (plusStateTpT X R ex y N))
        ((plusTDatum X R ex).signature.output (plusStateTpT X R ex y N)) su) :
    TransportKeepsS couponOut (stateLoT (plusTD X R ex) 𝐬) (stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X))
      (plusStateTpT X R ex) := by
  intro y M g s₀ s₁ _ h₁
  have e := kindOutSel_of_pass (plusTDatum X R ex) hpos (plusStateTpT_input X R ex y M)
    (plusStateTpT_output X R ex y M) (plusCurrentCountsT X R ex (untypeL y) M) [s₀, s₁]
  have h : s₁.2.val < (plusTDatum X R ex).readerCount (stateCl (plusTD X R ex) 𝐬 (RouteCurTD X) (routeM₀ X)
      (stateTrT (routeKeyData X R) 𝐬 (RouteCurTD X) (routeM₀ X) y M)) :=
    lt_of_lt_of_eq s₁.2.isLt ((congrArg (plusTDatum X R ex).readerCount h₁).trans
      (plusCurrentCountsT X R ex (untypeL y) M).symm)
  exact ⟨⟨_, ⟨s₁.2.val, h⟩⟩, (hk y M g _).trans (e.trans (by simp [swapSel, h]))⟩

end SymPlGH.Paper.Section14Record
