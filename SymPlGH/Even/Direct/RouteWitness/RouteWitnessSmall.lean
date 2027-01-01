module

public import SymPlGH.Evaluation.Odd.Record.MirrorDatum
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.Route.RouteDatumRange
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Even.EvenTableVariants

/-!
# Small data of the support witness of the route

See Lemmas 13.25, 14.23, 14.34, 14.36 and 14.37.

* A coupon output on the coupon types of a datum extends to the datum with mirrors, agreeing at the kept coupon types
  (`mirrorExt`, `mirrorExt_embedIdx`), the kept coupon types being distinct (`embedIdx_injective`).
* The laws of the untyped datum of the route (`route_laws₀`).
* The recipes of a state read their caps off the rail words of the expansion of the route, whose caps are the caps
  with unread rails (`routeCapsRead`).
* The coupon outputs at the lifts of the coupon outputs by kind output the output letters (`routeCouponLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The coupon types of a datum with mirrors -/

section Mirrors

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The kept coupon types of the datum with mirrors are distinct.** -/
theorem embedIdx_injective : Function.Injective R.embedIdx := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha : a.val < R.coupons + R.letters + R.letters := a.2
  have hb : b.val < R.coupons + R.letters + R.letters := b.2
  apply Fin.ext
  by_cases h1 : a.val < R.coupons <;> by_cases h2 : b.val < R.coupons
  · rwa [R.embedIdx_val_lt h1, R.embedIdx_val_lt h2] at hv
  · rw [R.embedIdx_val_lt h1, R.embedIdx_val_ge h2] at hv
    omega
  · rw [R.embedIdx_val_ge h1, R.embedIdx_val_lt h2] at hv
    omega
  · rw [R.embedIdx_val_ge h1, R.embedIdx_val_ge h2] at hv
    omega

open Classical in
/-- **A coupon output extended to the datum with mirrors**: at a kept coupon type the output of its coupon type, at a
mirror the input. -/
def mirrorExt {H α β : Type} (out : H → Fin R.signature.coupons → α → β → β) :
    H → Fin R.withMirrors.signature.coupons → α → β → β :=
  fun ρ k g tu => if h : ∃ j, R.embedIdx j = k then out ρ h.choose g tu else tu

/-- **The extended coupon output agrees at the kept coupon types.** -/
theorem mirrorExt_embedIdx {H α β : Type} (out : H → Fin R.signature.coupons → α → β → β) (ρ : H)
    (k : Fin R.signature.coupons) (g : α) (tu : β) : mirrorExt R out ρ (R.embedIdx k) g tu = out ρ k g tu := by
  have h : ∃ j, R.embedIdx j = R.embedIdx k := ⟨k, rfl⟩
  unfold mirrorExt
  split
  · rename_i h'
    exact congrArg (fun j => out ρ j g tu) (embedIdx_injective R h'.choose_spec)
  · exact absurd h ‹_›

end Mirrors

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The laws of the untyped datum of the route.** -/
theorem route_laws₀ : (routeRd X).Laws :=
  (routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X)) (routeLetters X).conj_emb

/-- **The recipes of a state read their caps off the rail words** (Lemmas 14.23, 14.36 and 14.37): the caps of the
expansion of the route are the caps with unread rails, at the forced caps of the letters
(`recipeCapsRead_of_wordCapAt`). -/
theorem routeCapsRead (p : MacroState) (r : Recipe) :
    RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
      (routeEx X) (routeLetterCup X) r :=
  recipeCapsRead_of_wordCapAt (laws := route_laws₀ X)
    (letterCap := letterCapOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
      ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)))
    _ _ _ _ _ (fun _ => rfl) (forced_letterCapOf (laws := route_laws₀ X) _ _) r

/-- **The coupon outputs at the lifts of the coupon outputs by kind output the output letters** (Lemma 13.25,
`letters_couponOutLOf` at `kindCouponOut_letters`). -/
theorem routeCouponLetters (hcount : ∀ x, 0 < (routeTDatum X).readerCount x) :
    ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = (routeRd X).signature.input k →
      (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping X))
        (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) b).symm)
        (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
          (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
          (fun _ => rfl))
        (kindCouponOut (routeTDatum X) hcount) ρ k g tu).letters = (routeRd X).signature.output k :=
  fun ρ k g tu htu => letters_couponOutLOf _ _ _ _ _ _ _
    (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X))
    (kindCouponOut_letters _ hcount) ρ k g tu htu

end Route

end SymPlGH.Record.Direct
