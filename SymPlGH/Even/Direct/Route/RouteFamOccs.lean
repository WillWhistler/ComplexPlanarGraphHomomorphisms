module

public import SymPlGH.Even.Direct.Route.RouteCouponLeaves
public import SymPlGH.Even.Direct.Route.RouteFamMarks

/-!
# The coupons occurring in the texts of the route transport bank currents

Lemmas 14.13 and 14.34 (the coupon facts are needed only at the coupons that
occur).

A coupon that occurs in an expansion where every coupon is good is good (`good_of_hasCoupon`). Hence a coupon occurring
in a compressed expression is good when its occurrences are good and the coupons of the expansions of its other leaves
are (`good_of_couponOccurs`). At the route the occurrences of the compiled expression of the respelled state are
occurrence keys, their ports moved keep them, and the expansions of the leaves are entries of the table or genuine cups
and caps, so every coupon occurring in the expression of an entry transports bank currents (`routeFam_hocc`): the
hypothesis `hocc` of `routeFam_hcoup`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Occurs

variable {n : ℕ} {S : CouponSignature n} {G : Fin S.coupons → Prop}

/-- **A coupon occurring in an expression whose coupons are good is good.** -/
theorem good_of_hasCoupon {k : Fin S.coupons} :
    ∀ {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v), CouponsAll G e → Expr.HasCoupon k e → G k
  | _, _, .coupon _, h, hk => hk ▸ h
  | _, _, .id _, _, hk => hk.elim
  | _, _, .read _, _, hk => hk.elim
  | _, _, .comp f g, h, hk => hk.elim (good_of_hasCoupon f h.1) (good_of_hasCoupon g h.2)
  | _, _, .tensor f g, h, hk => hk.elim (good_of_hasCoupon f h.1) (good_of_hasCoupon g h.2)

/-- **A coupon occurring in a compressed expression is good** when its occurrences are good and the coupons of the
expansions of its other leaves are good. -/
theorem good_of_couponOccurs (X : CompressedExpansion S) (ws : WordProgram)
    (hleaf : ∀ s : CExpr S, (∀ k, s ≠ .occ k) → (∀ f g, s ≠ .comp f g) → (∀ f g, s ≠ .tensor f g) →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) → CouponsAll G E.2.2) :
    ∀ c : CExpr S, c.OccsAll G → ∀ k, CExpr.CouponOccurs X ws c k → G k
  | .comp f g, h, k, hk => hk.elim (good_of_couponOccurs X ws hleaf f h.1 k) (good_of_couponOccurs X ws hleaf g h.2 k)
  | .tensor f g, h, k, hk =>
      hk.elim (good_of_couponOccurs X ws hleaf f h.1 k) (good_of_couponOccurs X ws hleaf g h.2 k)
  | .occ k', h, k, hk => by
      have e : k' = k := hk
      subst e
      exact h
  | .read a, _, k, hk => by
      obtain ⟨E, ps, hE, hc⟩ := hk
      exact good_of_hasCoupon _ (hleaf _ (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hE) hc
  | .table l s t, _, k, hk => by
      obtain ⟨E, ps, hE, hc⟩ := hk
      exact good_of_hasCoupon _ (hleaf _ (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hE) hc
  | .identity w, _, k, hk => by
      obtain ⟨E, ps, hE, hc⟩ := hk
      exact good_of_hasCoupon _ (hleaf _ (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hE) hc
  | .cup w, _, k, hk => by
      obtain ⟨E, ps, hE, hc⟩ := hk
      exact good_of_hasCoupon _ (hleaf _ (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hE) hc
  | .cap w, _, k, hk => by
      obtain ⟨E, ps, hE, hc⟩ := hk
      exact good_of_hasCoupon _ (hleaf _ (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hE) hc
  | .select ls, _, k, hk => by
      obtain ⟨E, ps, hE, hc⟩ := hk
      exact good_of_hasCoupon _ (hleaf _ (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) hE) hc

end Occurs

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every coupon occurring in the expression of an entry of the route transports bank currents**
(Lemmas 14.13 and 14.34; the hypothesis `hocc` of `routeFam_hcoup`): the expression is the compiled
expression of the decorated
replay with its ports moved (`routeExpr_decoFinalW`), whose occurrences are occurrence keys
(`routeCompressReplayC_occsAll`, `occsAll_mapAddr`), and the expansions of its other leaves transport bank currents
(`routeExpansion_leaf_couponsAll`), at every word program. -/
theorem routeFam_hocc (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (tab : List (ℕ × ℕ))
    (ws : WordProgram) :
    ∀ k, CExpr.CouponOccurs (routeEx X) ws
        (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).1 tab) k →
      RouteTransCurrent X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) k := by
  rw [routeExpr_decoFinalW X p hpos tab]
  exact good_of_couponOccurs (routeEx X) ws
    (fun s ho hc ht {_} {_} hE => routeExpansion_leaf_couponsAll X ws s ho hc ht hE) _
    (occsAll_mapAddr _ _ (routeCompressReplayC_occsAll X (routeDeco X p) (respellState p)))

end Route

end SymPlGH.Record.Direct
