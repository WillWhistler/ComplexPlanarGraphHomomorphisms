module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Even.Direct.Route.RouteCurrentFolds
public import SymPlGH.Even.Direct.Route.RouteTransports

/-!
# The entries of the table of `D⁺` are untwisted and forced (Section 14.10, Lemma 14.37)

The table of `D⁺` (`plusTableT`) has one label with entries, carrying the read crossings, the folds of the crossings
of the forward colour of a side from the right with a word of old letters followed by the bounded read of the colour,
and the transports, the transport reads of the route of a bank current through a word of old letters, whose running
currents are bank currents. Every entry is untwisted
(`plusTableT_untwistedT`: the colours and the bank currents have permutation one) and forced at the typed datum at every
lift up to its read layer (`plusTableT_forcedRByT`: the crossings with old letters and the transports of bank currents
are natural at every lift).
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

/-- **Every entry of the table of `D⁺` is forced by a law up to its read layer** that the crossings with old letters
and the transports of bank currents through old letters satisfy. -/
theorem plusTableT_forcedRBy_of {good : Fin (plusRD X R ex).signature.coupons → Prop}
    (crossN : ∀ s c dir y, y.1 ∈ (routeTable X R).oldLetters → ∀ h,
      good (keyCoupon X R ex (.cross s c dir false y) h))
    (trN : ∀ x : Letter, x.1 ∈ (routeTable X R).oldLetters → ∀ M, M ∈ (routeLetters X).bankLetterList →
      good (plusTrCoupon X R ex x M)) :
    ∀ (l : ℕ) (u v : Word) (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))),
      plusTableT X R ex l u v = some e → ForcedRBy good e := by
  intro l u v e he
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
  · exact forcedRBy_crossTable_of X R ex crossN u v hc
  · obtain ⟨Y, N, rfl, rfl, hg, hE⟩ := transportTableAt_guard _ _ _ _ _ _ _ ht
    have hF := forcedRBy_transportRead_cur (good := good) (Q := fun x => x.1 ∈ (routeTable X R).oldLetters)
      (P := fun M => (routeKeyData X R).isCurrent M = true) (lo := plusLo X R ex)
      (cl := fun M => plusLo X R ex (M, false)) (tr := routeTr (routeKeyData X R)) (tp := plusTrCoupon X R ex)
      (tin := plusTrCoupon_input X R ex) (tout := plusTrCoupon_output X R ex)
      (fun x hx M hM => trN x hx M (of_decide_eq_true hM)) Y N hg.1
      fun Y₁ Y₂ h => RouteKeyData.isCurrent_of_transportRail (hg.2 Y₁ Y₂ h)
    have key : ∀ {u' v' : List (Fin (plusRD X R ex).letters)}
        (hu : u' = Y.map (plusLo X R ex) ++ [plusLo X R ex (N, false)])
        (hv : v' = plusLo X R ex (trW (routeTr (routeKeyData X R)) Y N, false) :: Y.map (plusLo X R ex))
        (e' : OExpr (plusRD X R ex).signature u' v'),
        HEq e' (transportRead (plusLo X R ex) (fun M => plusLo X R ex (M, false)) (routeTr (routeKeyData X R))
          (plusTrCoupon X R ex) (plusTrCoupon_input X R ex) (plusTrCoupon_output X R ex) Y N) →
        ForcedRBy good e' := by
      intro u' v' hu hv e' h'
      subst hu hv
      cases h'
      exact hF
    exact key List.map_append rfl e hE

/-- **Every entry of the table of `D⁺` is untwisted**: the colours and the bank currents have
permutation one. -/
theorem plusTableT_untwistedT : ∀ (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))),
    plusTableT X R ex l u v = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e := fun l u v e he =>
  untwisted_of_forcedRBy (good := RouteUntwisted (plusTD X R ex) (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (fun _ h => h) e
    (plusTableT_forcedRBy_of X R ex (fun s c dir y _ h => plusUntwisted_cross X R ex s c dir false y h)
      (fun x _ M hM => plusTrans_untwisted X R ex x M hM) l u v e he)

/-- **Every entry of the table of `D⁺` is forced at the typed datum at every lift up to its read layer**: the crossings with old letters and the transports of bank currents through old letters are natural at
every lift. -/
theorem plusTableT_forcedRByT : ∀ (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))),
    plusTableT X R ex l u v = some e → ForcedRBy (𝐋𝐍) e :=
  plusTableT_forcedRBy_of X R ex
    (fun s c dir y hy h => plusCross_liftNatural X R ex s c dir y hy h)
    (fun x hx M hM => plusTrans_liftNatural X R ex x hx M hM)

end SymPlGH.Paper.Section14Record
