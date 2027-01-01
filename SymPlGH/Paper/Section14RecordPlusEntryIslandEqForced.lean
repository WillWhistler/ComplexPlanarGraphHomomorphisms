module

public import SymPlGH.Paper.Section14RecordPlusEntryForcedNatural
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeForced
public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusEntryEqValues

/-!
# The equality tensors of the colour wire are forced at the kit (Section 14.10; Lemma 14.37)

The equality tensors of one, three and two legs of the colour wire of a side are natural at every lift of the typed
datum of `D⁺`, so their coupons have the zero term at every label but `1`
(`kitEqOne_liftTerm_eq_zero`, `kitEqDup_liftTerm_eq_zero`, `kitEqTwo_liftTerm_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐋𝐍𝐤" => RouteLiftNat (plusCore X (routeTyping X) (kitExtra X B V))
  (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))

theorem kitEqOne_liftNatural (s : Bool) {k : Fin (plusRD X (routeTyping X) 𝐱).signature.coupons}
    (h : (plusCatalogue X B V).eqOne s = some k) : (𝐋𝐍𝐤) k := by
  have h0 : oldAt X (routeTyping X) 𝐱 (.one (kitColour X s)) [] [kitColour X s] = some k := h
  unfold oldAt at h0
  split_ifs at h0 with hk
  obtain rfl := Option.some.inj h0
  exact plusOne_liftNatural X (routeTyping X) 𝐱 s hk.1

theorem kitEqDup_liftNatural (s : Bool) {k : Fin (plusRD X (routeTyping X) 𝐱).signature.coupons}
    (h : (plusCatalogue X B V).eqDup s = some k) : (𝐋𝐍𝐤) k := by
  have h0 : oldAt X (routeTyping X) 𝐱 (.dup (kitColour X s) (kitColour X s)) [kitColour X s]
      [kitColour X s, kitColour X s] = some k := h
  unfold oldAt at h0
  split_ifs at h0 with hk
  obtain rfl := Option.some.inj h0
  exact plusDup_liftNatural X (routeTyping X) 𝐱 s hk.1

theorem kitEqTwo_liftNatural (s : Bool) {k : Fin (plusRD X (routeTyping X) 𝐱).signature.coupons}
    (h : (plusCatalogue X B V).eqTwo s = some k) : (𝐋𝐍𝐤) k := by
  have h0 := (plusCatalogue_eqTwo_eq X B V s).symm.trans h
  unfold keyAt at h0
  split_ifs at h0 with hk
  obtain rfl := Option.some.inj h0
  exact plusEqCap_liftNatural X (routeTyping X) 𝐱 s hk.1

variable (readers : Fin (plusRD X (routeTyping X) 𝐱).letters → ℕ)
  (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (readers a) →
    Matrix ((plusTDatum X (routeTyping X) 𝐱).Reg ×
      WordIdx (routeLifted (plusTD X (routeTyping X) 𝐱) 𝐟 𝐜 (routePerm X)).dim [a])
      ((plusTDatum X (routeTyping X) 𝐱).Reg ×
      WordIdx (routeLifted (plusTD X (routeTyping X) 𝐱) 𝐟 𝐜 (routePerm X)).dim [a])
      (routeLetters X).K.K)

/-- **A coupon natural at every lift of the typed datum has the zero term at every label but `1`.** -/
theorem kit_liftTerm_eq_zero_of_liftNatural {k : Fin (plusRD X (routeTyping X) 𝐱).signature.coupons}
    (hk : (𝐋𝐍𝐤) k) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X (routeTyping X) 𝐱).Perms)
    (hg : g ≠ 1) :
    Expr.liftTerm ((plusTDatum X (routeTyping X) 𝐱).regAlgebra (plusTD_laws X (routeTyping X) 𝐱))
      (routeLifted (plusTD X (routeTyping X) 𝐱) 𝐟 𝐜 (routePerm X)).dim
      (routeLifted (plusTD X (routeTyping X) 𝐱) 𝐟 𝐜 (routePerm X)).σ
      ((routeLifted (plusTD X (routeTyping X) 𝐱) 𝐟 𝐜 (routePerm X)).passage (plusTD_laws X (routeTyping X) 𝐱))
      (routeMat (plusCore X (routeTyping X) 𝐱) 𝐟 𝐜)
      (twistedResolution (plusTDatum X (routeTyping X) 𝐱) (plusTwist X (routeTyping X) 𝐱)) readers Θ ρ
      (Expr.coupon k) g = 0 :=
  liftTerm_coupon_eq_zero_of_liftNatural (plusTD_laws X (routeTyping X) 𝐱) _ _ _ _
    (plusTwist X (routeTyping X) 𝐱) readers Θ
    (fun t => (plusTwist_laws X (routeTyping X) 𝐱).mul_adj t) ρ k (hk ρ) g hg

end SymPlGH.Paper.Section14Record
