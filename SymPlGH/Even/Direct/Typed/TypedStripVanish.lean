module

public import SymPlGH.Even.Direct.Typed.TypedGateVanish
public import SymPlGH.Even.Direct.CupDiagUnit
public import SymPlGH.Even.Direct.CapDiagUnit
public import SymPlGH.Even.Direct.Route.RouteRailSel
public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Even.Direct.Typed.TypedSelections

/-!
# The typed strips of the island cores vanish off their diagonal

Lemmas 13.25, 14.23, 14.24 and 14.37.

At the typed datum of the route:
* a genuine cup puts its two letters at one position and a genuine cap reads its two letters at one position
  (`nodeSV_datumCup`, `nodeSV_datumCap`, Section 13), and so do their typed images (`typedSV_cupL`, `typedSV_capL`);
* the typed passage of a rail through a letter off the rails carries the letter: it keeps the selected parts off the
  summed letters (`CouponSelS`) and outputs the passed letter at its input position (`typedSV_rotC`);
* so the typed gate of a letter off the rails at the leg port of a shore pairs the letter with its dual letter
  (`typedSV_legGate`, `typedSV_stripGate`).

A strip entry of an island core is the read gate of a word of old line letters at the leg port of its shore, so its
typed images vanish off the diagonal of their read gates (`vanishNodes_typedSl`). Hence the typed table of the route
vanishes off the strands at every entry (`vanishNodes_tdX_route_gates`, `hselAll` at the typed datum).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## The genuine cups and caps of an even datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **A genuine cup puts its two letters at one position** (Lemma 14.23 and Section 13). -/
theorem nodeSV_datumCup (laws : (C₀.datum f conj).Laws) (b : Fin (C₀.datum f conj).letters) :
    NodeSV laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C₀.datum f conj) b)) fun q _ => q 0 = q 1 := by
  intro ℓ hcn q p hn
  have key : ∀ {u v : List (Fin (C₀.datum f conj).letters)}, u = [] → v = [b, (C₀.datum f conj).dual b] →
      ∀ U : Matrix ((C₀.datum f conj).Reg × WordIdx (C₀.datum f conj).letterDim v)
        ((C₀.datum f conj).Reg × WordIdx (C₀.datum f conj).letterDim u) L.K,
      HEq U ((1 : Matrix (C₀.datum f conj).Reg (C₀.datum f conj).Reg L.K) ⊗ₖ letterCupMat (C₀.datum f conj) b) →
      (C₀.datum f conj).selAt laws v q * U * (C₀.datum f conj).selAt laws u p = 0 := by
    intro u v hu hv U hU
    subst hu
    rw [C₀.selAt_mul_cup_eq_zero hf hc laws b q hn hv U hU, Matrix.zero_mul]
  exact key (datumCup_input _ b) (datumCup_output _ b) _ (unitOf_datumCup laws b ℓ hcn)

include hf hc in
/-- **A genuine cap reads its two letters at one position** (Lemma 14.23 and Section 13). -/
theorem nodeSV_datumCap (laws : (C₀.datum f conj).Laws) (b : Fin (C₀.datum f conj).letters) :
    NodeSV laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCap (C₀.datum f conj) b)) fun _ p => p 0 = p 1 := by
  intro ℓ hcn q p hn
  rw [Matrix.mul_assoc, C₀.unitOf_datumCap_selAt_eq_zero hf hc laws b ℓ hcn p hn, Matrix.mul_zero]

end EvenDatumCore

/-! ## The typed coupons of the gates of the route -/

/-- Two position functions agreeing off the summed letters of a word of two letters agree at the second letter when it
is not summed. -/
theorem agreeS_second {L : ExactFieldPresentation} {R : RecordDatum L} {sm : Fin R.letters → Bool}
    {v : List (Fin R.letters)} {x₀ x₁ : Fin R.letters} (hv : v = [x₀, x₁]) (hs : sm x₁ = false) {a b : ℕ → ℕ}
    (h : AgreeS sm v a b) : a 1 = b 1 := by
  subst hv
  exact h 1 (by simp) hs

/-- The typed image of an expression retyped at its target vanishes off its strands when the typed images of the
expression do. -/
theorem vanishNodes_typedImage_castTarget' {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
    {T' : LiftedLetters R R₀.letters H}
    {mat : ∀ k, Matrix (WordIdx T'.dim (R₀.signature.output k)) (WordIdx T'.dim (R₀.signature.input k)) L.K}
    (I' : T'.CouponImage mat) (laws : R.Laws) (carries : Fin R.signature.coupons → Bool) (ρ : H)
    {u v v' : List (Fin R₀.letters)} (hv : v = v') (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T'.σ (castTarget hv e))
    (hb : ∀ h' : Expr.Untwisted T'.σ e, Expr.VanishNodes laws carries (LiftedLetters.typedImage I' ρ e h')) :
    Expr.VanishNodes laws carries (LiftedLetters.typedImage I' ρ (castTarget hv e) h) := by
  subst hv
  exact hb h

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (laws : (TD.datum f conj).Laws)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hI hfT hc in
omit [StarRing L.K] in
/-- **The typed genuine cup of a letter puts its two letters at one position**, at every right lift. -/
theorem typedSV_cupL (b : Letter) : TypedSV I laws (cupL C f conj b) fun q _ => q 0 = q 1 := by
  unfold cupL letterCupOf
  refine typedSV_castCoupon _ _ _ fun ρ => ?_
  have e : I.coupon ρ (datumCup (C.datum f conj) (loD C f conj b)) = routeCupAt TD f conj s ρ (loD C f conj b) :=
    (congrFun (congrFun hI ρ) _).trans (routeTypedCoupon_cup hTC ρ _)
  rw [e]
  exact TD.nodeSV_datumCup hfT hc laws _

include hI hfT hc in
omit [StarRing L.K] in
/-- **The typed genuine cap of a letter reads its two letters at one position**, at every right lift. -/
theorem typedSV_capL (b : Letter) : TypedSV I laws (capL C f conj b) fun _ p => p 0 = p 1 := by
  unfold capL letterCapOf
  refine typedSV_castCoupon _ _ _ fun ρ => ?_
  have e : I.coupon ρ (datumCap (C.datum f conj) (loD C f conj b)) = routeCapAt TD f conj s ρ (loD C f conj b) :=
    (congrFun (congrFun hI ρ) _).trans (routeTypedCoupon_cap hTC ρ _)
  rw [e]
  exact TD.nodeSV_datumCap hfT hc laws _

variable (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
  (couponSel : CouponSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC))
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hrotK : ∀ sh z, (H.idxKey (rotIdx sh z)).IsCarrying = true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)

include hI couponSel hrotK hA hrail hreaders in
/-- **The typed passage of a rail through a letter off the rails carries the letter** (Lemmas 14.24 and 14.37), at
every
right lift: it keeps the selected parts off the summed letters and outputs the passed letter at its input position. -/
theorem typedSV_rotC (sh : Bool) (z : Letter) (hz : RouteCoupons.routeSm κ (C.lo z) = false) :
    TypedSV I laws (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) fun q p => q 1 = p 0 := by
  unfold rotC
  refine typedSV_castCoupon _ _ _ fun ρ => ?_
  have e : I.coupon ρ (C.tableCoupon f conj (rotIdx sh z)) =
      TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))) := by
    rw [hI]
    exact routeTypedCoupon_table hTC ρ (rotIdx sh z)
  have hcar : typedCarries TD f conj H hTC (I.coupon ρ (C.tableCoupon f conj (rotIdx sh z))) = true :=
    (typedCarries_coupon TD f conj H hTC hI ρ _).trans ((pullCarries_table TD f conj H hTC _).trans (hrotK sh z))
  rw [e] at hcar ⊢
  intro ℓ hcn
  refine (selVanish_of_selMapS (typedSm κ V)
    (fun su => (TD.datum f conj).posOf (typedCouponOut TD f conj hpos
      (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) ℓ su))
    fun su hsu => couponSel _ hcar ℓ su hsu hcn).mono ?_
  rintro q p ⟨su, hsu, ha, hq⟩
  have h1 := typedCouponOut_railPass TD f conj hpos hTC rotIn rotOut hA hrail readers hreaders sh z ρ ℓ su hsu hcn
  have hsm : typedSm κ V (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))) = false := by
    rw [typedSm_canon TD C.names_pos z, ← routeSm_lo_eq (C := C) z]
    exact hz
  have h2 := agreeS_second (railSwap_output (f := f) (conj := conj) hTC (hA sh) (hrail sh) (rotIn sh) (rotOut sh) z ρ)
    hsm hq
  have hl : ((TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))).length = 2 :=
    by rw [railSwap_input (f := f) (conj := conj) hTC (hA sh) (hrail sh) (rotIn sh) (rotOut sh) z ρ]; rfl
  have h3 : (TD.datum f conj).posOf su 0 = p 0 := ha 0 (by rw [hl]; exact Nat.zero_lt_two)
  rw [← h2, h1, h3]

variable {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (rotN : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))

include hI hfT hc couponSel hrotK hA hrail hreaders hB1 hcupN hcapN rotN in
/-- **The typed gate of a letter off the rails pairs it with its dual letter** (Lemma 14.37), at every right lift. -/
theorem typedSV_legGate (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (sh : Bool) (a : Fin (C.datum f conj).letters)
    (hga : RouteCoupons.routeSm κ (C.lo (gateLetter C f conj line ℓ₀ a)) = false)
    (hgd : RouteCoupons.routeSm κ (C.lo (dualLetter (gateLetter C f conj line ℓ₀ a))) = false) :
    TypedSV I laws (legGate C f conj nodup T sh (rotIdx sh) (rotIn sh) (rotOut sh) line ℓ₀ a) fun q _ => q 0 = q 4 := by
  unfold legGate
  refine (typedSV_castSource _ _).mpr ((typedSV_castTarget _ _).mpr ?_)
  exact typedSV_gateY B hB1 (fun z => forcedBy_rotC (rotN sh) z) (fun b => forcedBy_cupL hcupN b)
    (fun b => forcedBy_capL hcapN b) (typedSV_cupL hI laws hfT hc) (typedSV_capL hI laws hfT hc) _
    (typedSV_rotC H hI laws hpos couponSel rotIn rotOut hrotK hA hrail readers hreaders sh _ hga)
    (typedSV_rotC H hI laws hpos couponSel rotIn rotOut hrotK hA hrail readers hreaders sh _ hgd)

include hI hfT hc couponSel hrotK hA hrail hreaders hB1 hcupN hcapN rotN in
/-- **The typed strip gate at the leg port of a shore pairs a letter off the rails with its dual letter**. -/
theorem typedSV_stripGate (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (sh : Bool) (a : Fin (C.datum f conj).letters)
    (hga : RouteCoupons.routeSm κ (C.lo (gateLetter C f conj line ℓ₀ a)) = false)
    (hgd : RouteCoupons.routeSm κ (C.lo (dualLetter (gateLetter C f conj line ℓ₀ a))) = false) :
    TypedSV I laws (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a (legW C f conj T sh))
      fun q _ => q 0 = q 4 := by
  unfold stripGate
  by_cases h₀ : legW C f conj T sh = legW C f conj T false
  · rw [dite_eq_left h₀]
    refine (typedSV_castSource _ _).mpr ((typedSV_castTarget _ _).mpr ?_)
    exact typedSV_legGate H hI laws hfT hc hpos couponSel rotIn rotOut hrotK hA hrail readers hreaders hB1 hcupN hcapN
      rotN nodup line ℓ₀ false a hga hgd
  · have h₁ : legW C f conj T sh = legW C f conj T true := by
      cases sh
      · exact absurd rfl h₀
      · rfl
    rw [dite_eq_right h₀, dite_eq_left h₁]
    refine (typedSV_castSource _ _).mpr ((typedSV_castTarget _ _).mpr ?_)
    exact typedSV_legGate H hI laws hfT hc hpos couponSel rotIn rotOut hrotK hA hrail readers hreaders hB1 hcupN hcapN
      rotN nodup line ℓ₀ true a hga hgd

include hI hfT hc couponSel hrotK hA hrail hreaders hB1 hcupN hcapN rotN in
/-- **The typed strips of the island cores vanish off the diagonal of their read gates** (Lemmas 14.23 and 14.37), at
every right lift: a strip entry is the read gate of a word of old line letters at the leg port of its
shore, whose typed gates pair every letter with its dual letter. -/
theorem vanishNodes_typedSl (carries : Fin (TD.datum f conj).signature.coupons → Bool)
    (hsmOld : ∀ x : Letter, x.1 ∈ T.oldLetters → RouteCoupons.routeSm κ (C.lo x) = false)
    {nodup : κ.names.Nodup} {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}
    {dlAt : ∀ (sh : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand sh, true)] ++ (Z ++ [(T.L.strand sh, false)])).map C.lo) (Z.map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    (sh : Bool) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt (.sl sh) us vs =
      some e) (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ e) :
    Expr.VanishNodes laws carries (LiftedLetters.typedImage I ρ e h) := by
  simp only [RouteCoupons.coreAt] at he
  by_cases hh : us = enlargedLegWord (T.L.strand sh) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [dite_eq_left hh] at he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    have hold := slAtOf_old he'
    obtain ⟨hY, rfl⟩ := slAtOf_eq he'
    refine vanishNodes_typedImage_castSource' (R₀ := C.datum f conj) laws I carries ρ _ _ h fun h₁ => ?_
    refine vanishNodes_typedImage_castTarget' (R₀ := C.datum f conj) I laws carries ρ _ _ h₁ fun h₂ => ?_
    refine vanishNodes_typedImage_castTarget' (R₀ := C.datum f conj) I laws carries ρ _ _ h₂ fun h₃ => ?_
    refine vanishNodes_typedReadFold B hB1 _ _ _ _ carries (fun P => P = legW C f conj T sh)
      (fun a P hP => by
        subst hP
        exact portNext_leg _ _ _ _ (legW_mem_legPorts C f conj T sh) a)
      (fun a Q => forcedBy_stripGate hcupN hcapN rotN a Q) _ _ ?_ rfl ρ _
    intro a ha P hP
    subst hP
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    have hgl : gateLetter C f conj line ℓ₀ (loD C f conj y) = y := by
      unfold gateLetter toNames
      rw [farOf_of_line (hY.2 y hy)]
      exact RouteCoupons.nameLetterOf_lo (C := C) (hY.1 y hy)
    have hga : RouteCoupons.routeSm κ (C.lo (gateLetter C f conj line ℓ₀ (loD C f conj y))) = false := by
      rw [hgl]
      exact hsmOld y (hold y hy)
    have hgd : RouteCoupons.routeSm κ (C.lo (dualLetter (gateLetter C f conj line ℓ₀ (loD C f conj y)))) = false := by
      rw [hgl]
      exact hsmOld (dualLetter y) (hold y hy)
    refine (typedSV_stripGate H hI laws hfT hc hpos couponSel rotIn rotOut hrotK hA hrail readers hreaders hB1 hcupN
      hcapN rotN nodup line ℓ₀ sh _ hga hgd).mono fun q p hq => ?_
    rw [portNext_leg _ _ _ _ (legW_mem_legPorts C f conj T sh)]
    exact hq
  · rw [dite_eq_right hh] at he
    cases he

end Route

/-! ## The typed table of the route -/

section IslandRouteGates

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (lawsV : (TD.datum f conj).Laws)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hrotK : ∀ sh z, (H.idxKey (rotIdx sh z)).IsCarrying = true)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
  (couponSel : CouponSelS lawsV (typedSm κ V) (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC))
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (hB1 : B 1 = 1) (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (rotN : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))

include hI hfT hc mate hrotK hcs hct hm₀ couponSel hA hrail hreaders hB1 hcupN hcapN rotN in
/-- **The typed table of the route vanishes off the strands at every entry** (Lemmas 13.25, 14.23, 14.34 and 14.37),
with no strip labels (`hselAll` at the typed datum): `vanishNodes_tdX_route` with the typed
strips of the island cores vanishing off the diagonal of their read gates (`vanishNodes_typedSl`), given the passages
of the rails carrying the letters off the rails (`couponSel`) and the naturality at every lift of the rail coupons and
the genuine cups and caps. -/
theorem vanishNodes_tdX_route_gates {nodup : κ.names.Nodup} {line : Fin (C.datum f conj).letters → Bool}
    {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}
    {chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {transportLabel : ℕ}
    {stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {coreOf : ℕ → Option CoreKind}
    (D : RouteIslandC C TD f conj s laws B M rail (H.routeCoreTable f conj nodup chartAt
      (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt coreOf) T NT states)
    (hU : ∀ l u v e', H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e' →
        Expr.Untwisted (routeLifted TD f conj s).σ e')
    (railT : Letter → Bool)
    (hsmOld : ∀ x : Letter, x.1 ∈ T.oldLetters → RouteCoupons.routeSm κ (C.lo x) = false)
    (hsmStrand : ∀ sh, RouteCoupons.routeSm κ (C.lo (T.L.strand sh, false)) = true)
    (chartV : ∀ l u v e, chartAt l u v = some e → ∀ ρ h,
      Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (stripV : ∀ sh u v e, stripAt sh u v = some e → ∀ ρ h,
      Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) (LiftedLetters.typedImage I ρ e h))
    (hleafL : ∀ l sh, coreOf l = some (.dl sh) → D.leafL l = true) (hZs : ∀ Z ∈ D.Zs, ∀ y ∈ Z, y.1 ∈ T.oldLetters)
    (hcurT : ∀ (Y : Word) (N : ℕ) (vs : Word) e, H.routeCoreTable f conj nodup chartAt
      (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt coreOf transportLabel (Y ++ [(N, false)]) vs = some e → cur N) :
    ∀ l u v e, (fun _ : ℕ => false) l = false → (D.tdX I hU railT).table l u v = some e →
      Expr.VanishNodes lawsV (typedCarries TD f conj H hTC) e :=
  vanishNodes_tdX_route H hI lawsV hcs hct hm₀ hfT hc mate hrotK D hU railT hsmOld hsmStrand
    (fun sh us vs e he ρ h => vanishNodes_typedSl H hI lawsV hfT hc hpos couponSel rotIn rotOut hrotK hA hrail readers
      hreaders hB1 hcupN hcapN rotN _ hsmOld sh us vs e he ρ h)
    chartV stripV hleafL hZs hcurT

end IslandRouteGates

end SymPlGH.Record.Direct
