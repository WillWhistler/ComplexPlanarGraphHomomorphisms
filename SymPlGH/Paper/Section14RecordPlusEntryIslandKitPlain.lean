module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitProd
public import SymPlGH.Paper.Section14RecordPlusEntryPlainExprs
public import SymPlGH.Paper.Section14RecordPlusEntryCrossCode
public import SymPlGH.Paper.Section14RecordPlusValueDatum

/-!
# Plain coupons of `D⁺` at the route (Section 14.10; Lemma 14.37)

A coupon of `D⁺` whose typed coupons at every right lift are natural for every code is plain at every right lift
(`plusPlainAt_coupon`). The crossings of a colour or of its dual with an old letter, from either side, are such coupons
and keep the permutation of their words (`plusPlainCoupon_cross`), so every expression of crossings with old letters,
identities and readers is plain (`plainAt_crossWordR`, `plainAt_crossReadR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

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
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X)

/-- **A coupon whose typed coupons are natural is plain** at every right lift. -/
theorem plusPlainAt_coupon (k : Fin (plusRD X R ex).signature.coupons)
    (hnat : ∀ (h : k.val < (plusCore X R ex).coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num (.inl (⟨k.val, h⟩, ρ)))) :
    PlainAt (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (Expr.coupon (S := (plusRD X R ex).signature) k) :=
  routeLifted_plainAt (plusTD X R ex) (routePerm X) (plusTD_laws X R ex) (plusCore X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex)
    (RingHom.id _) (fun _ => rfl) k fun h ρ => ⟨_, ((plusTypedCouponsOf X R ex).num_spec _).1,
      ((plusTypedCouponsOf X R ex).num_spec _).2, hnat h ρ⟩

/-- **A crossing of a colour or of its dual with an old letter is a plain coupon.** -/
theorem plusPlainCoupon_cross (s c dir : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c dir false y ∈ plusKeysAt X R ex) :
    PlainCoupon (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (keyCoupon X R ex _ h) := by
  refine ⟨?_, plusPlainAt_coupon X R ex _ fun h' ρ => ?_⟩
  · show wordPerm (𝐋).σ ((plusRD X R ex).signature.input _) = wordPerm (𝐋).σ ((plusRD X R ex).signature.output _)
    rw [keyCoupon_input, keyCoupon_output]
    have h1 : (𝐋).σ (plusLo X R ex (colourLetter (routeTable X R) s c)) = 1 := plusSigma_colour X R ex s c
    cases dir
    · exact (wordPerm_pass_of_one _ _ _ _ h1 h1).symm
    · exact wordPerm_pass_of_one _ _ _ _ h1 h1
  · have e : (⟨(keyCoupon X R ex _ h).val, h'⟩ : Fin (plusCore X R ex).coupons) = plusKeyIdx X R ex _ h := rfl
    rw [e]
    exact plusTD_codeNatural_cross X R ex s c dir y hy h ρ

section Casts

variable {n : ℕ} {S : CouponSignature n} (p : Fin S.coupons → Prop)

theorem allCoupons_castSource {u u' v : List (Fin n)} (h : u = u') (e : SymPlGH.Evaluation.Odd.Record.Expr S u v) :
    Expr.AllCoupons p (SymPlGH.Record.Direct.castSource h e) ↔ Expr.AllCoupons p e := by
  subst h; rfl

theorem allCoupons_castTarget {u v v' : List (Fin n)} (h : v = v') (e : SymPlGH.Evaluation.Odd.Record.Expr S u v) :
    Expr.AllCoupons p (SymPlGH.Record.Direct.castTarget h e) ↔ Expr.AllCoupons p e := by
  subst h; rfl

end Casts

theorem plusPlainCoupon_cross' (s c dir : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c dir false y ∈ plusKeysAt X R ex) :
    PlainCoupon (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat
      (keyCoupon X R ex _ h) :=
  plusPlainCoupon_cross X R ex s c dir y hy h

set_option hygiene false in
local notation "𝐏𝐂" => PlainCoupon (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).dim (routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).σ ((routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat

set_option maxHeartbeats 400000 in
/-- **The crossing of a colour with one old letter** has its crossing coupon as its only coupon. -/
theorem allCoupons_crossOneR_of (p : Fin (plusRD X R ex).signature.coupons → Prop)
    (hp : ∀ (s c : Bool) (y : Letter) (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex),
      y.1 ∈ (routeLetters X).oldLetters → p (keyCoupon X R ex _ h)) (s c : Bool) {y : Letter}
    (hy : y.1 ∈ (routeLetters X).oldLetters) {e₁ : OExpr (plusRD X R ex).signature
      [plusLo X R ex y, plusLo X R ex (colourAt X R s c)] [plusLo X R ex (colourAt X R s c), plusLo X R ex y]}
    (he₁ : crossOneR X R ex s c false y = some e₁) : Expr.AllCoupons p e₁ := by
  unfold crossOneR at he₁
  split_ifs at he₁ with h
  obtain rfl := Option.some.inj he₁
  unfold keyExpr
  rw [allCoupons_castSource, allCoupons_castTarget, allCoupons_castTarget, allCoupons_castSource]
  exact hp s c y h hy

set_option maxHeartbeats 400000 in
/-- **The coupons of the crossing of a colour with a word of old letters** are its crossings with the letters. -/
theorem allCoupons_crossWordR_of (p : Fin (plusRD X R ex).signature.coupons → Prop)
    (hp : ∀ (s c : Bool) (y : Letter) (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex),
      y.1 ∈ (routeLetters X).oldLetters → p (keyCoupon X R ex _ h)) (s c : Bool) :
    ∀ (Y : Word), (∀ a ∈ Y, a.1 ∈ (routeLetters X).oldLetters) →
      ∀ e, crossWordR X R ex s c false Y = some e → Expr.AllCoupons p e := by
  intro Y
  induction Y with
  | nil =>
      intro _ e he
      obtain rfl := Option.some.inj he
      exact (allCoupons_castSource p _ _).mpr trivial
  | cons y Y ih =>
      intro hY e he
      obtain ⟨e₁, he₁, rest⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.mp rest
      refine (allCoupons_castSource p _ _).mpr ((allCoupons_castTarget p _ _).mpr ?_)
      refine ⟨⟨trivial, ih (fun a ha => hY a (List.mem_cons_of_mem _ ha)) e₂ he₂⟩, ?_⟩
      exact (allCoupons_castSource p _ _).mpr
        ⟨allCoupons_crossOneR_of X R ex p hp s c (hY y List.mem_cons_self) he₁, trivial⟩

/-- **The read crossing of a colour with a word of old letters is plain.** -/
theorem plainAt_crossReadR (s : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (routeLetters X).oldLetters) {e}
    (he : crossReadR X R ex s Y = some e) :
    PlainAt (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat e := by
  unfold crossReadR at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  refine (plainAt_of_coupons _ _ _ _ _ ?_).2
  simp only [Expr.AllCoupons, boundedRead, and_true]
  exact allCoupons_crossWordR_of X R ex 𝐏𝐂 (fun s c y h hy => plusPlainCoupon_cross' X R ex s c true y hy h)
    s false Y hY e' he'

/-- **The unit of COPY at the colour of a side is a plain coupon.** -/
theorem plusPlainCoupon_one (s : Bool)
    (h : CouponKey.one (colourAt X R s false) ∈ (routeKeyData X R).keys (T := routeTable X R)) :
    PlainCoupon (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat
      (oldCoupon X R ex (.one (colourAt X R s false)) h) := by
  obtain ⟨hj, e⟩ := colour_isRail X R s false
  refine ⟨?_, plusPlainAt_coupon X R ex _ fun h' ρ => ?_⟩
  · show wordPerm (𝐋).σ ((plusRD X R ex).signature.input _) = wordPerm (𝐋).σ ((plusRD X R ex).signature.output _)
    rw [(oldCoupon_words X R ex _ h).1, (oldCoupon_words X R ex _ h).2]
    have h0 : (𝐋).σ (plusLo X R ex (colourAt X R s false)) = 1 := plusSigma_colour X R ex s false
    show wordPerm (𝐋).σ [] = wordPerm (𝐋).σ [plusLo X R ex (colourAt X R s false)]
    simp [h0]
  · have hidx : (routeCouponsAt X R).idx (.one (colourAt X R s false)) h =
        (routeCouponsAt X R).oneIdx ((routeDatumAt X R).lo (colourAt X R s false)) hj := by
      unfold RouteCoupons.oneIdx
      congr 1
      exact congrArg CouponKey.one e.symm
    have e' : (⟨(oldCoupon X R ex (.one (colourAt X R s false)) h).val, h'⟩ : Fin (plusCore X R ex).coupons) =
        plusOldIdx X R ex ((routeCouponsAt X R).idx _ h) := rfl
    rw [e']
    refine plusTD_codeNatural_old X R ex _ ρ ?_
    rw [hidx]
    have hs : tablePerm D DL DR C X.fixed X.finite
        (RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s false))) = 1 := by
      rw [e]
      exact tablePerm_of_not_old X (routeStrand_names X R s).2 _
    exact codeNatural_routeOne (routeCouponsAt X R) (routeTypedCouponsOf X R) hj hs ρ fun t => by
      rw [e]
      exact routeTD_unitGateData X R s false ρ t

/-- **COPY of three legs at the colour of a side is a plain coupon.** -/
theorem plusPlainCoupon_dup (s : Bool)
    (h : CouponKey.dup (colourAt X R s false) (colourAt X R s false) ∈ (routeKeyData X R).keys (T := routeTable X R)) :
    PlainCoupon (𝐋).dim (𝐋).σ ((𝐋).passage (plusTD_laws X R ex)) (plusRD X R ex).signatureMat
      (oldCoupon X R ex (.dup (colourAt X R s false) (colourAt X R s false)) h) := by
  obtain ⟨hj, e⟩ := colour_isRail X R s false
  refine ⟨?_, plusPlainAt_coupon X R ex _ fun h' ρ => ?_⟩
  · show wordPerm (𝐋).σ ((plusRD X R ex).signature.input _) = wordPerm (𝐋).σ ((plusRD X R ex).signature.output _)
    rw [(oldCoupon_words X R ex _ h).1, (oldCoupon_words X R ex _ h).2]
    have h0 : (𝐋).σ (plusLo X R ex (colourAt X R s false)) = 1 := plusSigma_colour X R ex s false
    show wordPerm (𝐋).σ [plusLo X R ex (colourAt X R s false)] =
      wordPerm (𝐋).σ [plusLo X R ex (colourAt X R s false), plusLo X R ex (colourAt X R s false)]
    simp [h0]
  · have hidx : (routeCouponsAt X R).idx (.dup (colourAt X R s false) (colourAt X R s false)) h =
        (routeCouponsAt X R).dupIdx ((routeDatumAt X R).lo (colourAt X R s false))
          ((routeDatumAt X R).lo (colourAt X R s false)) hj hj rfl := by
      unfold RouteCoupons.dupIdx
      congr 1
      rw [e]
    have e' : (⟨(oldCoupon X R ex (.dup (colourAt X R s false) (colourAt X R s false)) h).val, h'⟩ :
        Fin (plusCore X R ex).coupons) = plusOldIdx X R ex ((routeCouponsAt X R).idx _ h) := rfl
    rw [e']
    refine plusTD_codeNatural_old X R ex _ ρ ?_
    rw [hidx]
    have hs : tablePerm D DL DR C X.fixed X.finite
        (RouteCoupons.nameLetterOf (κ := routeKeyData X R) ((routeDatumAt X R).lo (colourAt X R s false))) = 1 := by
      rw [e]
      exact tablePerm_of_not_old X (routeStrand_names X R s).2 _
    exact codeNatural_routeDup (routeCouponsAt X R) (routeTypedCouponsOf X R) hj hj rfl hs hs ρ fun t => by
      rw [e]
      exact routeTD_dupGateData X R s false false ρ t

/-- **A value read in `ℂ` is the value in the field of the datum**: the embedding of the field is injective. -/
theorem mapRep_of_matC {Pd : PlusData} {u v : List (Fin Pd.R.letters)} (e : OExpr Pd.R.signature u v)
    {F : List ℕ → List ℕ → Pd.L.K} (h : MapRep Pd.R.letterDim Pd.matC e fun o i => Pd.ι (F o i)) :
    MapRep Pd.R.letterDim Pd.R.signatureMat e F := by
  intro y x
  have hy := h y x
  rw [value_matC, Matrix.map_apply] at hy
  exact Pd.ι.injective hy

end SymPlGH.Paper.Section14Record
