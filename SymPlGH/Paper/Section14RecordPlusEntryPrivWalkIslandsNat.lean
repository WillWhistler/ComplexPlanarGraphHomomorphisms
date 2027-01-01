module

public import SymPlGH.Paper.Section14RecordPlusEntryForcedNatural
public import SymPlGH.Paper.Section14RecordPlusEntryClosureNatural
public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter

/-!
# The coupons of the route are natural at the typed datum of `D⁺` (Section 14.10, Lemma 14.37)

The island cores of the evaluation of `D⁺` are expressions of the route read in the datum of `D⁺` (`plusOldExpr`). A
coupon of the route is a coupon of `D⁺` with the words and the entries of the coupon of the route, so it is natural at
the typed datum of `D⁺` at every lift as soon as it is untwisted and its typed coupons of the route are natural for
every code (`plusOld_liftNat_of_code`, by `plusTD_codeNatural_old`). Renaming the coupons along a map that keeps their
words carries forcedness up to read layers (`forcedRBy_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-! ## Forcedness along a renaming of the coupons -/

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} (good : Fin S'.coupons → Prop) (g : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (g k) = S.input k) (hout : ∀ k, S'.output (g k) = S.output k)

theorem forcedBy_cast' {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OExpr S' a b) :
    ForcedBy good (hb ▸ ha ▸ e : OExpr S' u v) ↔ ForcedBy good e := by
  subst ha hb
  rfl

theorem isReadLayer_cast' {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OExpr S' a b) :
    Expr.IsReadLayer (hb ▸ ha ▸ e : OExpr S' u v) ↔ Expr.IsReadLayer e := by
  subst ha hb
  rfl

theorem forcedRBy_cast' {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OExpr S' a b) :
    ForcedRBy good (hb ▸ ha ▸ e : OExpr S' u v) ↔ ForcedRBy good e := by
  subst ha hb
  rfl

/-- **Renaming the coupons keeps forcedness**, read through the renaming. -/
theorem forcedBy_mapSig : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    ForcedBy good (Expr.mapSig g hin hout e) ↔ ForcedBy (fun k => good (g k)) e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [forcedBy_cast']
      rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp e e' => by
      simp only [Expr.mapSig, ForcedBy]
      rw [forcedBy_mapSig e, forcedBy_mapSig e']
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, ForcedBy]
      rw [forcedBy_mapSig e, forcedBy_mapSig e']

/-- **Renaming the coupons keeps read layers.** -/
theorem isReadLayer_mapSig : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    Expr.IsReadLayer (Expr.mapSig g hin hout e) ↔ Expr.IsReadLayer e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [isReadLayer_cast']
      rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp _ _ => Iff.rfl
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, Expr.IsReadLayer]
      rw [isReadLayer_mapSig e, isReadLayer_mapSig e']

/-- **Renaming the coupons keeps forcedness up to read layers**, read through the renaming. -/
theorem forcedRBy_mapSig : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    ForcedRBy good (Expr.mapSig g hin hout e) ↔ ForcedRBy (fun k => good (g k)) e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [forcedRBy_cast']
      rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp e e' => by
      simp only [Expr.mapSig, ForcedRBy]
      rw [forcedRBy_mapSig e, forcedRBy_mapSig e', forcedBy_mapSig good g hin hout e,
        forcedBy_mapSig good g hin hout e', isReadLayer_mapSig g hin hout e, isReadLayer_mapSig g hin hout e']
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, ForcedRBy]
      rw [forcedRBy_mapSig e, forcedRBy_mapSig e']

end MapSig

/-! ## The coupons of the route at the typed datum of `D⁺` -/

section Route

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

attribute [local irreducible] plusCore plusTD

set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

/-- The permutation of the datum letter of a letter at the lifts of `D⁺` is that of the route. -/
theorem plusSigma_lo_route (y : Letter) :
    (routeLifted (plusTD X R ex) 𝐟 𝐜 (routePerm X)).σ ((plusCore X R ex).lo y) =
      (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ ((routeDatumAt X R).lo y) := by
  rw [routeLifted_σ_lo_canon (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex),
    routeLifted_σ_lo_canon (routeTD X R) 𝐟 𝐜 (routePerm X) (routeDatumAt X R)]

/-- The permutation of a word of datum letters at the lifts of `D⁺` is that of the route. -/
theorem plusWordPerm_route (w : Word) :
    wordPerm (routeLifted (plusTD X R ex) 𝐟 𝐜 (routePerm X)).σ (w.map (plusCore X R ex).lo) =
      wordPerm (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ (w.map (routeDatumAt X R).lo) := by
  induction w with
  | nil => rfl
  | cons y w ih => rw [List.map_cons, List.map_cons, wordPerm_cons, wordPerm_cons, ih, plusSigma_lo_route]

/-- **A coupon of the route is untwisted in `D⁺` when it is untwisted in the route.** -/
theorem plusOld_untwisted (k : Fin (routeDatumAt X R).coupons)
    (hk : RouteUntwisted (routeTD X R) (routeDatumAt X R) 𝐟 𝐜 (routePerm X) ((routeDatumAt X R).tableCoupon 𝐟 𝐜 k)) :
    RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex k)) := by
  unfold RouteUntwisted at hk ⊢
  rw [EvenDatumCore.tableCoupon_input, EvenDatumCore.tableCoupon_output] at hk ⊢
  rw [plusOld_words, plusWordPerm_route, plusWordPerm_route]
  exact hk

/-- **A coupon of the route is natural at the typed datum of `D⁺` at every lift** when it is untwisted and its typed
coupons of the route are natural for every code. -/
theorem plusOld_liftNat_of_code (k : Fin (routeDatumAt X R).coupons)
    (hk : RouteUntwisted (routeTD X R) (routeDatumAt X R) 𝐟 𝐜 (routePerm X) ((routeDatumAt X R).tableCoupon 𝐟 𝐜 k))
    (hc : ∀ ρ, (routeTD X R).CodeNatural ((routeTypedCouponsOf X R).num (.inl (k, ρ)))) :
    (𝐋𝐍) ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex k)) := by
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _
    (plusOld_untwisted X R ex k hk)).mpr fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex k)))
  rw [routeTypedCoupon_table]
  exact (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_old X R ex k ρ (hc ρ))

/-- **The units of COPY of the route are natural at the typed datum of `D⁺`**, at every rail letter. -/
theorem plusOne_liftNat (j : Fin (2 * (routeKeyData X R).names.length))
    (hj : RouteCoupons.IsRail (κ := routeKeyData X R) j) :
    (𝐋𝐍) ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex ((routeCouponsAt X R).oneIdx j hj))) := by
  obtain ⟨sh, e⟩ := routeRail_nameLetter X R hj
  have hs : routePerm X (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j) = 1 := by
    rw [e]
    exact tablePerm_of_not_old X (routeStrand_names X R sh).2 _
  refine plusOld_liftNat_of_code X R ex _ ?_ fun ρ =>
    codeNatural_routeOne (routeCouponsAt X R) (routeTypedCouponsOf X R) hj hs ρ fun t => by
      rw [e]
      exact routeTD_unitGateData X R sh _ ρ t
  have hσ : (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ j = 1 := by
    change routePerm X (untypedLetter j) = 1
    exact hs
  unfold RouteUntwisted
  rw [(routeCouponsAt X R).oneIdx_input, (routeCouponsAt X R).oneIdx_output (routeNames_nodup X R)]
  simp only [wordPerm_cons, wordPerm_nil, hσ, one_mul]
  rfl

/-- **The duplications of COPY of the route are natural at the typed datum of `D⁺`**, at every two rail letters of
one strand. -/
theorem plusDup_liftNat (j j' : Fin (2 * (routeKeyData X R).names.length))
    (hj : RouteCoupons.IsRail (κ := routeKeyData X R) j) (hj' : RouteCoupons.IsRail (κ := routeKeyData X R) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j').1 =
      (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j).1) :
    (𝐋𝐍) ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex ((routeCouponsAt X R).dupIdx j j' hj hj' hjj))) := by
  obtain ⟨sh, e⟩ := routeRail_nameLetter X R hj
  have e1 : (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j).1 = (routeTable X R).L.strand sh :=
    congrArg Prod.fst e
  have e' : RouteCoupons.nameLetterOf (κ := routeKeyData X R) j' =
      ((routeTable X R).L.strand sh, (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j').2) :=
    Prod.ext (hjj.trans e1) rfl
  have hs : routePerm X (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j) = 1 := by
    rw [e]
    exact tablePerm_of_not_old X (routeStrand_names X R sh).2 _
  have hs' : routePerm X (RouteCoupons.nameLetterOf (κ := routeKeyData X R) j') = 1 := by
    rw [e']
    exact tablePerm_of_not_old X (routeStrand_names X R sh).2 _
  refine plusOld_liftNat_of_code X R ex _ ?_ fun ρ =>
    codeNatural_routeDup (routeCouponsAt X R) (routeTypedCouponsOf X R) hj hj' hjj hs hs' ρ fun t => by
      rw [e, e']
      exact routeTD_dupGateData X R sh _ _ ρ t
  have hσ : (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ j = 1 := by
    change routePerm X (untypedLetter j) = 1
    exact hs
  have hσ' : (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ j' = 1 := by
    change routePerm X (untypedLetter j') = 1
    exact hs'
  unfold RouteUntwisted
  rw [(routeCouponsAt X R).dupIdx_input (routeNames_nodup X R), (routeCouponsAt X R).dupIdx_output (routeNames_nodup X R)]
  simp only [wordPerm_cons, wordPerm_nil, hσ, hσ', one_mul]

/-- **The letter transports of the route through old letters are natural at the typed datum of `D⁺`**: a transport
of a bank current by `plusTrans_liftNatural`, any other transport by its zero entries. -/
theorem plusTp_liftNat (x : Letter) (hx : x.1 ∈ (routeTable X R).oldLetters) (M : ℕ) :
    (𝐋𝐍) ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex ((routeCouponsAt X R).transIdx x M))) := by
  by_cases hM : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList
  · have htp : (routeCouponsAt X R).transIdx x M =
        (routeCouponsAt X R).transIdx x (canonName (routeKeyData X R).names M) := by
      simp only [RouteCoupons.transIdx, canonName_idem (routeNames_pos X R)]
    rw [htp]
    exact plusTrans_liftNatural X R ex x hx _ hM
  · exact routeLiftNatural_of_zero (plusCore_rangeSection X R ex) _ fun o i => by
      rw [plusOld_table]
      exact routeTransIdx_zero X R x hx M hM o i

/-- **The passages of the dual rails of the route are natural at the typed datum of `D⁺`**: through an old letter by
the gate squares of the route, off the old letters by their zero entries. -/
theorem plusRot_liftNat (sh : Bool) (z : Letter) :
    (𝐋𝐍) ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex (routeRotIdx X R sh z))) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hcz : routeRotIdx X R sh (canonLetter (routeKeyData X R).names z) = routeRotIdx X R sh z := by
    unfold routeRotIdx
    congr 2
    exact canonLetter_idem (routeNames_pos X R) z
  rw [← hcz]
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  generalize canonLetter (routeKeyData X R).names z = z at hzn ⊢
  by_cases hz : z.1 ∈ (routeLetters X).oldLetters
  case neg =>
    exact routeLiftNatural_of_zero (plusCore_rangeSection X R ex) _ fun o i => by
      rw [plusOld_table]
      exact routeRot_zero X R sh z hzn hz o i
  have hrail : routePerm X ((routeTable X R).L.strand sh, true) = 1 := tablePerm_of_not_old X hAold true
  refine plusOld_liftNat_of_code X R ex _ ?_ fun ρ => codeNatural_routeRail (routeTypedCouponsOf X R)
    (a := ((routeTable X R).L.strand sh, true)) hAn hrail (route_rot_in X R sh) (route_rot_out X R sh) z ρ fun t =>
    (routeLetters X).routeRail_swapGateData X.ex X.opposite X.fixes X.probes X.fixed X.M X.edge X.left X.right
    X.conjK X.keep X.finite (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
    (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
    (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite) (routeLabelledName_identified X R) sh
    ((routeTable X R).L.strand sh) hAn (fun w => by rw [tablePerm_of_not_old X hAold false]; rfl)
    (routeLabelledName_railIdentified X R _ hAn sh (Or.inl rfl)) ((routeTable X R).dim_strand sh) (routeDatumAt X R)
    (routeRotIdx X R sh) (routeTable X R) (fun b => congrFun fit.pass b) z hzn hz (routeTable_dim_old X R hz)
    (fun o i => routeRotTable X R sh z hzn o i) ρ t
  have hσ : (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ
      ((routeDatumAt X R).lo ((routeTable X R).L.strand sh, true)) = 1 := by
    rw [routeLifted_σ_lo_canon (routeTD X R) 𝐟 𝐜 (routePerm X) (routeDatumAt X R),
      show canonLetter (routeKeyData X R).names ((routeTable X R).L.strand sh, true) =
        ((routeTable X R).L.strand sh, true) from Prod.ext (canonName_of_mem hAn) rfl]
    exact hrail
  unfold RouteUntwisted
  rw [EvenDatumCore.tableCoupon_input, EvenDatumCore.tableCoupon_output, route_rot_in X R sh, route_rot_out X R sh]
  simp only [wordPerm_cons, wordPerm_nil, hσ, one_mul, mul_one]

/-- **The closures of the charts of the route onto the rails are natural at the typed datum of `D⁺`.** -/
theorem plusClose_liftNat {sh : Bool} {ch : ℕ} {u v : Word}
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand sh) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R))
    (hv : v = [((routeTable X R).L.strand sh, true), ((routeTable X R).L.strand sh, false)]) :
    (𝐋𝐍) ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex ((routeCouponsAt X R).idx _ h))) := by
  obtain ⟨M, rfl, rfl⟩ := routeClosure_key X R h hv
  subst hv
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hNo : (routeLetters X).bankN sh M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem sh M
  have hNn := routeNames_old X R _ hNo
  have hsN : tablePerm D DL DR C X.fixed X.finite ((routeLetters X).bankN sh M, true) = 1 := by
    rw [show ((routeLetters X).bankN sh M, true) =
        (((routeLetters X).bankN sh M, false).1, !((routeLetters X).bankN sh M, false).2) from rfl,
      tablePerm_dual, EvenTableLetters.tablePerm_bank X.fixed X.finite sh _ ⟨M, rfl⟩, inv_one]
  have hsA := tablePerm_of_not_old X hAold true
  have hsA' := tablePerm_of_not_old X hAold false
  refine plusOld_liftNat_of_code X R ex _ ?_ fun ρ => codeNatural_routeClose (routeCouponsAt X R)
    (routeTypedCouponsOf X R) h hNn hAn hsN hsA hsA' ρ fun t =>
      routeTD_closeGateData X R sh M ρ t _ fun y₁ y₂ z h₁ h₂ _ => by
        rw [(routeCouponsAt X R).idx_table]
        exact congrArg _ (routeClosure_entry X R sh M z y₁ y₂ h₁ h₂)
  have hσ : ∀ y : Letter, y.1 ∈ (routeKeyData X R).names →
      (routeLifted (routeTD X R) 𝐟 𝐜 (routePerm X)).σ ((routeDatumAt X R).lo y) = routePerm X y := fun y hy => by
    rw [routeLifted_σ_lo_canon (routeTD X R) 𝐟 𝐜 (routePerm X) (routeDatumAt X R),
      show canonLetter (routeKeyData X R).names y = y from Prod.ext (canonName_of_mem hy) rfl]
  unfold RouteUntwisted
  rw [(routeCouponsAt X R).idx_input, (routeCouponsAt X R).idx_output]
  simp only [RouteKeyData.words, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil]
  rw [hσ ((routeLetters X).bankN sh M, true) hNn, hσ ((routeTable X R).L.strand sh, true) hAn,
    hσ ((routeTable X R).L.strand sh, false) hAn]
  simp only [routePerm, hsN, hsA, hsA', one_mul]

end Route

end SymPlGH.Paper.Section14Record
