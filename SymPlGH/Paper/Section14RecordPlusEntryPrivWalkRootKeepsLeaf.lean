module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals
public import SymPlGH.Paper.Section14RecordPlusEntryEvalCarries
public import SymPlGH.Paper.Section14RecordPlusEntryTupleCouponSel
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Paper.Section14RecordPlusEntryCrossCode
public import SymPlGH.Paper.Section14RecordPlusEntryTransportSkip
public import SymPlGH.Even.Direct.Typed.TypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.Route.RouteRailLetterCode

/-!
# The typed leaf entries of `D⁺` keep the selected parts off the colours (Section 14.10)

The leaf entries of the island cores of `D⁺` at the kit are the enlarged leaves of the route read in the datum of
`D⁺` (`plusOldExpr`). Their typed images keep the selected parts off the summed letters of `D⁺`, its colours
(`plusKeeps_typedImage_kitLeaf`):

* renaming the coupons keeps the selected parts at every node, read through the renaming (`selNodes_mapSig`); a leaf
  of the route keeps them at every node when its rail passages and its caps carry positions (`selNodes_dlEntry`);
* the coupons of the typed datum of `D⁺` carrying positions (`plusLeafCarries`) are the typed passages of the dual
  rails of the route, the genuine cups of the colours and the genuine caps; they carry alike at every right lift
  (`plusLeafCarries_coupon`);
* a typed passage of a dual rail of the route keeps the selection of its travelling letter, the rail being a colour
  (`plusRot_selMapS`): it is natural for every code and carries the code reader of the letter to the code reader passed
  through the rail, as at the route (`plusRot_letterCode`), and the coupon outputs off the colours pass the travelling
  letter at its slot; the genuine cups of the colours output colours and the genuine caps output nothing
  (`plusLeafCouponSelS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Renaming the coupons -/

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} (carries : Fin S'.coupons → Bool) (g : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (g k) = S.input k) (hout : ∀ k, S'.output (g k) = S.output k)

theorem selNodes_cast' {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OExpr S' a b) :
    Expr.SelNodes carries (hb ▸ ha ▸ e : OExpr S' u v) ↔ Expr.SelNodes carries e := by
  subst ha hb
  rfl

theorem occHead_cast' {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OExpr S' a b) :
    Expr.occHead carries (hb ▸ ha ▸ e : OExpr S' u v) = Expr.occHead carries e := by
  subst ha hb
  rfl

theorem isReads_cast' {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OExpr S' a b) :
    Expr.IsReads (hb ▸ ha ▸ e : OExpr S' u v) ↔ Expr.IsReads e := by
  subst ha hb
  rfl

/-- **Renaming the coupons keeps reader layers.** -/
theorem isReads_mapSig : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    Expr.IsReads (Expr.mapSig g hin hout e) ↔ Expr.IsReads e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [isReads_cast']
      rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp _ _ => Iff.rfl
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, Expr.IsReads]
      rw [isReads_mapSig e, isReads_mapSig e']

/-- **Renaming the coupons keeps the occurrences at the head**, read through the renaming. -/
theorem occHead_mapSig : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    Expr.occHead carries (Expr.mapSig g hin hout e) = Expr.occHead (fun k => carries (g k)) e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [occHead_cast']
      rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp _ _ => rfl
  | _, _, .tensor _ _ => rfl

/-- **Renaming the coupons keeps the selected parts at every node**, read through the renaming. -/
theorem selNodes_mapSig : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    Expr.SelNodes carries (Expr.mapSig g hin hout e) ↔ Expr.SelNodes (fun k => carries (g k)) e
  | _, _, .coupon k => by
      simp only [Expr.mapSig]
      rw [selNodes_cast']
      rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp e e' => by
      simp only [Expr.mapSig, Expr.SelNodes]
      rw [selNodes_mapSig e, selNodes_mapSig e', occHead_mapSig carries g hin hout e,
        isReads_mapSig g hin hout e']
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, Expr.SelNodes]
      rw [selNodes_mapSig e, selNodes_mapSig e']

end MapSig

/-! ## The leaves of the route keep the selected parts at every node -/

section Leaf

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (T : ReplayTable L.K) (s : Bool) (rotIdx : Letter → Fin C.coupons)
  (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])

/-- **A leaf of the route keeps the selected parts at every node** when its rail passages and the genuine
caps carry positions: its read cups and caps read at their legs, and its rail cap is a genuine cap. -/
theorem selNodes_dlEntry (carries : Fin (C.datum f conj).signature.coupons → Bool)
    (hrot : ∀ z, carries (C.tableCoupon f conj (rotIdx z)) = true)
    (hcap : ∀ b, carries (datumCap (C.datum f conj) b) = true) (Z : Word) :
    Expr.SelNodes carries (dlEntry C f conj T s rotIdx rotIn rotOut Z) := by
  unfold dlEntry
  rw [selNodes_castSource]
  refine selNodes_leafFold _ _ _ _ _ _ _ (fun z => ?_) (fun b => ?_) (fun b => ?_) ?_ Z
  · exact (selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr (hrot z))
  · exact selNodes_letterCupRead_any _ _ _ b
  · exact Or.inr ⟨selNodes_of_isReads _ _ (isReads_readsOn _),
      selNodes_letterCapOf (loD C f conj) (loD_dualLetter C f conj) hcap b⟩
  · exact selNodes_letterCapOf (loD C f conj) (loD_dualLetter C f conj) hcap _

end Leaf

/-! ## The coupons of `D⁺` carrying positions at the leaves -/

section Plus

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
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- **The carrying coupons of `D⁺` at the leaves**: the passages of the dual rails of the route. -/
def plusRotCarries (k : Fin (plusRD X R ex).signature.coupons) : Bool :=
  open Classical in decide (∃ sh z, k = (plusCore X R ex).tableCoupon 𝐟 𝐜 (plusOld X R ex (routeRotIdx X R sh z)))

/-- **The carrying coupons of the typed datum of `D⁺` at the leaves**: the typed passages of the dual rails of the
route at every right lift, the genuine cups of the colours and the genuine caps. -/
abbrev plusLeafCarries : Fin (plusTDatum X R ex).signature.coupons → Bool :=
  plusCarriesT X R ex (plusRotCarries X R ex) (plusSmT X R ex)

attribute [local irreducible] plusCore plusTD

theorem plusCarriesT_cup (cr : Fin (plusRD X R ex).signature.coupons → Bool)
    (smT : Fin (plusTDatum X R ex).letters → Bool) (b : Fin (plusTDatum X R ex).letters) :
    plusCarriesT X R ex cr smT (datumCup (plusTDatum X R ex) b) = smT b := by
  have hlt : b.val < 2 * (typedNames 𝐕 𝐍).length := b.isLt
  have h₁ : ¬ (datumCup (plusTDatum X R ex) b).val < (plusTD X R ex).coupons := by
    change ¬ (plusTD X R ex).coupons + b.val < (plusTD X R ex).coupons
    omega
  have h₂ : (datumCup (plusTDatum X R ex) b).val < (plusTD X R ex).coupons + 2 * (typedNames 𝐕 𝐍).length := by
    change (plusTD X R ex).coupons + b.val < (plusTD X R ex).coupons + 2 * (typedNames 𝐕 𝐍).length
    omega
  unfold plusCarriesT
  rw [dite_eq_right h₁, dite_eq_left h₂]
  congr 1
  ext
  change (plusTD X R ex).coupons + b.val - (plusTD X R ex).coupons = b.val
  omega

theorem plusCarriesT_cap (cr : Fin (plusRD X R ex).signature.coupons → Bool)
    (smT : Fin (plusTDatum X R ex).letters → Bool) (b : Fin (plusTDatum X R ex).letters) :
    plusCarriesT X R ex cr smT (datumCap (plusTDatum X R ex) b) = true := by
  have hlt : b.val < 2 * (typedNames 𝐕 𝐍).length := b.isLt
  have h₁ : ¬ (datumCap (plusTDatum X R ex) b).val < (plusTD X R ex).coupons := by
    change ¬ (plusTD X R ex).coupons + 2 * (typedNames 𝐕 𝐍).length + b.val < (plusTD X R ex).coupons
    omega
  have h₂ : ¬ (datumCap (plusTDatum X R ex) b).val < (plusTD X R ex).coupons + 2 * (typedNames 𝐕 𝐍).length := by
    change ¬ (plusTD X R ex).coupons + 2 * (typedNames 𝐕 𝐍).length + b.val <
      (plusTD X R ex).coupons + 2 * (typedNames 𝐕 𝐍).length
    omega
  unfold plusCarriesT
  rw [dite_eq_right h₁, dite_eq_right h₂]

/-- **The typed coupons of a coupon of `D⁺` carry alike at every right lift.** -/
theorem plusLeafCarries_coupon (ρ : Equiv.Perm 𝐕) (k : Fin (plusRD X R ex).signature.coupons) :
    plusLeafCarries X R ex ((plusTypedImage X R ex).coupon ρ k) =
      plusLeafCarries X R ex ((plusTypedImage X R ex).coupon 1 k) := by
  unfold plusLeafCarries
  rw [plusTypedImage_coupon]
  rcases routeCoupon_cases (f := 𝐟) (conj := 𝐜) k with ⟨k', rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [routeTypedCoupon_table, routeTypedCoupon_table, plusCarriesT_table, plusCarriesT_table]
  · rw [routeTypedCoupon_cup, routeTypedCoupon_cup, routeCupAt, routeCupAt, plusCarriesT_cup, plusCarriesT_cup]
    exact (plusSmT_lo X R ex _ b).trans (plusSmT_lo X R ex _ b).symm
  · rw [routeTypedCoupon_cap, routeTypedCoupon_cap, routeCapAt, routeCapAt, plusCarriesT_cap, plusCarriesT_cap]

/-! ## The typed passages of the dual rails -/

/-- The typed letters of the colour of a side are summed. -/
theorem plusSmT_strand (sh o : Bool) (μ : Equiv.Perm 𝐕) :
    plusSmT X R ex ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, o) μ)) = true :=
  plusSmT_colour X R ex sh o μ

/-- The input letters of a typed passage of a dual rail of the route in `D⁺`. -/
theorem plusRot_in (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) :
    ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusOld X R ex (routeRotIdx X R sh z), ρ)))).1.map (plusTD X R ex).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 (canonLetter 𝐍 z) (railLineLift 𝐬 𝐍 z ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, true) ρ)] := by
  rw [plusTD_old_words, typedRail_words (routeTypedCouponsOf X R) (routeStrand_names X R sh).1
    (tablePerm_of_not_old X (routeStrand_names X R sh).2 true) (route_rot_in X R sh) (route_rot_out X R sh) z ρ]
  rfl

/-- The output letters of a typed passage of a dual rail of the route in `D⁺`. -/
theorem plusRot_out (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) :
    ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusOld X R ex (routeRotIdx X R sh z), ρ)))).2.map (plusTD X R ex).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, true) (railLineLift 𝐬 𝐍 z ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 (canonLetter 𝐍 z) (railLineLift 𝐬 𝐍 z ρ))] := by
  rw [plusTD_old_words, typedRail_words (routeTypedCouponsOf X R) (routeStrand_names X R sh).1
    (tablePerm_of_not_old X (routeStrand_names X R sh).2 true) (route_rot_in X R sh) (route_rot_out X R sh) z ρ]
  rfl

theorem routeRot_inT (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) :
    ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl (routeRotIdx X R sh z, ρ)))).1.map
      (routeTD X R).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 (canonLetter 𝐍 z) (railLineLift 𝐬 𝐍 z ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, true) ρ)] := by
  rw [typedRail_words (routeTypedCouponsOf X R) (routeStrand_names X R sh).1
    (tablePerm_of_not_old X (routeStrand_names X R sh).2 true) (route_rot_in X R sh) (route_rot_out X R sh) z ρ]
  rfl

theorem routeRot_outT (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) :
    ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl (routeRotIdx X R sh z, ρ)))).2.map
      (routeTD X R).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, true) (railLineLift 𝐬 𝐍 z ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 (canonLetter 𝐍 z) (railLineLift 𝐬 𝐍 z ρ))] := by
  rw [typedRail_words (routeTypedCouponsOf X R) (routeStrand_names X R sh).1
    (tablePerm_of_not_old X (routeStrand_names X R sh).2 true) (route_rot_in X R sh) (route_rot_out X R sh) z ρ]
  rfl

/-- **The typed passages of the dual rails of the route carry the readers of the letters at the typed datum of
`D⁺`** (10.1–10.2, 14.1): as at the route, the coupon of the route in `D⁺` having the entries
of the coupon of the route. -/
theorem plusRot_letterCode (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) :
    (plusTD X R ex).LetterCode
      ((plusTD X R ex).lo (typedLetter 𝐬 (canonLetter 𝐍 z) (railLineLift 𝐬 𝐍 z ρ)))
      ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, true) ρ))
      ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand sh, true) (railLineLift 𝐬 𝐍 z ρ)))
      ((plusTD X R ex).transportMatrix _ (plusRot_in X R ex sh z ρ) (plusRot_out X R ex sh z ρ)) := by
  refine plusTD_letterCode_old X R ex _ ρ _ _ (routeRot_inT X R ex sh z ρ) (routeRot_outT X R ex sh z ρ) ?_
  have hB : ∀ o i, ((railSwapMatrix (routeTD X R) (routeDatumAt X R) 𝐬 (routeRotIdx X R sh)
      ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) o i =
      (routeLetters X).K.complexEmbedding ((routeTD X R).couponTable
        ((routeTypedCouponsOf X R).num (.inl (routeRotIdx X R sh z, ρ))) (idxList (routeTD X R).dim _ o)
        (idxList (routeTD X R).dim _ i)) := fun o i => by
    rw [((routeTypedCouponsOf X R).num_spec _).2]
    rfl
  rw [transportMatrix_eq_of_apply (routeTD X R) _ (routeRot_inT X R ex sh z ρ) (routeRot_outT X R ex sh z ρ) _ hB]
  exact routeTD_rail_letterCode X R sh z ρ

/-- **The typed passages of the dual rails of the route keep the selection of their travelling letter at the typed
datum of `D⁺`, the colours summed**: the passage is natural for every code, carries the
code reader of its letter to the code reader passed through the rail, its output rail is a colour, and the coupon
output off the colours passes the travelling letter at its slot. -/
theorem plusRot_selMapS (sh : Bool) (z : Letter) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
    (su : SelWord (plusTDatum X R ex))
    (hsu : su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
      ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex (routeRotIdx X R sh z), ρ)))))
    (hcn : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      ((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
        (.inl (plusOld X R ex (routeRotIdx X R sh z), ρ)))))
      g) :
    SelMapS (plusTD_laws X R ex) (plusSmT X R ex) ((plusTDatum X R ex).unitOf (plusTD_laws X R ex)
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon ((plusTD X R ex).tableCoupon 𝐟 𝐜
        ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex (routeRotIdx X R sh z), ρ))))) g)
      ((plusTDatum X R ex).posOf su)
      ((plusTDatum X R ex).posOf (plusCouponOutS X R ex ((plusTD X R ex).tableCoupon 𝐟 𝐜
        ((plusTypedCouponsOf X R ex).num (.inl (plusOld X R ex (routeRotIdx X R sh z), ρ)))) g su)) := by
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hrail : 𝐬 ((routeTable X R).L.strand sh, true) = 1 := tablePerm_of_not_old X hAold true
  have nat := plusTD_codeNatural_old X R ex _ ρ (codeNatural_routeRail (routeTypedCouponsOf X R) hAn hrail
    (route_rot_in X R sh) (route_rot_out X R sh) z ρ (routeTD_rotSwapGateData X R sh z ρ))
  have hin := ((plusTD X R ex).tableCoupon_input (f := 𝐟) (conj := 𝐜) _).trans (plusRot_in X R ex sh z ρ)
  have hout := ((plusTD X R ex).tableCoupon_output (f := 𝐟) (conj := 𝐜) _).trans (plusRot_out X R ex sh z ρ)
  refine (plusTD X R ex).selMapS_tableCoupon_swap (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusTD_laws X R ex) (plusSmT X R ex) _ _ _ _ (plusRot_in X R ex sh z ρ) (plusRot_out X R ex sh z ρ) nat
    (plusRot_letterCode X R ex sh z ρ) (plusSmT_strand X R ex sh true _) g hcn _ _ ?_
  show (plusTDatum X R ex).posOf (summedOutSel _ _ _ _ _ su) 1 = _
  rw [hin, hout]
  rw [hin] at hsu
  refine posOf_summedOutSel_pass _ _ _ ?_ (plusTD_readerCount_colour X R ex sh true _ _) su hsu
  simp [summedLeak, plusSmT_colour]

/-! ## The carrying coupons keep the selected parts -/

/-- **The coupons of the typed datum of `D⁺` carrying positions at the leaves keep the selected parts off the
colours**: the typed passages of the dual rails by `plusRot_selMapS`, the genuine cups of
the colours output colours, and the genuine caps output nothing. -/
theorem plusLeafCouponSelS :
    CouponSelS (plusTD_laws X R ex) (plusSmT X R ex) (plusCouponOutS X R ex) (plusLeafCarries X R ex) := by
  intro k hk g su hsu hcn
  unfold plusLeafCarries at hk
  rcases typedCoupon_cases (plusTD X R ex) 𝐟 𝐜 (plusTypedCouponsOf X R ex) k with ⟨c, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases c with ⟨k₀, ρ⟩ | x
    · rw [plusCarriesT_table] at hk
      unfold plusRotCarries at hk
      classical
      obtain ⟨sh, z, hz⟩ := of_decide_eq_true hk
      have hk₀ : k₀ = plusOld X R ex (routeRotIdx X R sh z) := Fin.ext (by have hv := congrArg Fin.val hz; exact hv)
      subst hk₀
      exact plusRot_selMapS X R ex sh z ρ g su hsu hcn
    · exfalso
      have h₁ : (((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num (.inr x))) : ℕ) <
          (plusTD X R ex).coupons := ((plusTypedCouponsOf X R ex).num (.inr x)).isLt
      unfold plusCarriesT at hk
      rw [dite_eq_left h₁] at hk
      have hc : (⟨(((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num (.inr x))) : ℕ), h₁⟩ :
          Fin (plusTD X R ex).coupons) = (plusTypedCouponsOf X R ex).num (.inr x) := rfl
      rw [hc, typedCouponOf_num] at hk
      exact Bool.noConfusion hk
  · rw [plusCarriesT_cup] at hk
    refine selMapS_of_summed (fun a ha => ?_) _ _ _
    rw [datumCup_output] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hk
    · exact plusSmT_dual X R ex b hk
  · refine selMapS_of_summed (fun a ha => ?_) _ _ _
    rw [datumCap_output] at ha
    exact absurd ha List.not_mem_nil

end Plus

/-! ## The coupons of a datum with further coupons -/

section OldSig

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C₀ : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K') {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The coupon of a coupon of the table in the datum with further coupons is its coupon there. -/
theorem withKeys_oldSig_tableCoupon (k : Fin C₀.coupons) :
    EvenDatumCore'.oldSig C₀ ks words table f conj (C₀.tableCoupon f conj k) =
      (EvenDatumCore'.withKeys C₀ ks words table).tableCoupon f conj (EvenDatumCore'.oldIdx C₀ ks words table k) := by
  have h : (C₀.tableCoupon f conj k).val < C₀.coupons := k.isLt
  unfold EvenDatumCore'.oldSig
  rw [dif_pos h]
  rfl

/-- The coupon of a genuine cap in the datum with further coupons is the genuine cap there. -/
theorem withKeys_oldSig_datumCap (b : Fin (2 * names.length)) :
    EvenDatumCore'.oldSig C₀ ks words table f conj (datumCap (C₀.datum f conj) b) =
      datumCap ((EvenDatumCore'.withKeys C₀ ks words table).datum f conj) b := by
  have hb := b.isLt
  have h : ¬ (datumCap (C₀.datum f conj) b).val < C₀.coupons := by
    change ¬ C₀.coupons + 2 * names.length + b.val < C₀.coupons
    omega
  unfold EvenDatumCore'.oldSig
  rw [dif_neg h]
  ext
  change C₀.coupons + 2 * names.length + b.val + ks.length =
    (C₀.coupons + ks.length) + 2 * names.length + b.val
  omega

/-- **A coupon map to the datum with further coupons keeps the selected parts at every node**, read through it. -/
theorem selNodes_oldExpr (carries : Fin ((EvenDatumCore'.withKeys C₀ ks words table).datum f conj).signature.coupons → Bool)
    {u v : List (Fin (2 * names.length))} (e : OExpr (C₀.datum f conj).signature u v)
    (h : Expr.SelNodes (fun k => carries (EvenDatumCore'.oldSig C₀ ks words table f conj k)) e) :
    Expr.SelNodes carries (EvenDatumCore'.oldExpr C₀ ks words table f conj e) :=
  (selNodes_mapSig carries _ _ _ e).mpr h

end OldSig

/-! ## The typed leaf entries at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) ex)

/-- **The leaf entries of the island cores at the kit keep the selected parts at every node** when the rail passages
and the genuine caps carry positions. -/
theorem kitCoreAt_dl_selNodes (carries : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.coupons → Bool)
    (hrot : ∀ sh z, carries ((routeDatumAt X 𝐑).tableCoupon 𝐟 𝐜 (routeRotIdx X 𝐑 sh z)) = true)
    (hcap : ∀ b, carries (datumCap ((routeDatumAt X 𝐑).datum 𝐟 𝐜) b) = true) (s : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.dl s) u v = some e₀) : Expr.SelNodes carries e₀ := by
  simp only [kitCoreAt, RouteCoupons.coreAt] at he
  split_ifs at he with h₁
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  unfold kitDlAt dlAtOf at he'
  split_ifs at he' with h₂
  cases he'
  refine (selNodes_castSource _ _ _).mpr ?_
  exact selNodes_dlEntry _ _ _ _ s _ _ _ carries (hrot s) hcap v

/-- **The leaf entries of the island cores at the kit read in `D⁺` keep the selected parts at every node** when the
coupons of `D⁺` of the rail passages of the route and the genuine caps carry positions. -/
theorem plusOldExpr_kitLeaf_selNodes (carries : Fin (plusRD X 𝐑 ex).signature.coupons → Bool)
    (hrot : ∀ sh z, carries ((plusCore X 𝐑 ex).tableCoupon 𝐟 𝐜 (plusOld X 𝐑 ex (routeRotIdx X 𝐑 sh z))) = true)
    (hcap : ∀ b : Fin (2 * (routeKeyData X 𝐑).names.length), carries (datumCap ((plusCore X 𝐑 ex).datum 𝐟 𝐜) b) = true)
    (s : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.dl s) u v = some e₀) : Expr.SelNodes carries (plusOldExpr X 𝐑 ex e₀) :=
  selNodes_oldExpr _ _ _ _ 𝐟 𝐜 carries e₀ (kitCoreAt_dl_selNodes X _
    (fun sh z => by
      have h1 := hrot sh z
      rw [withKeys_oldSig_tableCoupon (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 ex)
        (plusWords (routeTable X 𝐑) (routeKeyData X 𝐑)) (plusTable (routeTable X 𝐑) (routeKeyData X 𝐑)) 𝐟 𝐜
        (routeRotIdx X 𝐑 sh z)]
      exact h1)
    (fun b => by
      have h1 := hcap b
      rw [withKeys_oldSig_datumCap (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 ex)
        (plusWords (routeTable X 𝐑) (routeKeyData X 𝐑)) (plusTable (routeTable X 𝐑) (routeKeyData X 𝐑)) 𝐟 𝐜 b]
      exact h1) s u v e₀ he)

attribute [local irreducible] plusCore plusTD

/-- **The typed leaf entries of the island cores of `D⁺` at the kit keep the selected parts off the colours**, at every right lift: the leaf of the route read in `D⁺` keeps them at every
node, its passages of the dual rails carrying positions and its caps and cups read at their legs; the typed image
keeps them at every node at the typed carrying coupons (`plusLeafCarries`), which keep them off the colours
(`plusLeafCouponSelS`), and every coupon carries the positions off the colours. -/
theorem plusKeeps_typedImage_kitLeaf (s : Bool) (u v : Word)
    (e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo)
      (v.map (routeDatumAt X 𝐑).lo))
    (he : kitCoreAt X (.dl s) u v = some e₀)
    (hu : u.map (routeDatumAt X 𝐑).lo = u.map (plusLo X 𝐑 ex))
    (hv : v.map (routeDatumAt X 𝐑).lo = v.map (plusLo X 𝐑 ex)) (ρ : Equiv.Perm 𝐕)
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀)))) :
    KeepsSelS (plusTD_laws X 𝐑 ex) (plusSmT X 𝐑 ex) (plusCouponOutS X 𝐑 ex)
      (LiftedLetters.typedImage (plusTypedImage X 𝐑 ex) ρ (castSource hu (castTarget hv (plusOldExpr X 𝐑 ex e₀)))
        h) := by
  refine (keepsSelS_typedImage_castSource (plusTypedImage X 𝐑 ex) ρ hu _ h).mpr ?_
  refine (keepsSelS_typedImage_castTarget (plusTypedImage X 𝐑 ex) ρ hv _ _).mpr ?_
  refine keepsSelS_of_selNodes (plusCouponOutS_letters X 𝐑 ex) (plusLeafCouponSelS X 𝐑 ex)
    (couponFlowS_summedOut _ _ _) _ ?_
  refine selNodes_typedImage (plusTypedImage X 𝐑 ex) (carries₀ := fun k =>
    plusLeafCarries X 𝐑 ex ((plusTypedImage X 𝐑 ex).coupon 1 k)) (plusLeafCarries_coupon X 𝐑 ex) ρ _ _ ?_
  refine plusOldExpr_kitLeaf_selNodes X ex _ (fun sh z => ?_) (fun b => ?_) s u v e₀ he
  · unfold plusLeafCarries
    rw [plusTypedImage_coupon, routeTypedCoupon_table (f := 𝐟) (conj := 𝐜), plusCarriesT_table]
    classical
    exact decide_eq_true ⟨sh, z, rfl⟩
  · unfold plusLeafCarries
    rw [plusTypedImage_coupon, routeTypedCoupon_cap (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X 𝐑 ex) 1 b, routeCapAt, plusCarriesT_cap]

end Kit

end SymPlGH.Paper.Section14Record
