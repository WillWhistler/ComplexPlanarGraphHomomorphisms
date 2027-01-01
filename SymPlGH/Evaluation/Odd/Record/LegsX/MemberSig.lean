module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberIso

/-!
# The coupons of the charged datum with rotations are palette maps

Theorem 15.20 (the rotations of the coupons), Theorem 15.22 and Lemma 15.7.

At a support pair, read in the complex numbers:
* the genuine cup of the letters `l(s, d) l(s, −d)` is the unit state on `l(s, 0)` followed by the coordinate
  coproduct `l(s, 0) → l(s, d) l(s, −d)` (`pm_genCup`), and the genuine cap is its adjoint (`pm_genCap`);
* every coupon of the charged datum is a palette map on its words (`pm_baseCoupon`);
* the rotation of a coupon with one input is the cup of the dual of the input followed by the coupon (`pm_rotation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period] (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

namespace LegsX

/-- The genuine cup of two letters, in complex coordinates. -/
def genCup (b c : Fin (Charged.dLetters period)) : Matrix (WordIdx dq [b, c]) (WordIdx dq []) ℂ :=
  fun y _ => if y.1 = y.2.1 then 1 else 0

/-- The genuine cap of two letters, in complex coordinates. -/
def genCap (b c : Fin (Charged.dLetters period)) : Matrix (WordIdx dq []) (WordIdx dq [b, c]) ℂ :=
  fun _ y => if y.1 = y.2.1 then 1 else 0

include pair in
/-- **The genuine cup of `l(s, d) l(s, −d)` is a palette map**: the unit state on `l(s, 0)`, then the coordinate
coproduct. -/
theorem pm_genCup (C : FramedCyclicPresentation D period) (s : Bool) (d : Degree period) :
    PMc [] [l period s d, l period s (-d)] (genCup period (l period s d) (l period s (-d))) := by
  have hunit := pm_coupon D period pair C (AlgHom.id ℚ D.presentation.field.K) ⟨s, .inl false⟩
  have hnode := pm_node D period pair C s d (-d) (Degree.canonOf false 0)
    (by rw [Degree.charge_canonOf, Degree.charge_neg, add_neg_cancel])
  refine (hunit.comp hnode).of_eq ?_
  ext ⟨y₁, y₂, ⟨⟩⟩ ⟨⟩
  show ∑ x : Fin qP × Unit, nodeMat qP (y₁, y₂, ()) x * unitStateMat qP x () = _
  simp only [nodeMat, unitStateMat, Matrix.of_apply, mul_one, Fintype.sum_prod_type, Fintype.sum_unique, genCup]
  by_cases h : y₁ = y₂
  · subst h; simp
  · simp only [h, ite_false]
    exact Finset.sum_eq_zero fun x _ => by
      split_ifs with hx
      · exact absurd (hx.1.trans hx.2.symm) h
      · rfl

include pair in
theorem pm_genCap (C : FramedCyclicPresentation D period) (s : Bool) (d : Degree period) :
    PMc [l period s d, l period s (-d)] [] (genCap period (l period s d) (l period s (-d))) := by
  refine (pm_genCup D period pair C s d).adjoint.of_eq ?_
  ext ⟨⟩ y
  simp only [Matrix.conjTranspose_apply, genCup, genCap]
  split_ifs <;> simp_all

theorem heq_genCup {b b' c c' : Fin (Charged.dLetters period)} (hb : b = b') (hc : c = c') :
    HEq (genCup (qP := qP) period b c) (genCup (qP := qP) period b' c') := by
  subst hb hc; rfl

include pair in
/-- **The rotation of a palette map with one input is a palette map**: the genuine cup of the dual of the input
letter, followed by the map beside the identity. -/
theorem pm_rot (C : FramedCyclicPresentation D period) (a : Fin (Charged.dLetters period))
    (V : List (Fin (Charged.dLetters period))) (M : Matrix (WordIdx dq V) (WordIdx dq [a]) ℂ) (h : PMc [a] V M) :
    PMc [] (Charged.ddual period a :: V) (Matrix.of fun dv _ => M dv.2 (dv.1, ())) := by
  have ha := Charged.dletter_dletterEquiv period a
  have hc : l period (Charged.dletterEquiv period a).1 (-(-(Charged.dletterEquiv period a).2)) = a := by
    rw [Degree.neg_neg]; exact ha
  have hcup := pm_congr D period (u' := []) (v' := [Charged.ddual period a, a]) rfl
    (by rw [hc]; rfl)
    (pm_genCup D period pair C (Charged.dletterEquiv period a).1 (-(Charged.dletterEquiv period a).2))
    (genCup period (Charged.ddual period a) a) (heq_genCup period rfl hc)
  have hT := hcup.comp ((pm_one D period [Charged.ddual period a]).append h)
  refine hT.of_eq ?_
  ext ⟨d, v⟩ ⟨⟩
  rw [Matrix.mul_apply]
  rw [← (Record.appendEquiv dq [Charged.ddual period a] [a]).symm.sum_comp]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  change ∑ x1 : Fin qP, ∑ x2 : Unit, ∑ x3 : Fin qP, ∑ x4 : Unit,
    (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (d, ()) (x1, x2) * M v (x3, x4) *
      genCup period (Charged.ddual period a) a (x1, (x3, x4)) () = M v (d, ())
  simp only [Fintype.sum_unique, Matrix.one_apply, Prod.mk.injEq, and_true, genCup]
  rw [Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

variable {D period pair}

theorem heq_wordMat {u v u' v' : List (Fin (Charged.dLetters period))} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx dq v) (WordIdx dq u) ℂ} {M' : Matrix (WordIdx dq v') (WordIdx dq u') ℂ}
    (h : ∀ y x, M' y x = M (cast (congrArg (WordIdx dq) hv.symm) y) (cast (congrArg (WordIdx dq) hu.symm) x)) :
    HEq M M' := by
  subst hu hv
  exact heq_of_eq (Matrix.ext fun y x => (h y x).symm)

variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}
  (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (hXS : XS.SupportRecord pair)

local notation "Rb" => XS.base.bendDatum XS.base_dual_dual

theorem bend_lt_of_base {k : Fin (Rb).signature.coupons} (hk : k.val < XS.base.coupons) :
    k.val < (Rb).coupons := by
  show k.val < XS.base.coupons + XS.base.coupons
  omega

theorem bend_input_base {k : Fin (Rb).signature.coupons} (hk : k.val < XS.base.coupons) :
    (Rb).signature.input k = XS.base.couponIn ⟨k.val, hk⟩ := by
  rw [RecordDatum.signature_input_lt k (bend_lt_of_base XS hk)]
  simp only [RecordDatum.bendDatum, hk, dite_true]

theorem bend_output_base {k : Fin (Rb).signature.coupons} (hk : k.val < XS.base.coupons) :
    (Rb).signature.output k = XS.base.couponOut ⟨k.val, hk⟩ := by
  rw [RecordDatum.signature_output_lt k (bend_lt_of_base XS hk)]
  simp only [RecordDatum.bendDatum, hk, dite_true]

include hXS in
/-- **The coupons of the charged datum are palette maps on their words.** -/
theorem pm_baseCoupon (C : FramedCyclicPresentation D period) (j : Fin XS.base.coupons) :
    PMc (XS.base.couponIn j) (XS.base.couponOut j)
      (Matrix.of fun y x => XS.L.complexEmbedding (XS.base.coupon j y x)) := by
  have h := pm_coupon D period pair C XS.ι ((chargedCouponEquiv period (recordPresentation D XS.ι)).symm j)
  refine pm_congr D period (u' := XS.base.couponIn j) (v' := XS.base.couponOut j) rfl rfl h _
    (heq_of_eq (Matrix.ext fun y x => ?_))
  symm
  change XS.L.complexEmbedding (XS.f (XS.complexData.coupon j y x)) = _
  refine (XS.hf _ (XS.complexData.coupon_mem j y x)).trans ?_
  have e : XS.complexData.coupon j = couponMat period (recordPresentation D XS.ι)
      (recordPalette D period XS.ι) XS.fields XS.block XS.invRoot XS.seed
      ((chargedCouponEquiv period (recordPresentation D XS.ι)).symm j) :=
    couponMatrix_chargedResolved period (recordPresentation D XS.ι) (recordPalette D period XS.ι) XS.fields
      XS.block XS.invRoot XS.seed lsS FrS LtS lrdS XS.h XS.e (k' := j) rfl rfl rfl
  have e2 : couponMat period (recordPresentation D XS.ι) (recordPalette D period XS.ι) XS.fields XS.block
      XS.invRoot XS.seed ((chargedCouponEquiv period (recordPresentation D XS.ι)).symm j) =
      couponMat period (recordPresentation D XS.ι) (recordPalette D period XS.ι) (recordFields D XS.ι)
        (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair)
        ((chargedCouponEquiv period (recordPresentation D XS.ι)).symm j) := by
    rw [hXS.fields_eq, hXS.block_eq, hXS.invRoot_eq, hXS.seed_eq]
  exact congrFun (congrFun (e.trans e2) _) _

include hXS in
/-- **The coupons of the charged datum, in the signature of its datum with rotations, are palette maps.** -/
theorem pm_sigCoupon (C : FramedCyclicPresentation D period) (k : Fin (Rb).signature.coupons)
    (hk : k.val < XS.base.coupons) :
    PMc ((Rb).signature.input k) ((Rb).signature.output k)
      (Matrix.of fun y x => XS.L.complexEmbedding ((Rb).signatureMat k y x)) := by
  refine pm_congr D period (bend_input_base XS hk).symm (bend_output_base XS hk).symm
    (pm_baseCoupon XS hXS C ⟨k.val, hk⟩) _
    (heq_wordMat (bend_input_base XS hk).symm (bend_output_base XS hk).symm fun y x => ?_)
  rw [Matrix.of_apply, Matrix.of_apply]
  refine congrArg XS.L.complexEmbedding
    ((RecordDatum.signatureMat_lt_apply (R := Rb) k (bend_lt_of_base XS hk) y x).trans
    ((entry_of_heq ((XS.base).bendDatum_coupon_heq_lt XS.base_dual_dual ⟨k.val, bend_lt_of_base XS hk⟩ hk)
      (congrArg (WordIdx XS.base.letterDim) (by simp [RecordDatum.bendDatum, hk]))
      (congrArg (WordIdx XS.base.letterDim) (by simp [RecordDatum.bendDatum, hk])) _ _).trans ?_))
  congr 1 <;> exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

theorem base_cup_apply (a : Fin (Charged.dLetters period)) (y₁ y₂ : Fin qP) :
    XS.L.complexEmbedding (XS.base.cup a (y₁, (y₂, ())) ()) = if y₂ = y₁ then 1 else 0 := by
  exact (XS.hf _ (XS.complexData.cup_mem a (y₁, (y₂, ())) ())).trans (chargedResolvedInputs_cups period
    (recordPresentation D XS.ι) (recordPalette D period XS.ι) XS.fields XS.block XS.invRoot XS.seed lsS lrdS a
    y₁ y₂)

theorem base_cap_apply (a : Fin (Charged.dLetters period)) (y₂ y₁ : Fin qP) :
    XS.L.complexEmbedding (XS.base.cap a () (y₂, (y₁, ()))) = if y₂ = y₁ then 1 else 0 := by
  exact (XS.hf _ (XS.complexData.cap_mem a () (y₂, (y₁, ())))).trans (chargedResolvedInputs_caps period
    (recordPresentation D XS.ι) (recordPalette D period XS.ι) XS.fields XS.block XS.invRoot XS.seed lsS lrdS a
    y₂ y₁)

theorem letter_eq (a : Fin (Charged.dLetters period)) :
    a = l period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2 :=
  (Charged.dletter_dletterEquiv period a).symm

theorem dual_eq (a : Fin (Charged.dLetters period)) :
    XS.base.dual a = l period (Charged.dletterEquiv period a).1 (-(Charged.dletterEquiv period a).2) := rfl

include hXS in
/-- **The cups of the charged letters, in the signature of the datum with rotations, are palette maps.** -/
theorem pm_sigCup (C : FramedCyclicPresentation D period) (k : Fin (Rb).signature.coupons)
    (h1 : ¬ k.val < (Rb).coupons) (h2 : k.val < (Rb).coupons + (Rb).letters) :
    PMc ((Rb).signature.input k) ((Rb).signature.output k)
      (Matrix.of fun y x => XS.L.complexEmbedding ((Rb).signatureMat k y x)) := by
  have hlet : (Rb).letters = Charged.dLetters period := rfl
  set a : Fin (Charged.dLetters period) := ⟨k.val - (Rb).coupons, by omega⟩ with ha
  have hw : [l period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2,
      l period (Charged.dletterEquiv period a).1 (-(Charged.dletterEquiv period a).2)] =
      (Rb).signature.output k := by
    rw [RecordDatum.signature_cup_output k h1 h2]
    show [Charged.dletter period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2,
      Charged.ddual period a] = [a, Charged.ddual period a]
    rw [Charged.dletter_dletterEquiv]
  refine pm_congr D period (RecordDatum.signature_cup_input k h1 h2).symm hw
    (pm_genCup D period pair C _ _) _ (heq_wordMat (RecordDatum.signature_cup_input k h1 h2).symm hw fun y x => ?_)
  rw [Matrix.of_apply]
  refine (congrArg XS.L.complexEmbedding (RecordDatum.signatureMat_cup_apply (R := Rb) k h1 h2 y x)).trans ?_
  have hM : ∀ (z : WordIdx dq [a, Charged.ddual period a]) (w : Unit),
      XS.L.complexEmbedding (XS.base.cup a z w) =
        genCup period (l period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2)
          (l period (Charged.dletterEquiv period a).1 (-(Charged.dletterEquiv period a).2)) z w := by
    rintro ⟨y₁, y₂, ⟨⟩⟩ ⟨⟩
    refine (base_cup_apply XS a y₁ y₂).trans ?_
    show _ = if y₁ = y₂ then 1 else 0
    exact if_congr eq_comm rfl rfl
  refine (hM _ _).trans ?_
  congr 1

include hXS in
/-- **The caps of the charged letters, in the signature of the datum with rotations, are palette maps.** -/
theorem pm_sigCap (C : FramedCyclicPresentation D period) (k : Fin (Rb).signature.coupons)
    (h1 : ¬ k.val < (Rb).coupons) (h2 : ¬ k.val < (Rb).coupons + (Rb).letters) :
    PMc ((Rb).signature.input k) ((Rb).signature.output k)
      (Matrix.of fun y x => XS.L.complexEmbedding ((Rb).signatureMat k y x)) := by
  have hlet : (Rb).letters = Charged.dLetters period := rfl
  have hk := k.2
  change k.val < (Rb).coupons + (Rb).letters + (Rb).letters at hk
  set a : Fin (Charged.dLetters period) := ⟨k.val - (Rb).coupons - (Rb).letters, by omega⟩ with ha
  have hw : [l period (Charged.dletterEquiv period a).1 (-(Charged.dletterEquiv period a).2),
      l period (Charged.dletterEquiv period a).1 (-(-(Charged.dletterEquiv period a).2))] =
      (Rb).signature.input k := by
    rw [RecordDatum.signature_cap_input k h1 h2, Degree.neg_neg]
    show [Charged.ddual period a,
      Charged.dletter period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2] =
      [Charged.ddual period a, a]
    rw [Charged.dletter_dletterEquiv]
  refine pm_congr D period hw (RecordDatum.signature_cap_output k h1 h2).symm
    (pm_genCap D period pair C _ _) _ (heq_wordMat hw (RecordDatum.signature_cap_output k h1 h2).symm fun y x => ?_)
  rw [Matrix.of_apply]
  refine (congrArg XS.L.complexEmbedding (RecordDatum.signatureMat_cap_apply (R := Rb) k h1 h2 y x)).trans ?_
  have hM : ∀ (w : Unit) (z : WordIdx dq [Charged.ddual period a, a]),
      XS.L.complexEmbedding (XS.base.cap a w z) =
        genCap period (l period (Charged.dletterEquiv period a).1 (-(Charged.dletterEquiv period a).2))
          (l period (Charged.dletterEquiv period a).1 (-(-(Charged.dletterEquiv period a).2))) w z := by
    rintro ⟨⟩ ⟨y₂, y₁, ⟨⟩⟩
    exact base_cap_apply XS a y₂ y₁
  refine (hM _ _).trans ?_
  congr 1

theorem bent_apply (a : Fin (Charged.dLetters period)) (V : List (Fin (Charged.dLetters period)))
    (M : Matrix (WordIdx XS.base.letterDim V) (WordIdx XS.base.letterDim [a]) XS.L.K) (d : Fin qP)
    (v : WordIdx dq V) :
    XS.L.complexEmbedding (XS.base.bentMatrixAux XS.base_dual_dual [a] M (d, v) ()) =
      XS.L.complexEmbedding (M v (d, ())) := by
  change XS.L.complexEmbedding (∑ x : Fin qP, XS.base.cup (XS.base.dual a)
    (d, (Fin.cast (congrArg XS.base.letterDim (XS.base_dual_dual a)).symm x, ())) () * M v (x, ())) = _
  refine (map_sum _ _ _).trans ?_
  have hx : ∀ x : Fin qP, XS.L.complexEmbedding (XS.base.cup (XS.base.dual a)
      (d, (Fin.cast (congrArg XS.base.letterDim (XS.base_dual_dual a)).symm x, ())) () * M v (x, ())) =
      if d = x then XS.L.complexEmbedding (M v (x, ())) else 0 := fun x => by
    refine (map_mul _ _ _).trans ?_
    refine (congrArg (· * XS.L.complexEmbedding (M v (x, ()))) (base_cup_apply XS _ d _)).trans ?_
    by_cases h : d = x
    · subst h
      refine (congrArg (· * XS.L.complexEmbedding (M v (d, ())))
        (ite_eq_left_iff.mpr fun h2 => (h2 (Fin.ext rfl)).elim)).trans ?_
      simp
    · split_ifs with h2
      · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h
      · simp
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_ite_eq]
  simp

include hXS in
/-- **The rotations of the charged coupons, in the signature of the datum with rotations, are zero or palette
maps**: a coupon with one input rotates to a palette map (`pm_rot`), any other to the zero state. -/
theorem pm_sigRot (C : FramedCyclicPresentation D period) (k : Fin (Rb).signature.coupons)
    (h1 : XS.base.coupons ≤ k.val) (h2 : k.val < (Rb).coupons) :
    (∀ y x, (Rb).signatureMat k y x = 0) ∨
      PMc ((Rb).signature.input k) ((Rb).signature.output k)
        (Matrix.of fun y x => XS.L.complexEmbedding ((Rb).signatureMat k y x)) := by
  have hc : (Rb).coupons = XS.base.coupons + XS.base.coupons := rfl
  have hlt : ¬ k.val < XS.base.coupons := by omega
  set j : Fin XS.base.coupons := ⟨k.val - XS.base.coupons, by omega⟩ with hj
  have hHeq : HEq ((Rb).coupon ⟨k.val, h2⟩) (XS.base.bentMatrix XS.base_dual_dual j) :=
    XS.base.bendDatum_coupon_heq_ge XS.base_dual_dual ⟨k.val, h2⟩ hlt
  have hin : (Rb).signature.input k = [] := by
    rw [RecordDatum.signature_input_lt k h2]
    simp only [RecordDatum.bendDatum, hlt, dite_false]
  have hout : (Rb).signature.output k =
      (XS.base.couponIn j).map XS.base.dual ++ XS.base.couponOut j := by
    rw [RecordDatum.signature_output_lt k h2]
    simp only [RecordDatum.bendDatum, hlt, dite_false]
    rfl
  have key : ∀ (u : List (Fin XS.base.letters)) (hu : XS.base.couponIn j = u)
      (hout' : (Rb).signature.output k = u.map XS.base.dual ++ XS.base.couponOut j) (y x),
      (Rb).signatureMat k y x = XS.base.bentMatrixAux XS.base_dual_dual u (XS.base.couponCast j hu rfl)
        (cast (congrArg (WordIdx XS.base.letterDim) hout') y)
        (cast (congrArg (WordIdx XS.base.letterDim) hin) x) := by
    intro u hu hout' y x
    refine (RecordDatum.signatureMat_lt_apply (R := Rb) k h2 y x).trans
      ((entry_of_heq (hHeq.trans (XS.base.heq_bentMatrixAux XS.base_dual_dual j hu rfl))
        (congrArg (WordIdx XS.base.letterDim) ((RecordDatum.signature_output_lt k h2).symm.trans hout'))
        (congrArg (WordIdx XS.base.letterDim) ((RecordDatum.signature_input_lt k h2).symm.trans hin)) _ _).trans ?_)
    congr 1
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
  rcases hu : XS.base.couponIn j with _ | ⟨a, _ | ⟨b, w⟩⟩
  · exact .inl fun y x => (key [] hu (hout.trans (by rw [hu])) y x).trans rfl
  · right
    have hout' : (Rb).signature.output k = [a].map XS.base.dual ++ XS.base.couponOut j := hout.trans (by rw [hu])
    have hM := pm_congr D period hu rfl (pm_baseCoupon XS hXS C j)
      (Matrix.of fun y x => XS.L.complexEmbedding (XS.base.couponCast j hu rfl y x))
      (heq_wordMat hu rfl fun y x => by
        rw [Matrix.of_apply, Matrix.of_apply]
        refine congrArg XS.L.complexEmbedding ((entry_of_heq (XS.base.heq_couponCast j hu rfl) rfl
          (congrArg (WordIdx XS.base.letterDim) hu.symm) y x).trans ?_)
        rfl)
    refine pm_congr D period hin.symm hout'.symm (pm_rot D period pair C a _ _ hM) _
      (heq_wordMat hin.symm hout'.symm fun y x => ?_)
    rw [Matrix.of_apply, Matrix.of_apply]
    refine (congrArg XS.L.complexEmbedding (key [a] hu hout' y x)).trans ?_
    exact (bent_apply XS a _ _ _ _).trans rfl
  · exact .inl fun y x => (key _ hu (hout.trans (by rw [hu])) y x).trans rfl

include hXS in
/-- **Every coupon of the signature of the charged datum with rotations is zero or a palette map.** -/
theorem pm_sig (C : FramedCyclicPresentation D period) (k : Fin (Rb).signature.coupons) :
    (∀ y x, (Rb).signatureMat k y x = 0) ∨
      PMc ((Rb).signature.input k) ((Rb).signature.output k)
        (Matrix.of fun y x => XS.L.complexEmbedding ((Rb).signatureMat k y x)) := by
  by_cases h0 : k.val < XS.base.coupons
  · exact .inr (pm_sigCoupon XS hXS C k h0)
  by_cases h1 : k.val < (Rb).coupons
  · exact pm_sigRot XS hXS C k (by omega) h1
  by_cases h2 : k.val < (Rb).coupons + (Rb).letters
  · exact .inr (pm_sigCup XS hXS C k h1 h2)
  · exact .inr (pm_sigCap XS hXS C k h1 h2)

end LegsX

end SymPlGH.Evaluation.Odd.Record
