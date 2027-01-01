module

public import SymPlGH.Evaluation.Odd.Typed.ChargedPalette
public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Evaluation.Odd.Record.ChargedInputsExist

/-!
# The coupons of the charged datum are palette maps

Lemma 15.7 (the vertex expansion: coordinate products adding the charges, the field at the root, one edge
on every edge), Lemma 15.23, Lemma 15.17 (the leg expansion by the dual seed),
Lemma 13.25 (coupons are stored actual maps).

At a framed cyclic presentation `D` with period `N`, with the charged letter `l(s, g)` placed on the typed letter of
shore `s` at current `g` of the local palette (`Typed.chargeWord`), every coupon of the charged datum on the record
presentation (`couponMat`, with the field values and the block of the presentation, the inverse root and the
seeds) is a palette map between the typed words of its letters (`chargedCoupon_isPaletteMap`): unit states and
counits are the unit fields, coproducts and products the coordinate product, field effects the adjoints of the
states of the mirror labels, conjugate field effects the adjoints of the states of the labels, edge maps one
edge, conjugate edge maps the adjoint of the edge of the other shore, edge caps an edge closed by a cap, their
reflections the adjoint edge closed by a cap, and the leg expansions and their reflections the seed states placed
beside a wire. The seeds enter as palette states on `l(s, 1)` with their conjugates on `l(s, −1)` (Lemma 15.17:
the dual seed `U w / |U w|` and its genuine dual).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period]

local notation "Rl" => FramedCyclicPresentation.localPalette D period
/-- The left order of the local palette divides the period. -/
theorem localPalette_leftOrder_dvd : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ period :=
  Nat.gcd_dvd_right _ _

/-- The right order of the local palette divides the period. -/
theorem localPalette_rightOrder_dvd : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ period :=
  Nat.gcd_dvd_right _ _

local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period

/-- The charge current at `0` is `0`. -/
theorem chargeCurrent_zero (s : Bool) : chargeCurrent Rl period hLo hRo s 0 = 0 := by
  cases s <;> simp only [chargeCurrent, map_zero] <;> rfl

/-- The right charge current at `r` is `r` modulo the right order. -/
theorem chargeCurrent_natCast_snd (r : ℕ) :
    (chargeCurrent Rl period hLo hRo true (r : ZMod period)).2 = (r : ZMod (Rl).rightOrder) := by
  simp [chargeCurrent]

/-- The left charge current at `r` is `r` modulo the left order. -/
theorem chargeCurrent_natCast_fst (r : ℕ) :
    (chargeCurrent Rl period hLo hRo false (r : ZMod period)).1 = (r : ZMod (Rl).leftOrder) := by
  simp [chargeCurrent]

/-- **Every coupon of the charged datum is a palette map** of the local palette, between the typed words of its
charged letters. -/
theorem chargedCoupon_isPaletteMap (T : ThetaData Rl (frameEmb D)) (Mi : ComplexMirror Rl (frameEmb D))
    {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K) (rootC : ℂ) (root_ne : rootC ≠ 0)
    (seed : Bool → Fin qP → ℂ)
    (hσ : ∀ s, IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s 1))
      (Matrix.of fun y _ => seed s y))
    (hτ : ∀ s, IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s (-1)))
      (Matrix.of fun y _ => star (seed s y)))
    (c : ChargedCoupon period (recordPresentation D ι)) :
    IsPaletteMap (frameEmb D)
      (X := chargeWord Rl period hLo hRo (inWord period (recordPresentation D ι) (recordPalette D period ι) c))
      (Y := chargeWord Rl period hLo hRo (outWord period (recordPresentation D ι) c))
      ((couponMat period (recordPresentation D ι) (recordPalette D period ι) (recordFields D ι) (recordBlock D)
        rootC⁻¹ seed c).submatrix
          (chargeWordIndex Rl period hLo hRo (outWord period (recordPresentation D ι) c))
          (chargeWordIndex Rl period hLo hRo
            (inWord period (recordPresentation D ι) (recordPalette D period ι) c))) := by
  have hinv : rootC⁻¹ ≠ 0 := inv_ne_zero root_ne
  have cl := chargeLetter_letter Rl period hLo hRo
  have cadd : ∀ s f (a b : Degree period),
      chargeLetter Rl period hLo hRo (l period s (Degree.canonOf f (a.charge + b.charge))) =
        (s, chargeCurrent Rl period hLo hRo s a.charge + chargeCurrent Rl period hLo hRo s b.charge) :=
    fun s f a b => by rw [cl, Degree.charge_canonOf, chargeCurrent_add]
  have cnegOne : ∀ s, chargeLetter Rl period hLo hRo (l period s Degree.negOne) =
      (s, -chargeCurrent Rl period hLo hRo s 1) := fun s => by
    rw [cl, Degree.charge_negOne, chargeCurrent_neg]
  have cpos : ∀ s (a : Degree period), chargeLetter Rl period hLo hRo (l period s a) =
      (s, -chargeCurrent Rl period hLo hRo s (-a).charge) := fun s a => by
    rw [cl, Degree.charge_neg, chargeCurrent_neg, neg_neg]
  have rm1 : (chargeCurrent Rl period hLo hRo true (-1)).2 = -1 := by
    simp only [chargeCurrent, map_neg, map_one]
  have lm1 : (chargeCurrent Rl period hLo hRo false (-1)).1 = -1 := by
    simp only [chargeCurrent, map_neg, map_one]
  have rp1 : (chargeCurrent Rl period hLo hRo true 1).2 = 1 := by
    simp only [chargeCurrent, map_one]
  have lp1 : (chargeCurrent Rl period hLo hRo false 1).1 = 1 := by
    simp only [chargeCurrent, map_one]
  rcases c with ⟨s, (f | ⟨k, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)⟩
  · -- unit state
    refine IsPaletteMap.of_eq (isPaletteMap_unitState (cl s (Degree.canonOf f 0)) ?_) (by funext y x; rfl)
    rw [Degree.charge_canonOf, chargeCurrent_zero]
    cases s <;> rfl
  · -- counit
    refine IsPaletteMap.of_eq (isPaletteMap_counitLetter (cl s _) ?_) (by funext y x; rfl)
    rw [Degree.charge_canonOf]
    cases s
    · show (ZMod.castHom hLo (ZMod (Rl).leftOrder) ((((Rl).leftOrder : ℕ) : ZMod period) * k)) = 0
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    · show (ZMod.castHom hRo (ZMod (Rl).rightOrder) ((((Rl).rightOrder : ℕ) : ZMod period) * k)) = 0
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · -- coproduct
    exact IsPaletteMap.of_eq (isPaletteMap_node T (cadd s f a b) (cl s a) (cl s b)) (by funext y x; rfl)
  · -- product
    exact IsPaletteMap.of_eq (isPaletteMap_nodeAdj T (cadd s f a b) (cl s a) (cl s b)) (by funext y x; rfl)
  · -- field effect: the adjoint of the state of the mirror label
    refine IsPaletteMap.of_eq (isPaletteMap_fieldEffect (cl s _) (recordFields D ι s i) ?_) (by funext y x; rfl)
    cases s
    · have h := isPaletteMap_leftLabel (emb := frameEmb D)
        (Mi.placement.leftLabel ((coefficientLeftLabel ι.toRingHom).symm i))
        (c := chargeCurrent Rl period hLo hRo false ((shoreFieldGrade (recordPalette D period ι) false i : ℕ) :
          ZMod period)) (by
          rw [chargeCurrent_natCast_fst, Mi.placement.left_grade, neg_neg]
          rfl)
      refine IsPaletteMap.of_eq h ?_
      funext y u
      simp only [Matrix.of_apply]
      rw [Mi.left]
      rfl
    · have h := isPaletteMap_rightLabel (emb := frameEmb D)
        (Mi.placement.rightLabel ((coefficientRightLabel ι.toRingHom).symm i))
        (c := chargeCurrent Rl period hLo hRo true ((shoreFieldGrade (recordPalette D period ι) true i : ℕ) :
          ZMod period)) (by
          rw [chargeCurrent_natCast_snd, Mi.placement.right_grade, neg_neg]
          rfl)
      refine IsPaletteMap.of_eq h ?_
      funext y u
      simp only [Matrix.of_apply]
      rw [Mi.right]
      rfl
  · -- edge map
    cases s
    · exact IsPaletteMap.of_eq (isPaletteMap_edgeMap_left (cl false Degree.negOne) (cl true Degree.one) lm1 rp1 hinv)
        (by funext y x; rfl)
    · exact IsPaletteMap.of_eq (isPaletteMap_edgeMap_right (cl true Degree.negOne) (cl false Degree.one) rm1 lp1 hinv)
        (by funext y x; rfl)
  · -- edge cap
    cases s
    · exact IsPaletteMap.of_eq (isPaletteMap_edgeCap_left T (cl false Degree.negOne) (cnegOne true) lm1 rp1 hinv)
        (by funext y x; rfl)
    · exact IsPaletteMap.of_eq (isPaletteMap_edgeCap_right T (cl true Degree.negOne) (cnegOne false) rm1 lp1 hinv)
        (by funext y x; rfl)
  · -- leg expansion
    exact IsPaletteMap.of_eq (isPaletteMap_legIn rfl (by rw [cl s Degree.one]; exact hσ s)) (by funext y x; rfl)
  · -- its adjoint
    exact IsPaletteMap.of_eq (isPaletteMap_legOut rfl (by rw [cl s Degree.one]; exact hσ s)) (by funext y x; rfl)
  · -- conjugate field effect: the adjoint of the state of the label
    refine IsPaletteMap.of_eq (isPaletteMap_fieldEffect (cl s _) (fun x => star (recordFields D ι s i x)) ?_)
      (by funext y x; rfl)
    cases s
    · have h := isPaletteMap_leftLabel (emb := frameEmb D) ((coefficientLeftLabel ι.toRingHom).symm i)
        (c := chargeCurrent Rl period hLo hRo false
          (-((shoreFieldGrade (recordPalette D period ι) false i : ℕ) : ZMod period))) (by
          rw [chargeCurrent_neg, Prod.fst_neg, chargeCurrent_natCast_fst]
          rfl)
      refine IsPaletteMap.of_eq h ?_
      funext y u
      simp only [Matrix.of_apply, recordFields, recordFields₀, star_star]
      rfl
    · have h := isPaletteMap_rightLabel (emb := frameEmb D) ((coefficientRightLabel ι.toRingHom).symm i)
        (c := chargeCurrent Rl period hLo hRo true
          (-((shoreFieldGrade (recordPalette D period ι) true i : ℕ) : ZMod period))) (by
          rw [chargeCurrent_neg, Prod.snd_neg, chargeCurrent_natCast_snd]
          rfl)
      refine IsPaletteMap.of_eq h ?_
      funext y u
      simp only [Matrix.of_apply, recordFields, recordFields₀, star_star]
      rfl
  · -- conjugate edge map
    cases s
    · exact IsPaletteMap.of_eq
        (isPaletteMap_conjEdgeMap_left (cl false Degree.one) (cl true Degree.negOne) lp1 rm1 hinv)
        (by funext y x; rfl)
    · exact IsPaletteMap.of_eq
        (isPaletteMap_conjEdgeMap_right (cl true Degree.one) (cl false Degree.negOne) rp1 lm1 hinv)
        (by funext y x; rfl)
  · -- reflected edge cap
    cases s
    · exact IsPaletteMap.of_eq
        (isPaletteMap_reflEdgeCap_left T (cl true Degree.one) (cpos false Degree.one) lm1 rp1 hinv)
        (by funext y x; rfl)
    · exact IsPaletteMap.of_eq
        (isPaletteMap_reflEdgeCap_right T (cl false Degree.one) (cpos true Degree.one) rm1 lp1 hinv)
        (by funext y x; rfl)
  · -- reflected leg expansion
    exact IsPaletteMap.of_eq (isPaletteMap_reflLegIn rfl (by rw [cl s Degree.negOne]; exact hτ s)) (by funext y x; rfl)
  · -- its adjoint
    refine IsPaletteMap.of_eq (isPaletteMap_reflLegOut rfl (by rw [cl s Degree.negOne]; exact hτ s)) ?_
    funext x zy
    simp only [star_star]
    rfl

/-- **Every coupon of the charged datum is a palette map** at a framed cyclic presentation with at least one
colour, with its theta data and the mirror of its local palette. -/
theorem chargedCoupon_isPaletteMap_of_cyclic (C : FramedCyclicPresentation D period) (positive : 0 < qP)
    {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K) (rootC : ℂ) (root_ne : rootC ≠ 0)
    (seed : Bool → Fin qP → ℂ)
    (hσ : ∀ s, IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s 1))
      (Matrix.of fun y _ => seed s y))
    (hτ : ∀ s, IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s (-1)))
      (Matrix.of fun y _ => star (seed s y)))
    (c : ChargedCoupon period (recordPresentation D ι)) :
    IsPaletteMap (frameEmb D)
      (X := chargeWord Rl period hLo hRo (inWord period (recordPresentation D ι) (recordPalette D period ι) c))
      (Y := chargeWord Rl period hLo hRo (outWord period (recordPresentation D ι) c))
      ((couponMat period (recordPresentation D ι) (recordPalette D period ι) (recordFields D ι) (recordBlock D)
        rootC⁻¹ seed c).submatrix
          (chargeWordIndex Rl period hLo hRo (outWord period (recordPresentation D ι) c))
          (chargeWordIndex Rl period hLo hRo
            (inWord period (recordPresentation D ι) (recordPalette D period ι) c))) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  exact chargedCoupon_isPaletteMap D period (thetaData C positive) Mi ι rootC root_ne seed hσ hτ c

end SymPlGH.Evaluation.Odd.Record
