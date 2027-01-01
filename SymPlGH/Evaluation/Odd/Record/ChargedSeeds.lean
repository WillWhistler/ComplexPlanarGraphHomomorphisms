module

public import SymPlGH.Evaluation.Odd.Record.ChargedCouponBank
public import SymPlGH.Evaluation.Odd.Typed.PaletteBankLive
public import SymPlGH.Evaluation.Odd.Entrance
public import SymPlGH.Problem.Marked.MarkedMirrorValue

/-!
# The seeds of the leg expansion from the support pair

Lemma 15.17 (the dual seed and its genuine dual), Lemma 15.8 (the support pair), with the planar mirror of the
cyclic palette.

A one-port gadget of the local palette is a palette state on the letter of its port current
(`isPaletteMap_state`); its planar mirror (`mirrorMarked`: the drawing reflected, every edge replaced by the
bundle of `N − 1` parallel edges, every label by its conjugate label) is a palette state on the letter of the
negated current, with the conjugate values (`isPaletteMap_mirrorState`).

The support pair carries on each shore `s` a selected one-port unary of grade `1` or `−1`, so of port current
`−1` or `1` on that shore. Of the unary and its mirror, the one at current `1` is the state `supportState s`, the
other its conjugate at current `−1`. The seed is this state divided by its norm (`supportSeed`): a unit vector
with algebraic entries (`supportSeed_norm`, `supportSeed_algebraic`), a palette state on `l(s, 1)` whose conjugate
is a palette state on `l(s, −1)` (`supportSeed_state`, `supportSeed_conjState`). With these seeds every coupon of
the charged datum is a palette map (`chargedCoupon_isPaletteMap_support`) and a
nonzero multiple of a bank member at the pin charts (`chargedCoupon_mem_bank_support`), at every support pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}

/-- **The mirror of a one-port gadget is the conjugate state** on the letter of the negated port current. -/
theorem isPaletteMap_mirrorState (Mi : ComplexMirror R emb) {s : Bool}
    (G : ResidueBoundaryGadget R (fun _ : Fin 1 => s)) (c : R.PortCurrent)
    (hc : R.CurrentNeutral s (-G.portCurrent 0 - c)) :
    IsPaletteMap emb (X := .empty) (Y := .letter (s, c))
      (Matrix.of fun y _ => star (emb (G.tensor (fun _ => shoreColour s y)))) := by
  let G' : ResidueBoundaryGadget R (fun _ : Fin 1 => s) := G.mirrorMarked Mi.placement
  have hp : G'.portCurrent 0 = -G.portCurrent 0 := by
    have h := G.mirrorMarked_portCurrent Mi.placement 0
    rwa [show (Fin.rev 0 : Fin 1) = 0 from Subsingleton.elim _ _] at h
  have h := isPaletteMap_state (emb := emb) G' c (by rw [hp]; exact hc)
  refine IsPaletteMap.of_eq h ?_
  funext y u
  have e := G.mirrorMarked_tensor emb ((starRingEnd ℂ).comp emb) Mi.placement Mi.edge Mi.left Mi.right
    (fun _ => shoreColour s y)
  exact e.symm

/-- The Euclidean norm of a vector, as a complex number. -/
def stateNorm (v : Fin q → ℂ) : ℂ :=
  (Real.sqrt (∑ y, Complex.normSq (v y)) : ℂ)

/-- The square of the state norm is the squared norm of the vector. -/
theorem stateNorm_mul_self (v : Fin q → ℂ) :
    stateNorm v * stateNorm v = ∑ y, starRingEnd ℂ (v y) * v y := by
  unfold stateNorm
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Finset.sum_nonneg fun y _ => Complex.normSq_nonneg (v y)),
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun y _ => Complex.normSq_eq_conj_mul_self

/-- The state norm is real. -/
theorem star_stateNorm (v : Fin q → ℂ) : starRingEnd ℂ (stateNorm v) = stateNorm v :=
  Complex.conj_ofReal _

/-- The state norm of a nonzero vector is nonzero. -/
theorem stateNorm_ne_zero {v : Fin q → ℂ} (hv : v ≠ 0) : stateNorm v ≠ 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hv
  have hS : 0 < ∑ y, Complex.normSq (v y) :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr hy)
      (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ y))
  unfold stateNorm
  exact_mod_cast (Real.sqrt_pos.mpr hS).ne'

/-- A nonzero vector divided by its norm is a unit vector. -/
theorem sum_star_mul_div_stateNorm {v : Fin q → ℂ} (hv : v ≠ 0) :
    ∑ y, starRingEnd ℂ (v y / stateNorm v) * (v y / stateNorm v) = 1 := by
  have hn := stateNorm_ne_zero hv
  have term : ∀ y, starRingEnd ℂ (v y / stateNorm v) * (v y / stateNorm v) =
      starRingEnd ℂ (v y) * v y / (stateNorm v * stateNorm v) := by
    intro y
    rw [map_div₀, star_stateNorm, div_mul_div_comm]
  rw [Finset.sum_congr rfl fun y _ => term y, ← Finset.sum_div, ← stateNorm_mul_self]
  exact div_self (mul_ne_zero hn hn)

/-- The state norm of an algebraic vector is algebraic. -/
theorem isAlgebraic_stateNorm {v : Fin q → ℂ} (hv : ∀ y, IsAlgebraic ℚ (v y)) :
    IsAlgebraic ℚ (stateNorm v) := by
  refine IsAlgebraic.of_pow two_pos ?_
  rw [sq, stateNorm_mul_self]
  exact SymPlGH.AlgEntries.sum _ _ fun y _ => (SymPlGH.AlgEntries.star (hv y)).mul (hv y)

end SymPlGH.Evaluation.Odd.Typed

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period]

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period

/-- The selected unary of a support pair on a shore. -/
def pairUnary (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) :
    (s : Bool) → SelectedUnary (FramedCyclicPresentation.localPalette D period) s
  | false => pair.left
  | true => pair.right

/-- The complex values of the selected unary of a support pair on a shore. -/
def pairValues (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) (s : Bool) (y : Fin qP) :
    ℂ :=
  frameEmb D ((pairUnary D period pair s).gadget.tensor (fun _ => shoreColour s y))

/-- **The state of current one** on a shore: the selected unary when its grade is `−1`, its mirror (the
conjugate values) when its grade is `1`. -/
def supportState (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) (s : Bool)
    (y : Fin qP) : ℂ :=
  if (pairUnary D period pair s).grade = -1 then pairValues D period pair s y else star (pairValues D period pair s y)

/-- **The seed** on a shore: the state of current one divided by its norm (Lemma 15.17). -/
def supportSeed (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) (s : Bool)
    (y : Fin qP) : ℂ :=
  supportState D period pair s y / stateNorm (supportState D period pair s)

variable (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

/-- The grade of a unary gadget of the support pair is `1` or `-1`. -/
theorem pairUnary_grade (s : Bool) :
    (pairUnary D period pair s).grade = 1 ∨ (pairUnary D period pair s).grade = -1 := by
  rcases pair.original with ⟨_, _, hl, hr, _, _⟩ | ⟨_, _, hr, hl, _, _⟩ <;> cases s
  · exact Or.inl hl
  · exact Or.inr hr
  · exact Or.inr hl
  · exact Or.inl hr

/-- The left port current of the left unary gadget is minus its grade. -/
theorem pairUnary_current_left :
    ((pairUnary D period pair false).gadget.portCurrent 0).1 = -(pairUnary D period pair false).grade := by
  unfold SelectedUnary.grade
  rw [neg_neg, ResidueBoundaryGadget.unaryCurrent_left]

/-- The right port current of the right unary gadget is minus its grade. -/
theorem pairUnary_current_right :
    ((pairUnary D period pair true).gadget.portCurrent 0).2 = -(pairUnary D period pair true).grade := by
  unfold SelectedUnary.grade
  rw [neg_neg, ResidueBoundaryGadget.unaryCurrent_right]

/-- The values of the support pair at a shore are not all zero. -/
theorem exists_pairValues_ne_zero (s : Bool) : ∃ y, pairValues D period pair s y ≠ 0 := by
  obtain ⟨⟨b, hb⟩, live⟩ := (⟨(pairUnary D period pair s).base, (pairUnary D period pair s).live⟩ :
    ∃ b : UnmarkedUnary.Colour qP qP s, (pairUnary D period pair s).gadget.tensor (fun _ => b.val) ≠ 0)
  have key : ∃ y, shoreColour s y = b := by
    rcases b with x | x <;> cases s <;> first | exact ⟨x, rfl⟩ | simp [shoreSide] at hb
  obtain ⟨y, rfl⟩ := key
  exact ⟨y, (map_ne_zero (frameEmb D)).mpr live⟩

/-- The support state at a shore is nonzero. -/
theorem supportState_ne_zero (s : Bool) : supportState D period pair s ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_pairValues_ne_zero D period pair s
  intro h
  have e := congrFun h y
  unfold supportState at e
  split_ifs at e
  · exact hy e
  · exact hy (star_eq_zero.mp e)

/-- The left unary gadget of grade `-1` has left port current `1`. -/
theorem pairUnary_left_of_negOne (h : (pairUnary D period pair false).grade = -1) :
    ((pairUnary D period pair false).gadget.portCurrent 0).1 = 1 := by
  have e := pairUnary_current_left D period pair
  rw [h] at e
  exact e.trans (neg_neg _)

/-- The left unary gadget of grade `1` has left port current `-1`. -/
theorem pairUnary_left_of_one (h : (pairUnary D period pair false).grade = 1) :
    ((pairUnary D period pair false).gadget.portCurrent 0).1 = -1 := by
  have e := pairUnary_current_left D period pair
  rw [h] at e
  exact e

/-- The right unary gadget of grade `-1` has right port current `1`. -/
theorem pairUnary_right_of_negOne (h : (pairUnary D period pair true).grade = -1) :
    ((pairUnary D period pair true).gadget.portCurrent 0).2 = 1 := by
  have e := pairUnary_current_right D period pair
  rw [h] at e
  exact e.trans (neg_neg _)

/-- The right unary gadget of grade `1` has right port current `-1`. -/
theorem pairUnary_right_of_one (h : (pairUnary D period pair true).grade = 1) :
    ((pairUnary D period pair true).gadget.portCurrent 0).2 = -1 := by
  have e := pairUnary_current_right D period pair
  rw [h] at e
  exact e

/-- The left charge current at `1` is `1`. -/
theorem chargeCurrent_left_one : (chargeCurrent Rl period hLo hRo false 1).1 = 1 := by
  simp only [chargeCurrent, map_one]

/-- The left charge current at `-1` is `-1`. -/
theorem chargeCurrent_left_negOne : (chargeCurrent Rl period hLo hRo false (-1)).1 = -1 := by
  simp only [chargeCurrent, map_neg, map_one]

/-- The right charge current at `1` is `1`. -/
theorem chargeCurrent_right_one : (chargeCurrent Rl period hLo hRo true 1).2 = 1 := by
  simp only [chargeCurrent, map_one]

/-- The right charge current at `-1` is `-1`. -/
theorem chargeCurrent_right_negOne : (chargeCurrent Rl period hLo hRo true (-1)).2 = -1 := by
  simp only [chargeCurrent, map_neg, map_one]

/-- At grade `−1` the selected unary is a state on the letter of charge `1`. -/
theorem pairUnary_neutral_one (s : Bool) (h : (pairUnary D period pair s).grade = -1) :
    (Rl).CurrentNeutral s ((pairUnary D period pair s).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo s 1) := by
  cases s
  · change ((pairUnary D period pair false).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo false 1).1 = 0
    rw [Prod.fst_sub, pairUnary_left_of_negOne D period pair h, chargeCurrent_left_one, sub_self]
  · change ((pairUnary D period pair true).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo true 1).2 = 0
    rw [Prod.snd_sub, pairUnary_right_of_negOne D period pair h, chargeCurrent_right_one, sub_self]

/-- At grade `1` the selected unary is a state on the letter of charge `−1`. -/
theorem pairUnary_neutral_negOne (s : Bool) (h : (pairUnary D period pair s).grade = 1) :
    (Rl).CurrentNeutral s ((pairUnary D period pair s).gadget.portCurrent 0 -
      chargeCurrent Rl period hLo hRo s (-1)) := by
  cases s
  · change ((pairUnary D period pair false).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo false (-1)).1 = 0
    rw [Prod.fst_sub, pairUnary_left_of_one D period pair h, chargeCurrent_left_negOne, sub_self]
  · change ((pairUnary D period pair true).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo true (-1)).2 = 0
    rw [Prod.snd_sub, pairUnary_right_of_one D period pair h, chargeCurrent_right_negOne, sub_self]

/-- At grade `1` the mirror of the selected unary is a state on the letter of charge `1`. -/
theorem pairUnary_mirrorNeutral_one (s : Bool) (h : (pairUnary D period pair s).grade = 1) :
    (Rl).CurrentNeutral s (-(pairUnary D period pair s).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo s 1) := by
  cases s
  · change (-(pairUnary D period pair false).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo false 1).1 = 0
    rw [Prod.fst_sub, Prod.fst_neg, pairUnary_left_of_one D period pair h, neg_neg, chargeCurrent_left_one, sub_self]
  · change (-(pairUnary D period pair true).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo true 1).2 = 0
    rw [Prod.snd_sub, Prod.snd_neg, pairUnary_right_of_one D period pair h, neg_neg, chargeCurrent_right_one,
      sub_self]

/-- At grade `−1` the mirror of the selected unary is a state on the letter of charge `−1`. -/
theorem pairUnary_mirrorNeutral_negOne (s : Bool) (h : (pairUnary D period pair s).grade = -1) :
    (Rl).CurrentNeutral s (-(pairUnary D period pair s).gadget.portCurrent 0 -
      chargeCurrent Rl period hLo hRo s (-1)) := by
  cases s
  · change (-(pairUnary D period pair false).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo false (-1)).1 = 0
    rw [Prod.fst_sub, Prod.fst_neg, pairUnary_left_of_negOne D period pair h, chargeCurrent_left_negOne, sub_self]
  · change (-(pairUnary D period pair true).gadget.portCurrent 0 - chargeCurrent Rl period hLo hRo true (-1)).2 = 0
    rw [Prod.snd_sub, Prod.snd_neg, pairUnary_right_of_negOne D period pair h, chargeCurrent_right_negOne, sub_self]

/-- **The state of current one is a palette state** on the letter `l(s, 1)`. -/
theorem supportState_state (Mi : ComplexMirror (FramedCyclicPresentation.localPalette D period) (frameEmb D))
    (s : Bool) :
    IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s 1))
      (Matrix.of fun y _ => supportState D period pair s y) := by
  unfold supportState
  split_ifs with hg
  · exact isPaletteMap_state (pairUnary D period pair s).gadget _ (pairUnary_neutral_one D period pair s hg)
  · have h1 := (pairUnary_grade D period pair s).resolve_right hg
    exact isPaletteMap_mirrorState Mi (pairUnary D period pair s).gadget _
      (pairUnary_mirrorNeutral_one D period pair s h1)

/-- **The conjugate of the state of current one is a palette state** on the letter `l(s, −1)`. -/
theorem supportState_conjState (Mi : ComplexMirror (FramedCyclicPresentation.localPalette D period) (frameEmb D))
    (s : Bool) :
    IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s (-1)))
      (Matrix.of fun y _ => star (supportState D period pair s y)) := by
  unfold supportState
  split_ifs with hg
  · exact isPaletteMap_mirrorState Mi (pairUnary D period pair s).gadget _
      (pairUnary_mirrorNeutral_negOne D period pair s hg)
  · have h1 := (pairUnary_grade D period pair s).resolve_right hg
    refine IsPaletteMap.of_eq (isPaletteMap_state (pairUnary D period pair s).gadget _
      (pairUnary_neutral_negOne D period pair s h1)) ?_
    funext y u
    exact star_star _

/-- The support seed is the support state divided by its norm. -/
theorem supportSeed_eq_smul (s : Bool) :
    (Matrix.of fun y (_ : Unit) => supportSeed D period pair s y) =
      (stateNorm (supportState D period pair s))⁻¹ • Matrix.of fun y (_ : Unit) => supportState D period pair s y := by
  funext y u
  simp only [supportSeed, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The conjugate of the support seed is the inverse of the state norm of the support state times
    the conjugate of the support state. -/
theorem supportSeed_star_eq_smul (s : Bool) :
    (Matrix.of fun y (_ : Unit) => star (supportSeed D period pair s y)) =
      (stateNorm (supportState D period pair s))⁻¹ •
        Matrix.of fun y (_ : Unit) => star (supportState D period pair s y) := by
  funext y u
  simp only [supportSeed, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_div₀]
  rw [show star (stateNorm (supportState D period pair s)) = stateNorm (supportState D period pair s) from
    star_stateNorm _, div_eq_inv_mul]

/-- **The seed is a palette state** on `l(s, 1)` (the hypothesis `hσ` of `chargedCoupon_isPaletteMap`). -/
theorem supportSeed_state (Mi : ComplexMirror (FramedCyclicPresentation.localPalette D period) (frameEmb D))
    (s : Bool) :
    IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s 1))
      (Matrix.of fun y _ => supportSeed D period pair s y) := by
  rw [supportSeed_eq_smul]
  exact (supportState_state D period pair Mi s).smul
    (inv_ne_zero (stateNorm_ne_zero (supportState_ne_zero D period pair s)))

/-- **The conjugate seed is a palette state** on `l(s, −1)` (the hypothesis `hτ` of `chargedCoupon_isPaletteMap`). -/
theorem supportSeed_conjState (Mi : ComplexMirror (FramedCyclicPresentation.localPalette D period) (frameEmb D))
    (s : Bool) :
    IsPaletteMap (frameEmb D) (X := .empty) (Y := .letter (s, chargeCurrent Rl period hLo hRo s (-1)))
      (Matrix.of fun y _ => star (supportSeed D period pair s y)) := by
  rw [supportSeed_star_eq_smul]
  exact (supportState_conjState D period pair Mi s).smul
    (inv_ne_zero (stateNorm_ne_zero (supportState_ne_zero D period pair s)))

/-- **The seed is a unit vector.** -/
theorem supportSeed_norm (s : Bool) :
    ∑ y, starRingEnd ℂ (supportSeed D period pair s y) * supportSeed D period pair s y = 1 :=
  sum_star_mul_div_stateNorm (supportState_ne_zero D period pair s)

/-- The support states are algebraic. -/
theorem supportState_algebraic (s : Bool) (y : Fin qP) : IsAlgebraic ℚ (supportState D period pair s y) := by
  have h : IsAlgebraic ℚ (pairValues D period pair s y) := isAlgebraic_complexEmbedding_record D.presentation.field _
  unfold supportState
  split_ifs
  · exact h
  · exact SymPlGH.AlgEntries.star h

/-- **The seed has algebraic entries.** -/
theorem supportSeed_algebraic (s : Bool) (y : Fin qP) : IsAlgebraic ℚ (supportSeed D period pair s y) := by
  unfold supportSeed
  rw [div_eq_mul_inv]
  exact (supportState_algebraic D period pair s y).mul
    (isAlgebraic_stateNorm (supportState_algebraic D period pair s)).inv

include D period pair in
/-- The number of colours is positive. -/
theorem positive_of_pair : 0 < qP := by
  obtain ⟨y, _⟩ := exists_pairValues_ne_zero D period pair true
  exact y.pos

/-- **Every coupon of the charged datum is a palette map** at a support pair, with the seeds of the pair. -/
theorem chargedCoupon_isPaletteMap_support (C : FramedCyclicPresentation D period)
    {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K) (rootC : ℂ) (root_ne : rootC ≠ 0)
    (c : ChargedCoupon period (recordPresentation D ι)) :
    IsPaletteMap (frameEmb D)
      (X := chargeWord Rl period hLo hRo (inWord period (recordPresentation D ι) (recordPalette D period ι) c))
      (Y := chargeWord Rl period hLo hRo (outWord period (recordPresentation D ι) c))
      ((couponMat period (recordPresentation D ι) (recordPalette D period ι) (recordFields D ι) (recordBlock D)
        rootC⁻¹ (supportSeed D period pair) c).submatrix
          (chargeWordIndex Rl period hLo hRo (outWord period (recordPresentation D ι) c))
          (chargeWordIndex Rl period hLo hRo
            (inWord period (recordPresentation D ι) (recordPalette D period ι) c))) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  exact chargedCoupon_isPaletteMap_of_cyclic D period C (positive_of_pair D period pair) ι rootC root_ne _
    (supportSeed_state D period pair Mi) (supportSeed_conjState D period pair Mi) c

end SymPlGH.Evaluation.Odd.Record
