module

public import SymPlGH.Paper.Section15BundlesPaidPasses
public import SymPlGH.Paper.Section15BundlesNewCodes
public import SymPlGH.Paper.Section15BundlesFamilyAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassages

/-!
# Section 15.11, Lemma 15.67: the placement of the bundles as the new codes

The bundles of Lemma 15.67(a) are new codes paid at charts (`bundlePaidCodes`): every bundle on the ambient word of its
string at its normalized chart, with its bundled unit and product members up to nonzero (for the product: real)
factors, the passages of the bundles through one another and of the coarse label wires through them members, and
their passages through the letters of charge `±1`: through the left letters by `R̲_{X,V}` and `R̲_{X,Vᵛ}`, through the
right letters along the source turns. With the source identification at the kept grade one (`bundleSource`) this is
the placement of the new codes (`bundlePlacement`) on their doubled words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure Word
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobCodeFamily FrobMixedCrossing)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

/-- The current of the leg of a kept grade is the left base current of the grade. -/
theorem legCurrent_keptLeg (m : Charged.KeptGrade period) :
    (shoreKindCharts M).legCurrent (keptLeg m) = baseCurrent D period false m.1 := by
  cases hk : keptLeg m
  · rw [keptLeg_false hk]
    rfl
  · rw [keptLeg_true hk]
    rfl

/-- **The typed letter of a left letter of charge `±1`** is the left letter of the current of the leg of its grade. -/
theorem chargeLetter_left (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (hs : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    chargeLetter (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) a =
      (false, (shoreKindCharts M).legCurrent
        (keptLeg ⟨(Charged.letterEquiv period (Charged.chargeOf period a)).2.val, Charged.isKeptGrade_val period ha⟩)) := by
  rw [chargeLetter_eq_letterEquiv, legCurrent_keptLeg, hs]
  refine Prod.ext rfl ?_
  show (ZMod.castHom (localPalette_leftOrder_dvd D period) _ (Charged.letterEquiv period (Charged.chargeOf period a)).2,
    (0 : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)) =
    ((((Charged.letterEquiv period (Charged.chargeOf period a)).2.val : ℕ) :
      ZMod (FramedCyclicPresentation.localPalette D period).leftOrder), 0)
  rw [natCast_val_eq_castHom (localPalette_leftOrder_dvd D period)]

/-- **The typed letter of a right letter of charge `±1`** is the right letter of the right base current of its
grade. -/
theorem chargeLetter_right (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (hs : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) :
    chargeLetter (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) a =
      (true, baseCurrent D period true (Charged.grade period (Charged.letterEquiv period (Charged.chargeOf period a)).2)) := by
  rw [chargeLetter_eq_letterEquiv, hs]
  refine Prod.ext rfl ?_
  show ((0 : ZMod (FramedCyclicPresentation.localPalette D period).leftOrder),
    ZMod.castHom (localPalette_rightOrder_dvd D period) _ (Charged.letterEquiv period (Charged.chargeOf period a)).2) =
    (0, -((((-(Charged.letterEquiv period (Charged.chargeOf period a)).2).val : ℕ) :
      ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)))
  rw [natCast_val_eq_castHom (localPalette_rightOrder_dvd D period), map_neg, neg_neg]

/-- The right base current of the grade `1` is `(0, −1)`. -/
theorem baseCurrent_true_one : baseCurrent D period true 1 = -fieldUp (D := D) (period := period) := by
  show ((0 : ZMod _), -(((1 : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder))) = -(0, 1)
  simp

/-- The right base current of the grade `N − 1` is `(0, 1)`. -/
theorem baseCurrent_true_pred : baseCurrent D period true (period - 1) = fieldUp (D := D) (period := period) := by
  show ((0 : ZMod _), -(((period - 1 : ℕ) : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)) =
    (0, 1)
  have h1 : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  have h0 : ((period : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder) = 0 := by
    rw [natCast_eq_castHom_natCast (localPalette_rightOrder_dvd D period), ZMod.natCast_self, map_zero]
  rw [Nat.cast_sub h1, h0]
  simp

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (lxfer : LocalToFine D period M.X hl hr) (hper : 2 < period)

/-- The square of the Hadamard class scale is a value of the field. -/
theorem scale_sq_field : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
    hadamardClassScale (Fin q) * hadamardClassScale (Fin q) :=
  ⟨(q : D.presentation.field.K)⁻¹, by rw [hadamardClassScale_mul_self, map_inv₀, map_natCast, Fintype.card_fin]⟩

theorem scale_ne (hq : 0 < q) : hadamardClassScale (Fin q) ≠ 0 := by
  intro h
  have e := hadamardClassScale_mul_self (D := Fin q)
  rw [h, zero_mul, Fintype.card_fin] at e
  exact (inv_ne_zero (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0)) e.symm

/-- **The half-passage of a bundle through a letter of charge `±1` is a member** at the normalized chart of the bundle
and the pin chart of the letter: through the left letters by `R̲_{X,V}` and `R̲_{X,Vᵛ}`, through the right letters
carried along the source turns. -/
theorem bundle_passMem (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (t : PartCIndex) :
    (chargedSel period (bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper).passV'
        (bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper).passW' (Charged.chargeOf period a)).pass t ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word)))
        (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a))
        (shores (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word))))
      (Fin.append (currents (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word)))
        (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a))
        (currents (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word))))
      (orderedProductChart (bundleChartA M (partCFamily M xfer roots conj keep positive d hpc t).B)
        (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a))
        (bundleChartA M (partCFamily M xfer roots conj keep positive d hpc t).B)) := by
  set W := partCFamily M xfer roots conj keep positive d hpc
  set N := bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper
  unfold chargedSel
  cases hs : (Charged.letterEquiv period (Charged.chargeOf period a)).1
  · -- a left letter: the passage through the leg of its grade
    simp only [Bool.false_eq_true, ↓reduceIte]
    set m : Charged.KeptGrade period :=
      ⟨(Charged.letterEquiv period (Charged.chargeOf period a)).2.val, Charged.isKeptGrade_val period ha⟩
    rw [show N.passW' m.1 = N.passW m from N.passW'_kept m]
    have hL := chargeLetter_left M a ha hs
    have key : ∀ L : Letter (FramedCyclicPresentation.localPalette D period),
        L = (false, (shoreKindCharts M).legCurrent (keptLeg m)) →
        (N.passW m).pass t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (bundleAmb M (wordLen (W t).B.X.word))) (shores (.letter L)))
          (Fin.append (shores (.letter L)) (shores (bundleAmb M (wordLen (W t).B.X.word))))
          (Fin.append (currents (bundleAmb M (wordLen (W t).B.X.word))) (currents (.letter L)))
          (Fin.append (currents (.letter L)) (currents (bundleAmb M (wordLen (W t).B.X.word))))
          (orderedProductChart (bundleChartA M (W t).B) (wordPinChart (.letter L)))
          (orderedProductChart (wordPinChart (.letter L)) (bundleChartA M (W t).B)) := by
      rintro L rfl
      exact bundleLegOne_mem M (W t).B lxfer (keptLeg m)
    exact key _ hL
  · -- a right letter: the passage through the leg carried along the source turn
    simp only [↓reduceIte]
    set m : Charged.KeptGrade period :=
      ⟨Charged.grade period (Charged.letterEquiv period (Charged.chargeOf period a)).2, Charged.isKeptGrade_grade period ha⟩
    rw [show N.passV' m.1 = N.passV m from N.passV'_kept m]
    have hL := chargeLetter_right (D := D) a ha hs
    have hX := bundleLegOne_mem M (W t).B lxfer (keptLeg m)
    have key : ∀ (L : Letter (FramedCyclicPresentation.localPalette D period))
        (X : Matrix (Fin q × (W t).B.L) ((W t).B.L × Fin q) ℂ),
        X ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (bundleAmb M (wordLen (W t).B.X.word))) (shores (.letter L)))
          (Fin.append (shores (.letter L)) (shores (bundleAmb M (wordLen (W t).B.X.word))))
          (Fin.append (currents (bundleAmb M (wordLen (W t).B.X.word))) (currents (.letter L)))
          (Fin.append (currents (.letter L)) (currents (bundleAmb M (wordLen (W t).B.X.word))))
          (orderedProductChart (bundleChartA M (W t).B) (wordPinChart (.letter L)))
          (orderedProductChart (wordPinChart (.letter L)) (bundleChartA M (W t).B)) →
        L = chargeLetter (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
          (localPalette_rightOrder_dvd D period) a →
        X ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (bundleAmb M (wordLen (W t).B.X.word))) (shores (chargedLetterWord D period a)))
          (Fin.append (shores (chargedLetterWord D period a)) (shores (bundleAmb M (wordLen (W t).B.X.word))))
          (Fin.append (currents (bundleAmb M (wordLen (W t).B.X.word))) (currents (chargedLetterWord D period a)))
          (Fin.append (currents (chargedLetterWord D period a)) (currents (bundleAmb M (wordLen (W t).B.X.word))))
          (orderedProductChart (bundleChartA M (W t).B) (wordPinChart (chargedLetterWord D period a)))
          (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (bundleChartA M (W t).B)) := by
      rintro L X hXm rfl
      exact hXm
    show (bundlePassV M lxfer W m).pass t ∈ _
    rw [bundlePassV_pass]
    have hg : (m.1 : ℕ) = Charged.grade period (Charged.letterEquiv period (Charged.chargeOf period a)).2 := rfl
    cases hk : keptLeg m
    · rw [hk] at hX
      have hm : m.1 = period - 1 := keptLeg_false hk
      refine key _ _ ?_ (hL.trans (by rw [← hg, hm, baseCurrent_true_pred])).symm
      exact transport_mem C conj keep (bundleChartA_iso M (W t).B) (bundleChartA_wire M (W t).B)
        (turnBar_mem (D := D) (period := period) conj keep C) hX (scale_ne positive)
        hadamardClassScale_adjoint scale_sq_field
    · rw [hk] at hX
      have hm : m.1 = 1 := keptLeg_true hk
      refine key _ _ ?_ (hL.trans (by rw [← hg, hm, baseCurrent_true_one])).symm
      exact transport_mem C conj keep (bundleChartA_iso M (W t).B) (bundleChartA_wire M (W t).B)
        (sourceTurnV_mem (D := D) (period := period)) hX (scale_ne positive)
        hadamardClassScale_adjoint scale_sq_field

/-- **The bundles of Lemma 15.67(a) as new codes paid at charts** (Lemmas 15.57, 15.58 and 15.67): every bundle on the
ambient word of its string at its normalized chart. -/
def bundlePaidCodes : (bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper).PaidCodes where
  word t := bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc t).B.X.word)
  A t := bundleChartA M (partCFamily M xfer roots conj keep positive d hpc t).B
  iso t := bundleChartA_iso M _
  typed t := bundleChartA_typed M _
  algebraic t := bundleChartA_algebraic M _ (partC_real_algebraic M xfer roots conj keep positive d t)
  wire t := bundleChartA_wire M _
  P_one _ := rfl
  unitPaid t := bundleUnit_paid M (partCFamily M xfer roots conj keep positive d hpc t) lxfer
  mulPaid t := by
    obtain ⟨c, hc, hcr, hcm⟩ := partC_mul_F0_real M xfer roots conj keep positive d (hpc := hpc) t
    exact bundleMul_paid M (partCFamily M xfer roots conj keep positive d hpc t) hc hcr hcm
  crossMem s t := bundleCross_mem M (partCFamily M xfer roots conj keep positive d hpc s).B
    (partCFamily M xfer roots conj keep positive d hpc t).B lxfer
  passMem a ha t := bundle_passMem M xfer roots conj keep positive d hpc lxfer hper a ha t
  mixMem s t := bundleMix_mem M (partCFamily M xfer roots conj keep positive d hpc t).B s

/-- **The source identification of the bundles** (Lemma 15.67, for Lemma 15.17): at the kept grade one the core `H`
carries the passage of a bundle through the right carrier to its passage through the leg `V`. -/
theorem bundleSource :
    FrobCodeFamily.Carrier.Hom ((bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper).passV' 1)
      ((bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper).passW' 1) (core D.presentation) := by
  set W := partCFamily M xfer roots conj keep positive d hpc
  set N := bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper
  have h1 : Charged.IsKeptGrade period 1 := Or.inl (Nat.mod_eq_of_lt (by omega)).symm
  set m : Charged.KeptGrade period := ⟨1, h1⟩
  rw [show N.passV' 1 = N.passV m from N.passV'_kept m, show N.passW' 1 = N.passW m from N.passW'_kept m]
  intro t a b
  have hk : keptLeg m = true := by
    unfold keptLeg
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    show ¬ (1 = period - 1)
    omega
  have hs := bundlePassV_slide M lxfer W m t a b
  rw [hk] at hs
  show passageBlock ((bundleLegOne M lxfer W (keptLeg m)).pass t) a b * core D.presentation =
    core D.presentation * passageBlock ((bundlePassV M lxfer W m).pass t) a b
  rw [hk]
  have hc := scale_ne positive
  have hs' : hadamardClassScale (Fin q) • (passageBlock ((bundleLegOne M lxfer W true).pass t) a b *
      core D.presentation) = hadamardClassScale (Fin q) • (core D.presentation *
        passageBlock ((bundlePassV M lxfer W m).pass t) a b) := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul]
    exact hs
  exact smul_right_injective _ hc hs'

/-- **The placement of the bundles of Lemma 15.67(a) as the new codes of the verification component** (Lemmas 15.67,
15.17 and 13.19): the bundles placed by ranges on their doubled words, the identities of their ranges, the passages of
the coarse label wires through them, and the source identification. -/
def bundlePlacement : (bundleNewCodes M xfer roots conj keep positive d hpc lxfer hper).Placement :=
  (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).placement C conj keep positive xfer
    (bundleSource M xfer roots conj keep positive d hpc lxfer hper)

end SymPlGH.Paper.Section15Steps
