module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedChart
public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedFactor
public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedGaugeRead
public import SymPlGH.Problem.Odd.OddDerivativeCubeMixedFace
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseWord

/-!
# The prime part of the official tied derivative cube

The original left faces impose the six signed relations in the
selected odd chart. The new centres identify only the retained
colour. The compensated vertex datum separates these parts and
the six private retained colours sum to the support cardinality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis evenCorner)
open scoped Classical BigOperators ComplexConjugate

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- With a supplied prime character chart and separated whole-word
data, the actual tied graph gives the exact odd boundary sum.
The residue hypotheses refer to the original physical word. -/
theorem tensor_map_eq_oddSum_mul_supportCard {A L : Type*} [AddCommGroup A] [Fintype A] [Fintype L]
    (embed : P.field.K →+* ℂ) (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1)
    (mark unit : Axis → ℕ) (markBounds : ∀ a, mark a ≤ D.period.fullPeriod)
    (stamp : ℕ) (positive : (∑ a, mark a) ≡ stamp [MOD D.period.fullPeriod])
    (negative : (∑ a, (D.period.fullPeriod - mark a)) + stamp ≡ 0 [MOD D.period.fullPeriod])
    (pos neg : List (Fin P.rightFields.length))
    (posLaw : (pos.map R.right_grade).sum ≡ ∑ a : Axis, mark a [MOD R.rightOrder])
    (negLaw : (neg.map R.right_grade).sum ≡ ∑ a : Axis, (D.period.fullPeriod-mark a) [MOD R.rightOrder])
    (left : Fin q ≃ AddChar A ℂ × L) (prime : Fin m → A) (leftGauge rightGauge : Fin q → ℂ)
    (leftRoot : ∀ i, leftGauge i ^ D.period.fullPeriod = 1)
    (rightRoot : ∀ j, rightGauge j ^ D.period.fullPeriod = 1)
    (coprime : ∀ a, (Nat.card A).Coprime (unit a))
    (edgeRead : ∀ i j c a, embed (P.block i j ^ DerivativeCube.copiesAt D.period.fullPeriod mark c a) =
      leftGauge i ^ DerivativeCube.copiesAt D.period.fullPeriod mark c a *
      rightGauge j ^ DerivativeCube.copiesAt D.period.fullPeriod mark c a *
      (left i).1 (if evenCorner c then unit a • prime (D.discarded true j) else -(unit a • prime (D.discarded true j))))
    (f : Fin m → ℂ) (g : Fin n → ℂ) (support : Finset (Fin n))
    (live : ∀ x ∈ support, ‖g x‖ = 1) (zero : ∀ x ∉ support, g x = 0)
    (posRead : ∀ j, embed ((pos.map fun i => P.rightFields.get i j).prod) * rightGauge j ^ stamp =
      f (D.discarded true j) * g (D.retained true j))
    (negRead : ∀ j, embed ((neg.map fun i => P.rightFields.get i j).prod) * (rightGauge j ^ stamp)⁻¹ =
      conj (f (D.discarded true j) * g (D.retained true j)))
    (colour : Fin 2 → Fin q) :
    embed ((residueGadget D.period.fullPeriod mark D.tieCount R markBounds D.tieCount_lt.le
      (D.orderDivides false) (D.orderDivides true) pos neg posLaw negLaw).tensor
      (fun i => .inr (colour i))) =
      (((q : ℂ)^2)^5 * ((Fintype.card L : ℂ) * (Fintype.card A : ℂ))^6 *
        terminalGauge rightGauge stamp (colour 0) (colour 1) * (support.card : ℂ)) *
      ∑ a : Corner → Fin m, if a 0 = D.discarded true (colour 0) ∧ a 4 = D.discarded true (colour 1) ∧
        FaceLaw (prime ∘ a) then signedCornerField f a else 0 := by
  let period := D.period.fullPeriod
  let eta := (Fintype.card L : ℂ) * (Fintype.card A : ℂ)
  let terminal := terminalGauge rightGauge stamp (colour 0) (colour 1)
  let current (j : Fin q) : ℂ := f (D.discarded true j) * g (D.retained true j)
  let reduce := prime ∘ D.discarded true
  let oldFaces (y : Corner → Fin q) := ∏ v : Face, DerivativeCube.faceTable P period mark v y
  let weights (y : Corner → Fin q) := ∏ c : Corner, pinnedMarkWeight P.rightFields.get
    (DerivativeCube.cornerMarks pos neg c) (DerivativeCube.pinCorners colour c) (y c)
  let readOdd (a : Corner → Fin m) : Prop :=
    a 0 = D.discarded true (colour 0) ∧ a 4 = D.discarded true (colour 1) ∧ FaceLaw (prime ∘ a)
  let e := (D.powered.onShore true).rowNumber
  have faces (s : Corner → Fin q) : embed (oldFaces s) =
      (∏ c : Corner, rightGauge (s c) ^ (DerivativeCube.plane period mark).val.rightDegree c) *
        (if FaceLaw (reduce ∘ s) then eta^6 else 0) := by
    unfold oldFaces
    rw [map_prod]
    have step := faceTable_map_eq_mixedCharacterIndicator P embed period mark unit markBounds
      left reduce leftGauge rightGauge leftRoot coprime edgeRead
    simp only [step,Finset.prod_mul_distrib,prod_faceGaugeGain_eq_cornerDegrees]
    apply congrArg (_ * ·)
    by_cases law : FaceLaw (reduce ∘ s)
    · have all := (faceDefect_eq_zero_iff_faceLaw _).mpr law
      simp [all,law,eta]
    · have no := (faceDefect_eq_zero_iff_faceLaw _).not.mpr law
      push Not at no
      obtain ⟨v,miss⟩ := no
      rw [ite_eq_right law]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right miss)
  have marks (s : Corner → Fin q) :
      (∏ c : Corner, rightGauge (s c) ^ (DerivativeCube.plane period mark).val.rightDegree c) * embed (weights s) =
        if s 0 = colour 0 ∧ s 4 = colour 1 then terminal * signedCornerField current s else 0 := by
    unfold weights
    rw [map_prod]
    exact gauged_cornerWeights embed period D.period.fullPeriod_pos mark D.tieCount D.tieCount_lt.le
      stamp positive negative rightGauge rightRoot pos neg current posRead negRead s colour
  have terms (s : Corner → Fin q) :
      embed (if TiedCorners (D.retained true ∘ s) then oldFaces s * weights s else 0) =
        (eta^6 * terminal) *
          if readOdd (D.discarded true ∘ s) ∧ D.retained true (s 0) = D.retained true (colour 0) ∧
            D.retained true (s 4) = D.retained true (colour 1) ∧ TiedCorners (D.retained true ∘ s) then
            signedCornerField current s else 0 := by
    have pin (i j : Fin q) : i = j ↔ D.discarded true i = D.discarded true j ∧
        D.retained true i = D.retained true j := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨a,b⟩
        exact e.injective (Prod.ext a b)
    have frame : (readOdd (D.discarded true ∘ s) ∧ D.retained true (s 0) = D.retained true (colour 0) ∧
          D.retained true (s 4) = D.retained true (colour 1) ∧ TiedCorners (D.retained true ∘ s)) ↔
        TiedCorners (D.retained true ∘ s) ∧ FaceLaw (reduce ∘ s) ∧ s 0 = colour 0 ∧ s 4 = colour 1 := by
      simp only [readOdd,Function.comp_apply,pin (s 0) (colour 0),pin (s 4) (colour 1)]
      tauto
    by_cases full : TiedCorners (D.retained true ∘ s) ∧ FaceLaw (reduce ∘ s) ∧ s 0 = colour 0 ∧ s 4 = colour 1
    · rw [ite_eq_left (frame.mpr full),ite_eq_left full.1,map_mul,faces,mul_right_comm,marks,
        ite_eq_left full.2.1,ite_eq_left full.2.2]
      ring
    · rw [ite_eq_right (fun h => full (frame.mp h)),mul_zero]
      by_cases tied : TiedCorners (D.retained true ∘ s)
      · rw [ite_eq_left tied,map_mul,faces,mul_right_comm,marks]
        by_cases law : FaceLaw (reduce ∘ s)
        · have wrong : ¬(s 0 = colour 0 ∧ s 4 = colour 1) := fun pins => full ⟨tied,law,pins⟩
          rw [ite_eq_right wrong,zero_mul]
        · rw [ite_eq_right law,mul_zero]
      · rw [ite_eq_right tied,map_zero]
  have base := congrArg embed (tensor_eq_sum_retainedTies D root mark markBounds pos neg posLaw negLaw colour)
  change _ = ((q : ℂ)^2)^5 * eta^6 * terminal * (support.card : ℂ) *
    ∑ a : Corner → Fin m, if readOdd a then signedCornerField f a else 0
  rw [base,map_mul,map_pow,map_pow,map_natCast,map_sum]
  change ((q : ℂ)^2)^5 * (∑ s : Corner → Fin q,
    embed (if TiedCorners (D.retained true ∘ s) then oldFaces s * weights s else 0)) = _
  simp only [terms,← Finset.mul_sum]
  let convert := (Equiv.refl Corner).arrowCongr e
  have folded : (∑ s : Corner → Fin q, if readOdd (D.discarded true ∘ s) ∧
        D.retained true (s 0) = D.retained true (colour 0) ∧ D.retained true (s 4) = D.retained true (colour 1) ∧
        TiedCorners (D.retained true ∘ s) then signedCornerField current s else 0) =
      (support.card : ℂ) * ∑ a : Corner → Fin m, if readOdd a then signedCornerField f a else 0 := by
    let split (s : Corner → Fin m × Fin n) : ℂ :=
      if readOdd (Prod.fst ∘ s) ∧ (s 0).2 = D.retained true (colour 0) ∧
        (s 4).2 = D.retained true (colour 1) ∧ TiedCorners (Prod.snd ∘ s) then
        signedCornerField (fun p => f p.1 * g p.2) s else 0
    refine (Fintype.sum_equiv convert _ split (fun _ => rfl)).trans ?_
    convert sum_mixedCornerFields_eq_supportCard f g support readOdd
      (D.retained true (colour 0)) (D.retained true (colour 1)) live zero using 1
    · apply Finset.sum_congr rfl
      intro s _
      dsimp only [split]
      split <;> simp_all
    · apply congrArg ((support.card : ℂ) * ·)
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : readOdd a
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h]
  rw [folded]
  ring

end SymPlGH.TwoSorted.DerivativeCube.Tied
