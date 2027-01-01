module

public import SymPlGH.Problem.Odd.OddDerivativeCubeMixedRead
public import SymPlGH.Problem.Odd.OddDerivativeCubeSignedPrime
public import SymPlGH.Problem.Odd.OddDerivativeCubeSignedWords
public import SymPlGH.Problem.Odd.OddDerivativeCubeOddBundles

/-!
# Build the mixed derivative cube from one original placement

The two shore orders are checked in the original palette. The prime
bundle lengths, repeated marks, conjugate words and retained ties
are constructed using the supplied original entry and field charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner Axis)
open scoped Classical ComplexConjugate BigOperators

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- Unit bundle lengths build one actual tied cube on the original
word. The retained directions contribute only their support count. -/
theorem exists_mixedCube_of_unitTriple {A L : Type*} [AddCommGroup A] [Fintype A] [Fintype L]
    {oddPeriod complement : ℕ} (wideOdd : 1 < oddPeriod) (complementPositive : 0 < complement)
    (period : D.period.fullPeriod = complement * oddPeriod)
    (embed : P.field.K →+* ℂ) (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1)
    (roots : ∀ mark : Fin P.rightFields.length, ∀ j : Fin q,
      P.rightFields.get mark j = 0 ∨ P.rightFields.get mark j ^ D.period.fullPeriod = 1)
    (left : Fin q ≃ AddChar A ℂ × L) (selected : Fin m → A) (leftGauge rightGauge : Fin q → ℂ)
    (leftRoot : ∀ i, leftGauge i ^ D.period.fullPeriod = 1)
    (rightRoot : ∀ j, rightGauge j ^ D.period.fullPeriod = 1)
    (base : ∀ i j, embed (P.block i j ^ complement) =
      leftGauge i ^ complement * rightGauge j ^ complement * (left i).1 (selected (D.discarded true j)))
    (word : List (Fin P.rightFields.length)) (multiplier degree : ℕ)
    (legal : (word.map R.right_grade).sum ≡ degree [MOD R.rightOrder])
    (unit : Axis → ℕ) (unitBound : ∀ i, unit i < oddPeriod) (unitCoprime : ∀ i, (Nat.card A).Coprime (unit i))
    (unitTotal : (∑ i, unit i) ≡ multiplier * degree [MOD oddPeriod])
    (f : Fin m → ℂ) (g : Fin n → ℂ) (support : Finset (Fin n))
    (live : ∀ x ∈ support, ‖g x‖ = 1) (zero : ∀ x ∉ support, g x = 0)
    (datum : ∀ j, (embed (gradedProductTable P.rightFields word j) * rightGauge j ^ degree) ^
      (complement * multiplier) = f (D.discarded true j) * g (D.retained true j)) :
    ∃ G : ResidueBoundaryGadget R (fun _ : Fin 2 => true), ∀ colour : Fin 2 → Fin q,
      embed (G.tensor (fun i => .inr (colour i))) =
        (((q : ℂ)^2)^5 * ((Fintype.card L : ℂ) * (Fintype.card A : ℂ))^6 *
          terminalGauge rightGauge (complement * multiplier * degree) (colour 0) (colour 1) * (support.card : ℂ)) *
        ∑ u : Corner → Fin m, if u 0 = D.discarded true (colour 0) ∧ u 4 = D.discarded true (colour 1) ∧
          FaceLaw (selected ∘ u) then signedCornerField f u else 0 := by
  let e := complement * multiplier
  let stamp := e * degree
  let pos := repeatMarkWord word e
  let neg := repeatMarkWord pos (D.period.fullPeriod - 1)
  have wide : 2 ≤ D.period.fullPeriod := by
    rw [period]
    exact wideOdd.trans_le (Nat.le_mul_of_pos_left _ complementPositive)
  let mark (i : Axis) := complement * unit i
  have bound (i : Axis) : mark i ≤ D.period.fullPeriod := by
    rw [period]
    exact Nat.mul_le_mul_left _ (unitBound i).le
  have signedPositive : (∑ i, mark i) ≡ stamp [MOD D.period.fullPeriod] := by
    rw [period]
    simpa only [mark,stamp,e,Nat.mul_assoc,← Finset.mul_sum] using unitTotal.mul_left' complement
  have signedNegative : (∑ i, (D.period.fullPeriod - mark i)) + stamp ≡ 0 [MOD D.period.fullPeriod] := by
    have neutral : (∑ i : Axis, (D.period.fullPeriod - mark i)) + ∑ i, mark i = 3 * D.period.fullPeriod := by
      rw [← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (bound _)]
    exact ((Nat.ModEq.refl (∑ i : Axis, (D.period.fullPeriod - mark i))).add signedPositive.symm).trans (by
      rw [neutral,Nat.modEq_zero_iff_dvd]
      exact dvd_mul_left _ _)
  have leftDiv : R.leftOrder ∣ D.period.fullPeriod := D.orderDivides false
  have rightDiv : R.rightOrder ∣ D.period.fullPeriod := D.orderDivides true
  obtain ⟨posGrade, negGrade, values⟩ := poweredSignedWords_read R embed D.period.fullPeriod wide rightDiv
    roots rightGauge rightRoot word e degree legal
  have posLaw := posGrade.trans ((signedPositive.of_dvd rightDiv).symm)
  have negLaw := Nat.ModEq.add_right_cancel' stamp (negGrade.trans (signedNegative.of_dvd rightDiv).symm)
  let G := residueGadget D.period.fullPeriod mark D.tieCount R bound D.tieCount_lt.le
    leftDiv rightDiv pos neg posLaw negLaw
  have reads := signedBundleRead_of_complementaryPower P embed D.period.fullPeriod complement
    D.period.fullPeriod_pos mark unit bound (fun _ => rfl)
    (fun i => (left i).1) (selected ∘ D.discarded true) leftGauge rightGauge root leftRoot rightRoot base
  refine ⟨G,fun colour => ?_⟩
  exact tensor_map_eq_oddSum_mul_supportCard D embed root mark unit bound stamp signedPositive signedNegative
    pos neg posLaw negLaw left selected leftGauge rightGauge leftRoot rightRoot unitCoprime reads f g support live zero
    (fun j => (by simpa only [gradedProductTable_apply] using (values j).1 :
      _ = (embed (gradedProductTable P.rightFields word j) * rightGauge j ^ degree) ^ e).trans (datum j))
    (fun j => (by simpa only [gradedProductTable_apply] using (values j).2 :
      _ = conj ((embed (gradedProductTable P.rightFields word j) * rightGauge j ^ degree) ^ e)).trans
      (congrArg (starRingEnd ℂ) (datum j))) colour

end SymPlGH.TwoSorted.DerivativeCube.Tied
