module

public import SymPlGH.Problem.Odd.OddDerivativeCubeMixedConstruction
public import SymPlGH.Problem.Odd.OddDerivativeCubeInactiveFactor

/-!
# The pure prime read of an actual mixed cube

The complementary-power chart makes only the selected prime visible
to the old faces. The five doubled ties constrain the retained colour
but leave the inactive odd coordinates independent.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner)
open scoped Classical BigOperators ComplexConjugate

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- A powered word yields a pure affine read
up to the terminal gauges and a single nonzero constant. -/
theorem exists_pureCube_of_unitTriple {A B L : Type*} [AddCommGroup A] [Fintype A] [Fintype B] [Fintype L]
    {oddPeriod complement : ℕ} (wide : 1 < oddPeriod) (complementPositive : 0 < complement)
    (period : D.period.fullPeriod = complement * oddPeriod)
    (embed : P.field.K →+* ℂ) (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1)
    (roots : ∀ mark : Fin P.rightFields.length, ∀ j : Fin q,
      P.rightFields.get mark j = 0 ∨ P.rightFields.get mark j ^ D.period.fullPeriod = 1)
    (left : Fin q ≃ AddChar A ℂ × L) (chart : Fin m ≃ A × B) (leftGauge rightGauge : Fin q → ℂ)
    (leftRoot : ∀ i, leftGauge i ^ D.period.fullPeriod = 1)
    (rightRoot : ∀ j, rightGauge j ^ D.period.fullPeriod = 1)
    (base : ∀ i j, embed (P.block i j ^ complement) =
      leftGauge i ^ complement * rightGauge j ^ complement * (left i).1 (chart (D.discarded true j)).1)
    (word : List (Fin P.rightFields.length)) (multiplier degree : ℕ)
    (legal : (word.map R.right_grade).sum ≡ degree [MOD R.rightOrder])
    (units : StarCube.Axis → ℕ) (bound : ∀ i, units i < oddPeriod)
    (coprime : ∀ i, (Nat.card A).Coprime (units i))
    (stamp : (∑ i, units i) ≡ multiplier * degree [MOD oddPeriod])
    (f : A → ℂ) (h : B → ℂ) (g : Fin n → ℂ) (retainedSupport : Finset (Fin n))
    (unit : ∀ x ∈ retainedSupport, ‖g x‖ = 1) (zero : ∀ x ∉ retainedSupport, g x = 0)
    (retainedLive : retainedSupport.Nonempty) (inactiveLive : ∑ z, h z ≠ 0)
    (datum : ∀ j, (embed (gradedProductTable P.rightFields word j) * rightGauge j ^ degree) ^
      (complement * multiplier) = (f (chart (D.discarded true j)).1 * h (chart (D.discarded true j)).2) *
        g (D.retained true j)) :
    ∃ (G : ResidueBoundaryGadget R (fun _ : Fin 2 => true)) (scale : ℂ), scale ≠ 0 ∧
      ∀ colour : Fin 2 → Fin q, embed (G.tensor (fun i => .inr (colour i))) =
        scale * terminalGauge rightGauge (complement * multiplier * degree) (colour 0) (colour 1) *
          ∑ v : Corner → A, if v 0 = (chart (D.discarded true (colour 0))).1 ∧
            v 4 = (chart (D.discarded true (colour 1))).1 ∧ FaceLaw v then signedCornerField f v else 0 := by
  obtain ⟨G, read⟩ := exists_mixedCube_of_unitTriple D wide complementPositive period embed root roots
    left (Prod.fst ∘ chart) leftGauge rightGauge leftRoot rightRoot base word multiplier degree legal units bound coprime stamp
    (fun x => f (chart x).1 * h (chart x).2) g retainedSupport unit zero datum
  have existsB : Nonempty B := by
    by_contra missing
    let _ := not_nonempty_iff.mp missing
    exact inactiveLive (Fintype.sum_empty _)
  obtain ⟨b₀⟩ := existsB
  let t := Classical.choose retainedLive
  let colour := (D.powered.onShore true).rowNumber.symm (chart.symm (0, b₀), t)
  have qPos : 0 < q := (Nat.zero_le _).trans_lt colour.isLt
  have leftPos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨(left colour).2⟩
  let scale := ((q : ℂ)^2)^5 * ((Fintype.card L : ℂ) * (Fintype.card A : ℂ))^6 *
    (retainedSupport.card : ℂ) * (‖∑ z, h z‖ : ℂ)^6
  have scaleLive : scale ≠ 0 := by
    have leftNonzero : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr leftPos.ne'
    have primeNonzero : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have retainedNonzero : (retainedSupport.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr retainedLive.card_ne_zero
    have inactiveNonzero : (‖∑ z, h z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr inactiveLive)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr qPos.ne')))
      (pow_ne_zero _ (mul_ne_zero leftNonzero primeNonzero))) retainedNonzero) (pow_ne_zero _ inactiveNonzero)
  refine ⟨G, scale, scaleLive, fun colour => ?_⟩
  rw [read colour]
  have extracted := sum_split_inactive_chart chart f h (D.discarded true (colour 0)) (D.discarded true (colour 1))
  simp only [Function.comp_def] at extracted ⊢
  rw [extracted, inactive_factor_eq_norm_pow]
  dsimp [scale]
  ring

end SymPlGH.TwoSorted.DerivativeCube.Tied
