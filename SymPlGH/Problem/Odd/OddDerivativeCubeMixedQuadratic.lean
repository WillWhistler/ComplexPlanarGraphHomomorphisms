module

public import SymPlGH.Problem.Marked.MarkedBinaryPower
public import SymPlGH.Problem.Odd.OddDerivativeCubePurePrime
public import SymPlGH.Problem.Odd.OddDerivativeCubeQuadratic

/-!
# The selected prime's marked phase is quadratic

For finite raw type, actual positive powers force every live entry
of the derivative cube to have the same modulus. The exact pure
prime read checks that the terminal gauges have modulus one and
uses a fixed inactive and retained colour at both pins.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner)
open scoped Classical BigOperators

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The actual cube certifies the quadratic phase on its nonempty
coset. The bundle lengths act by automorphisms of the character group. -/
theorem quadraticOnCoset_of_oddUnitBundles {A B L : Type*} [AddCommGroup A] [Fintype A] [Fintype B] [Fintype L]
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
        g (D.retained true j))
    (K : AddSubgroup A) (shift : A) (scalar : f shift ≠ 0)
    (off : ∀ x, x - shift ∉ K → f x = 0)
    (phase : ∀ u : K, ‖f (shift + u.val) / f shift‖ = 1)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite) :
    Nonempty (SymPlGH.Core.GroupCopyQuadraticOnCoset f) := by
  obtain ⟨G, scale, scaleLive, read⟩ := exists_pureCube_of_unitTriple D wide complementPositive period
    embed root roots left chart leftGauge rightGauge leftRoot rightRoot base word multiplier degree legal units bound coprime stamp
    f h g retainedSupport unit zero retainedLive inactiveLive datum
  have existsB : Nonempty B := by
    by_contra missing
    let _ := not_nonempty_iff.mp missing
    exact inactiveLive (Fintype.sum_empty _)
  obtain ⟨inactive⟩ := existsB
  obtain ⟨retained, _⟩ := retainedLive
  let e := (D.powered.onShore true).rowNumber
  let fieldColour (x : A) := e.symm (chart.symm (x,inactive),retained)
  have chartRead (x : A) : (chart (D.discarded true (fieldColour x))).1 = x := by
    change (chart (e (e.symm (chart.symm (x,inactive),retained))).1).1 = x
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let pair (x y : K) : Fin 2 → Fin q := ![fieldColour (shift+x.val), fieldColour (shift+y.val)]
  let pins (x y : K) : Fin 2 → Fin q ⊕ Fin q := fun i => .inr (pair x y i)
  refine quadraticOnCoset_of_affineCubeNormRead G embed f K shift scalar off phase pins ‖scale‖
    (norm_pos_iff.mpr scaleLive) (fun x y => ?_) finite (G.exists_tensor_power)
  have at0 : (chart (D.discarded true (pair x y 0))).1 = shift + x.val := chartRead _
  have at1 : (chart (D.discarded true (pair x y 1))).1 = shift + y.val := chartRead _
  have normGauge : ∀ j, ‖rightGauge j‖ = 1 := fun j =>
    Complex.norm_eq_one_of_pow_eq_one (rightRoot j) D.period.fullPeriod_pos.ne'
  change ‖embed (G.tensor (fun i => .inr (pair x y i)))‖ = _
  rw [read, at0, at1, norm_mul, norm_mul,
    norm_terminalGauge rightGauge _ normGauge, mul_one]

end SymPlGH.TwoSorted.DerivativeCube.Tied
