module

public import SymPlGH.Core.Finite.FiniteGroupCopyDerivativeGramCriterion
public import SymPlGH.Problem.Flat.FlatPowerSums
public import SymPlGH.Problem.ResidueParallelPowerRays

/-!
# Quadraticity from a flat derivative cube

For a unit phase, the sum of the double derivative over its two shifts
has positive total mass. Its mass is a sum of squared autocorrelations
with a positive zero-shift summand. A flat cube therefore has a
saturated entry at every fixed third shift.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Core
open scoped Classical BigOperators ComplexConjugate

noncomputable section

variable {A : Type*} [AddCommGroup A] [Fintype A]

def phaseDerivative (w : A → Circle) (a x : A) : Circle := w (x + a) / w x

omit [Fintype A] in
private theorem secondDerivative_eq_div (w : A → Circle) (a b x : A) :
    groupSecondDerivative w a b x = phaseDerivative w a (x + b) / phaseDerivative w a x := by
  have commute : x + b + a = x + a + b := by abel
  simp only [phaseDerivative,groupSecondDerivative,commute,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

/-- The sum read by a derivative cube at a fixed third shift,
written as the autocorrelation of its first derivative. -/
def derivativeCubeSum (w : A → Circle) (c x : A) : ℂ :=
  ∑ a : A, ∑ b : A, ((groupSecondDerivative (phaseDerivative w c) a b x : Circle) : ℂ)

private theorem derivativeAutocorrelation_sum (w : A → Circle) (a : A) :
    (∑ x : A, ∑ b : A, ((groupSecondDerivative w a b x : Circle) : ℂ)) =
      ((‖∑ x : A, (phaseDerivative w a x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  let δ (x : A) : ℂ := phaseDerivative w a x
  have shifted (x : A) : (∑ b : A, δ (x + b)) = ∑ b : A, δ b := by
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  calc
    _ = ∑ x : A, conj (δ x) * (∑ b : A, δ (x + b)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [secondDerivative_eq_div]
      simp only [δ,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
      exact mul_comm _ _
    _ = conj (∑ x : A, δ x) * (∑ x : A, δ x) := by
      simp only [shifted,Finset.sum_mul,map_sum]
    _ = _ := by rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]

private theorem derivativeCubeSum_ne_zero_some (w : A → Circle) (c : A) :
    ∃ x : A, derivativeCubeSum w c x ≠ 0 := by
  let g := phaseDerivative w c
  let mass (a : A) := ‖∑ x : A, (phaseDerivative g a x : ℂ)‖ ^ 2
  have total : (∑ x : A, derivativeCubeSum w c x) = ((∑ a : A, mass a : ℝ) : ℂ) := by
    unfold derivativeCubeSum
    rw [Finset.sum_comm, Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun a _ => derivativeAutocorrelation_sum g a)
  have massPos : 0 < mass 0 := by
    have count : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [mass,phaseDerivative,add_zero,div_self',Circle.coe_one,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,Complex.norm_natCast]
    exact pow_pos count _
  have positive : 0 < ∑ a : A, mass a := massPos.trans_le
    (Finset.single_le_sum (f := mass) (fun a _ => sq_nonneg _) (Finset.mem_univ (0 : A)))
  by_contra h
  push Not at h
  rw [show (∑ x : A, derivativeCubeSum w c x) = 0 by simp [h]] at total
  exact (ne_of_gt positive) (Complex.ofReal_eq_zero.mp total.symm)

private theorem derivative_at_saturated (w : A → Circle) (c x : A)
    (full : ‖derivativeCubeSum w c x‖ = (Fintype.card A : ℝ) ^ 2) (a b : A) :
    groupSecondDerivative (phaseDerivative w c) a b x = 1 := by
  let entry (p : A × A) : ℂ := ((groupSecondDerivative (phaseDerivative w c) p.1 p.2 x : Circle) : ℂ)
  have saturated : ‖∑ p : A × A, entry p‖ = (Fintype.card (A × A) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.card_prod,Nat.cast_mul,pow_two,derivativeCubeSum,entry] using full
  have equal := eq_of_norm_sum_eq_card entry (fun _ => Circle.norm_coe _) saturated (a,b) (0,0)
  apply Circle.coe_injective
  change entry (a,b) = (1 : ℂ)
  rw [equal]
  simp [entry,groupSecondDerivative]

omit [Fintype A] in
private theorem phaseDerivative_char_of_point (g : A → Circle) (x : A)
    (saturated : ∀ a b, groupSecondDerivative g a b x = 1) :
    ∀ a y, phaseDerivative g a y = phaseDerivative g a x := by
  intro a y
  have same := (div_eq_one.mp ((secondDerivative_eq_div g a (y - x) x).symm.trans
    (saturated a (y - x))))
  have index : x + (y - x) = y := by abel
  rwa [index] at same

/-- The normalized phase in a flat derivative cube is quadratic.
The flatness premise concerns the actual two-shift sum for each
choice of the two visible terminal colours. -/
theorem phase_quadratic_of_derivativeCubeSaturation (w : A → Circle)
    (normalized : w 0 = 1)
    (flat : ∀ c x : A,
      derivativeCubeSum w c x = 0 ∨ ‖derivativeCubeSum w c x‖ = (Fintype.card A : ℝ) ^ 2) :
    (∀ a b c, groupPolar w (a + b) c = groupPolar w a c * groupPolar w b c) ∧
      (∀ a b c, groupPolar w a (b + c) = groupPolar w a b * groupPolar w a c) := by
  apply (groupSecondDerivative_constant_iff_bicharacter w).mp
  intro a c y
  obtain ⟨x,live⟩ := derivativeCubeSum_ne_zero_some w c
  have full := (flat c x).resolve_left live
  have same := phaseDerivative_char_of_point (phaseDerivative w c) x
    (derivative_at_saturated w c x full) a
  calc
    _ = phaseDerivative (phaseDerivative w c) a y := by
      have commute : y + a + c = y + c + a := by abel
      simp only [groupSecondDerivative,phaseDerivative,commute,div_eq_mul_inv,mul_inv_rev,inv_inv]
      group
      simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = phaseDerivative (phaseDerivative w c) a 0 := (same y).trans (same 0).symm
    _ = groupSecondDerivative w c a 0 := (secondDerivative_eq_div w c a 0).symm
    _ = groupPolar w a c := (groupSecondDerivative_zero w normalized c a).trans
      (groupPolar_comm w c a)

/-- Comparing with the diagonal gives the full normalization of an
actual derivative cube. The same statement applies on either shore. -/
theorem derivativeCubeSaturation_of_finite_rays {l r : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {word : Fin 2 → Bool}
    (G : ResidueBoundaryGadget R word) (embed : P.field.K →+* ℂ) (w : A → Circle)
    (pin : A → A → Fin 2 → Fin l ⊕ Fin r) (scale : ℝ) (positive : 0 < scale)
    (read : ∀ c x, ‖embed (G.tensor (pin x (x + c)))‖ = scale * ‖derivativeCubeSum w c x‖)
    (finite : (ResidueBoundaryGadget.rays R word).Finite)
    (powers : ∀ k : ℕ, ∃ H : ResidueBoundaryGadget R word,
      ∀ s, H.tensor s = G.tensor s ^ (k + 1)) :
    ∀ c x : A, derivativeCubeSum w c x = 0 ∨ ‖derivativeCubeSum w c x‖ = (Fintype.card A : ℝ) ^ 2 := by
  have diagonal (x : A) : ‖derivativeCubeSum w 0 x‖ = (Fintype.card A : ℝ) ^ 2 := by
    simp [derivativeCubeSum,phaseDerivative,groupSecondDerivative,pow_two]
  have cardPos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have live (c x : A) (nz : derivativeCubeSum w c x ≠ 0) : G.tensor (pin x (x+c)) ≠ 0 := by
    intro eq
    have h := read c x
    rw [eq,map_zero,norm_zero] at h
    exact (mul_ne_zero positive.ne' (norm_ne_zero_iff.mpr nz)) h.symm
  intro c x
  by_cases eq : derivativeCubeSum w c x = 0
  · exact Or.inl eq
  · have diagonal_live : derivativeCubeSum w 0 x ≠ 0 := by
      intro eq
      have positive : 0 < ‖derivativeCubeSum w 0 x‖ := (diagonal x) ▸ pow_pos cardPos 2
      rw [eq,norm_zero] at positive
      exact (lt_irrefl 0) positive
    have same := G.equal_nonzero_moduli_of_finite_power_rays embed finite powers
      (live c x eq) (live 0 x diagonal_live)
    rw [read,read,diagonal] at same
    exact Or.inr (mul_left_cancel₀ positive.ne' same)

/-- A flat derivative cube on a nonempty support coset supplies the
normalized quadratic phase used by the exact group evaluator. -/
theorem quadraticOnCoset_of_derivativeCubeSaturation {mark : A → ℂ}
    (L : AddSubgroup A) (shift : A) (scalar : mark shift ≠ 0)
    (outside : ∀ x, x - shift ∉ L → mark x = 0)
    (unit : ∀ h : L, ‖mark (shift + h.val) / mark shift‖ = 1)
    (flat : ∀ c x : L,
      derivativeCubeSum (groupCopyCirclePhase unit) c x = 0 ∨
      ‖derivativeCubeSum (groupCopyCirclePhase unit) c x‖ = (Fintype.card L : ℝ) ^ 2) :
    Nonempty (GroupCopyQuadraticOnCoset mark) := by
  let phase (h : L) := mark (shift + h.val) / mark shift
  have atZero : phase 0 = 1 := by simp [phase,scalar]
  have normalized : groupCopyCirclePhase unit 0 = 1 := by
    apply Circle.coe_injective
    exact atZero
  obtain ⟨left,right⟩ := phase_quadratic_of_derivativeCubeSaturation
    (groupCopyCirclePhase unit) normalized flat
  refine ⟨⟨L,shift,mark shift,scalar,phase,⟨atZero,unit,?_,?_⟩,?_,outside⟩⟩
  · intro a b c
    simpa only [groupCopyCirclePhase_polar_coe,Circle.coe_mul] using
      congrArg (fun z : Circle => (z : ℂ)) (left a b c)
  · intro a b c
    simpa only [groupCopyCirclePhase_polar_coe,Circle.coe_mul] using
      congrArg (fun z : Circle => (z : ℂ)) (right a b c)
  · intro h
    exact (mul_div_cancel₀ _ scalar).symm

end
end SymPlGH.TwoSorted
