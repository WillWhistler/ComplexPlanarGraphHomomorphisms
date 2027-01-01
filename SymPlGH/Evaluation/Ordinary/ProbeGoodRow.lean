module

public import SymPlGH.Evaluation.Ordinary.ProbeCommuteAll

/-!
# The two-control test from one good row

See Section 17. The closed two-control operator
`B = Σ_(x,y) M_y(x) T M_y(x) T* M_y(x)` is the scalar `q` on the probe as soon as one row `y₀` is
good, that is `M_(y₀)(x) T M_(y₀)(x) T* M_(y₀)(x) P = M_(y₀)(x) P` for every `x`
(`TwoControl.B_mul_P_of_good`), and then `T` commutes with every block on the probe
(`TwoControl.transport_commutes_blocks_of_good`). A row is good when `T` acts on each of its blocks
by a scalar, from either side: `T M_(y₀)(x) P = λ M_(y₀)(x) P` (`TwoControl.good_of_left`) or
`M_(y₀)(x) T P = λ M_(y₀)(x) P` (`TwoControl.good_of_right`). The row identity of a field is
one source of such rows (`TwoControl.term_good`); for a state of the pair the transparency of a
second state gives others (`ProbeOddRows`).
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary

open Matrix

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace TwoControl

variable {X : Type} [Fintype X] [DecidableEq X] (C : TwoControl (ι := ι) (X := X))
/-- `M P = P M P`. -/
theorem MP_eq (y x : X) : C.M y x * C.P = C.P * (C.M y x * C.P) := by
  have h : C.P * (C.M y x * C.P) = C.M y x * C.P := by
    rw [← Matrix.mul_assoc, ← C.M_P, Matrix.mul_assoc, C.P_idem]
  exact h.symm

/-- **A block on which `T` acts by a scalar from the left is good.** -/
theorem good_of_left {y x : X} {lam : ℂ} (h : C.T * (C.M y x * C.P) = lam • (C.M y x * C.P)) :
    C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P = C.M y x * C.P := by
  have hiso : C.Tᴴ * (C.T * (C.M y x * C.P)) = C.M y x * C.P := by
    calc C.Tᴴ * (C.T * (C.M y x * C.P)) = C.Tᴴ * (C.T * (C.P * (C.M y x * C.P))) := by
          rw [← C.MP_eq]
      _ = C.Tᴴ * C.T * C.P * (C.M y x * C.P) := by simp only [Matrix.mul_assoc]
      _ = C.M y x * C.P := by rw [C.iso, ← C.MP_eq]
  have e : C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P =
      C.M y x * (C.T * (C.M y x * (C.Tᴴ * (C.M y x * C.P)))) := by
    simp only [Matrix.mul_assoc]
  by_cases hl : lam = 0
  · have h0 : C.M y x * C.P = 0 := by
      rw [← hiso, h, hl, zero_smul, Matrix.mul_zero]
    rw [e, h0]
    simp
  · have hs : C.Tᴴ * (C.M y x * C.P) = lam⁻¹ • (C.M y x * C.P) := by
      have := hiso
      rw [h, Matrix.mul_smul] at this
      calc C.Tᴴ * (C.M y x * C.P) = lam⁻¹ • (lam • (C.Tᴴ * (C.M y x * C.P))) := by
            rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
        _ = lam⁻¹ • (C.M y x * C.P) := by rw [this]
    have hMM : C.M y x * (C.M y x * C.P) = C.M y x * C.P := by
      rw [← Matrix.mul_assoc, C.M_idem]
    calc C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P
        = C.M y x * (C.T * (C.M y x * (C.Tᴴ * (C.M y x * C.P)))) := e
      _ = lam⁻¹ • (C.M y x * (C.T * (C.M y x * C.P))) := by
          rw [hs, Matrix.mul_smul, hMM, Matrix.mul_smul, Matrix.mul_smul]
      _ = C.M y x * C.P := by
          rw [h, Matrix.mul_smul, hMM, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- **A block on which `T` acts by a scalar from the right is good.** -/
theorem good_of_right {y x : X} {lam : ℂ} (h : C.M y x * (C.T * C.P) = lam • (C.M y x * C.P)) :
    C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P = C.M y x * C.P := by
  have F1 : C.T * C.P = C.P * (C.T * C.P) := C.pres_t
  have F2 : C.Tᴴ * C.P = C.P * (C.Tᴴ * C.P) := C.pres_ts
  have F3 : C.T * (C.Tᴴ * C.P) = C.P := by rw [← Matrix.mul_assoc, C.coiso]
  obtain ⟨h1, -⟩ := good_row_core (C.M y x) C.P C.T lam F1 F2 F3 (C.M_P y x) C.P_idem
    (C.M_idem y x) C.P_herm (C.M_herm y x) h
  have h1' : C.T * (C.M y x * C.P) = lam • (C.M y x * C.P) := by rw [h1, h]
  exact C.good_of_left h1'


/-- **The closed operator is the scalar `q` on the probe** when `B/q` is idempotent (FT1) and some
row is good. -/
theorem B_mul_P_of_good (y₀ : X)
    (hgood : ∀ x, C.M y₀ x * C.T * C.M y₀ x * C.Tᴴ * C.M y₀ x * C.P = C.M y₀ x * C.P)
    (hB : C.B * C.B = (Fintype.card X : ℂ) • C.B) :
    C.B * C.P = (Fintype.card X : ℂ) • C.P := by
  have hq : (Fintype.card X : ℂ) ≠ 0 := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨y₀⟩
    exact_mod_cast this.ne'
  set q : ℂ := ((Fintype.card X : ℕ) : ℂ) with hqdef
  set R := C.P - q⁻¹ • (C.B * C.P) with hR
  have hBR : C.B * R = 0 := by
    have e : C.B * (q⁻¹ • (C.B * C.P)) = C.B * C.P := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hB, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hq, one_smul]
    rw [hR, Matrix.mul_sub, e, sub_self]
  have hPR : C.P * R = R := by
    rw [hR, Matrix.mul_sub, C.P_idem, Matrix.mul_smul, ← Matrix.mul_assoc, C.P_B,
      Matrix.mul_assoc, C.P_idem]
  have hsum : ∑ p : X × X, (Rᴴ * (C.M p.1 p.2 * C.T * C.M p.1 p.2)) *
      (Rᴴ * (C.M p.1 p.2 * C.T * C.M p.1 p.2))ᴴ = 0 := by
    have h0 : Rᴴ * C.B * R = 0 := by rw [Matrix.mul_assoc, hBR, Matrix.mul_zero]
    rw [← h0, Fintype.sum_prod_type]
    unfold B
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [C.term_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hY : ∀ y x, C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * R = 0 := by
    intro y x
    have h := eq_zero_of_sum_mul_conjTranspose _ hsum (y, x)
    have h2 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h2
    rw [C.term_eq, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hR0 : R = 0 := by
    calc R = ∑ x, C.M y₀ x * R := by rw [← Matrix.sum_mul, C.row_sum, Matrix.one_mul]
      _ = ∑ x, C.M y₀ x * C.T * C.M y₀ x * C.Tᴴ * C.M y₀ x * R := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hPR, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ C.P, hgood x]
      _ = 0 := Finset.sum_eq_zero fun x _ => hY y₀ x
  have h := sub_eq_zero.mp hR0
  calc C.B * C.P = q • (q⁻¹ • (C.B * C.P)) := by rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
    _ = q • C.P := by rw [← h]

/-- **The two-control test from one good row** (Lemma 17.8): if some row is good and
`B/q` is idempotent, `T` commutes with every block on the range of the probe. -/
theorem transport_commutes_blocks_of_good (y₀ : X)
    (hgood : ∀ x, C.M y₀ x * C.T * C.M y₀ x * C.Tᴴ * C.M y₀ x * C.P = C.M y₀ x * C.P)
    (hB : C.B * C.B = (Fintype.card X : ℂ) • C.B) (y x : X) :
    C.T * (C.M y x * C.P) = C.M y x * (C.T * C.P) := by
  have hBP := C.B_mul_P_of_good y₀ hgood hB
  let Z : X × X → Matrix ι ι ℂ := fun p => C.M p.1 p.2 * C.P * (C.P - C.Q p.1 p.2)
  have hZZ : ∀ p : X × X, Z p * (Z p)ᴴ =
      C.M p.1 p.2 * C.P - C.M p.1 p.2 * C.T * C.M p.1 p.2 * C.Tᴴ * C.M p.1 p.2 * C.P := by
    intro p
    obtain ⟨y, x⟩ := p
    have hPQh : (C.P - C.Q y x)ᴴ = C.P - C.Q y x := by
      rw [Matrix.conjTranspose_sub, C.P_herm, C.Q_herm]
    have hPQ2 : (C.P - C.Q y x) * (C.P - C.Q y x) = C.P - C.Q y x := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, C.P_idem, C.P_Q, C.Q_P, C.Q_idem]
      abel
    have hMPP : C.M y x * C.P * C.P = C.M y x * C.P := by rw [Matrix.mul_assoc, C.P_idem]
    have hMPMP : C.M y x * C.P * (C.M y x * C.P) = C.M y x * C.P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.P, ← C.M_P, Matrix.mul_assoc, C.P_idem,
        ← Matrix.mul_assoc, C.M_idem]
    simp only [Z]
    rw [Matrix.conjTranspose_mul, hPQh, C.MP_herm, C.term_P]
    calc C.M y x * C.P * (C.P - C.Q y x) * ((C.P - C.Q y x) * (C.M y x * C.P))
        = C.M y x * C.P * ((C.P - C.Q y x) * (C.P - C.Q y x)) * (C.M y x * C.P) := by
          simp only [Matrix.mul_assoc]
      _ = C.M y x * C.P * C.P * (C.M y x * C.P) - C.M y x * C.P * C.Q y x * (C.M y x * C.P) := by
          rw [hPQ2, Matrix.mul_sub, Matrix.sub_mul]
      _ = C.M y x * C.P - C.M y x * C.P * C.Q y x * (C.M y x * C.P) := by rw [hMPP, hMPMP]
  have hsumZ : ∑ p : X × X, Z p * (Z p)ᴴ = 0 := by
    simp only [hZZ]
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have e1 : ∑ y, ∑ x, C.M y x * C.P = (Fintype.card X : ℂ) • C.P := by
      simp only [← Finset.sum_mul, C.sum_M, Matrix.smul_mul, Matrix.one_mul]
    have e2 : ∑ y, ∑ x, C.M y x * C.T * C.M y x * C.Tᴴ * C.M y x * C.P = C.B * C.P := by
      unfold B
      simp only [Finset.sum_mul]
    rw [e1, e2, hBP, sub_self]
  have hZ0 : ∀ y x, C.M y x * C.P = C.Q y x * (C.M y x * C.P) := by
    intro y x
    have h := eq_zero_of_sum_mul_conjTranspose Z hsumZ (y, x)
    simp only [Z] at h
    have h1 : C.M y x * C.P = C.M y x * C.P * C.Q y x := by
      rw [Matrix.mul_sub, sub_eq_zero, Matrix.mul_assoc, C.P_idem] at h
      exact h
    have h2 := congrArg Matrix.conjTranspose h1
    rw [C.MP_herm, Matrix.conjTranspose_mul, C.Q_herm, C.MP_herm] at h2
    exact h2
  let W : X → Matrix ι ι ℂ := fun x => C.Q y x - C.M y x * C.P
  have hWW : ∀ x, W x * (W x)ᴴ = W x := by
    intro x
    have h1 := hZ0 y x
    have h2 : C.M y x * C.P * C.Q y x = C.M y x * C.P := by
      have := congrArg Matrix.conjTranspose h1
      rw [C.MP_herm, Matrix.conjTranspose_mul, C.MP_herm, C.Q_herm] at this
      exact this.symm
    have hMPMP : C.M y x * C.P * (C.M y x * C.P) = C.M y x * C.P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.P, ← C.M_P, Matrix.mul_assoc, C.P_idem,
        ← Matrix.mul_assoc, C.M_idem]
    simp only [W]
    rw [Matrix.conjTranspose_sub, C.Q_herm, C.MP_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, C.Q_idem, ← h1, h2, hMPMP]
    abel
  have hsumW : ∑ x, W x * (W x)ᴴ = 0 := by
    simp only [hWW, W, Finset.sum_sub_distrib]
    have e1 : ∑ x, C.Q y x = C.P := by
      unfold Q
      simp only [← Finset.mul_sum, ← Finset.sum_mul, C.row_sum, Matrix.one_mul]
      rw [← Matrix.mul_assoc, C.coiso]
    rw [e1, ← Finset.sum_mul, C.row_sum, Matrix.one_mul, sub_self]
  have hQ : C.Q y x = C.M y x * C.P := by
    have h := eq_zero_of_sum_mul_conjTranspose W hsumW x
    exact sub_eq_zero.mp h
  have hiso : C.Tᴴ * (C.T * C.P) = C.P := by rw [← Matrix.mul_assoc, C.iso]
  have hTP : C.T * C.P = C.P * (C.T * C.P) := C.pres_t
  calc C.T * (C.M y x * C.P) = C.T * (C.M y x * (C.Tᴴ * (C.T * C.P))) := by rw [hiso]
    _ = C.T * (C.M y x * (C.Tᴴ * (C.P * (C.T * C.P)))) := by rw [← hTP]
    _ = C.Q y x * (C.T * C.P) := by unfold Q; simp only [Matrix.mul_assoc]
    _ = C.M y x * (C.P * (C.T * C.P)) := by rw [hQ, Matrix.mul_assoc]
    _ = C.M y x * (C.T * C.P) := by rw [← hTP]

end TwoControl

end SymPlGH.Evaluation.Ordinary
