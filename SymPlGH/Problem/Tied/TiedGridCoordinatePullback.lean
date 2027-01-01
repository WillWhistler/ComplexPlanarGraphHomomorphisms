module

public import SymPlGH.Problem.StrictGramLaurentChart
public import SymPlGH.Problem.StrictIsingCoordinateChange
public import SymPlGH.Problem.GridMomentTieWeights

/-!
# Reading frame ties in the physical grid coordinates

A positive strict modulus probe fixes its own cube parameters
by entries between adjacent sites. A second tied tensor chart
therefore differs by a permutation and a fixed translation.
Pulling the ties back by the permutation keeps all entries
of any tied label, including the one-tie tests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube tensor tensor_pos tensor_diag W W_pos unitBit)
open scoped Classical BigOperators Matrix

variable {d e : ℕ} {G : Type}

set_option backward.isDefEq.respectTransparency false in
/-- The modulus probe identifies the second coordinate chart even
when its initial two-entry factors have complex coefficients. -/
theorem exists_signedCoordinates_of_tiedGridProbe
    (Pr : Matrix (Cube d) (Cube d) ℂ) (σ : Cube d ≃ Cube e)
    (scale : ℝ) (scalePositive : 0 < scale)
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (probeRead : ∀ s t, Pr s t = (scale * tensor ρ s t : ℝ))
    (group : Fin e → G) (a b : G → ℂ)
    (tiedRead : ∀ s t, Pr s t = ∏ j, if σ s j = σ t j then a (group j) else b (group j)) :
    ∃ p : Fin d ≃ Fin e, ∀ x : Cube d,
      σ x = PlanarHom.Boolean.xor (σ (fun _ => false)) (fun j => x (p.symm j)) := by
  let zero : Cube d := fun _ => false
  have diagonal : (∏ j, a (group j)) = (scale : ℂ) := by
    calc
      _ = Pr zero zero := by rw [tiedRead]; simp
      _ = _ := by rw [probeRead,tensor_diag,mul_one]
  have live (j : Fin e) : a (group j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (diagonal.trans_ne (Complex.ofReal_ne_zero.mpr scalePositive.ne'))
      j (Finset.mem_univ j)
  let ratio (j : Fin e) := b (group j) / a (group j)
  have normalized (s t : Cube d) :
      cubeCoordinateProduct ratio (σ s) (σ t) = (tensor ρ s t : ℂ) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr scalePositive.ne')
    calc
      _ = ∏ j, a (group j) * (if σ s j = σ t j then 1 else ratio j) := by
        rw [← diagonal, cubeCoordinateProduct,Finset.prod_mul_distrib]
      _ = Pr s t := by
        rw [tiedRead]
        apply Finset.prod_congr rfl
        intro j _
        by_cases eq : σ s j = σ t j
        · simp [eq]
        · simp only [ite_eq_right eq,ratio]
          rw [← mul_div_assoc]
          exact mul_div_cancel_left₀ _ (live j)
      _ = _ := by rw [probeRead,Complex.ofReal_mul]
  let o : Cube d := σ.symm (fun _ => false)
  let u (j : Fin e) : Cube d := σ.symm (unitBit j)
  let R (j : Fin e) := tensor ρ o (u j)
  have ratioRead (j : Fin e) : ratio j = (R j : ℂ) := by
    have h := normalized o (u j)
    simpa only [o,u,Equiv.apply_symm_apply,cubeProduct_unitBit] using h
  have strictR (j : Fin e) : 0 < R j ∧ R j < 1 := by
    refine ⟨tensor_pos (fun k => (strict k).1) _ _,?_⟩
    have different : o ≠ u j := by
      intro eq
      have bit := congrFun (σ.symm.injective eq) j
      simp [unitBit] at bit
    have off := mt (strictTensor_eq_one_iff ρ strict o (u j)).mp different
    have weak : R j ≤ 1 := by
      unfold R tensor
      convert Finset.prod_le_prod₀ (g := fun _ : Fin d => (1 : ℝ))
        (fun i _ => (W_pos (strict i).1 (o i) (u j i)).le) (fun i _ => ?_) using 1
      · simp
      · by_cases eq : o i = u j i <;> simp [W,eq,(strict i).2.le]
    exact lt_of_le_of_ne weak off
  have tensorRead (s t : Cube d) : tensor R (σ s) (σ t) = tensor ρ s t := by
    apply Complex.ofReal_injective
    have read : (tensor R (σ s) (σ t) : ℂ) = cubeCoordinateProduct ratio (σ s) (σ t) := by
      simp only [tensor,cubeCoordinateProduct,Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro j _
      by_cases eq : σ s j = σ t j <;> simp [W,eq,ratioRead]
    exact read.trans (normalized s t)
  exact exists_signedCoordinates_of_tensor_equiv ρ R strict strictR σ tensorRead

/-- The common translation cancels from every coordinate comparison
in a tied table, leaving the pulled-back tie group map. -/
theorem read_tiedGridTable_of_signedCoordinates
    (σ : Cube d ≃ Cube e) (p : Fin d ≃ Fin e) (offset : Cube e)
    (read : ∀ x, σ x = PlanarHom.Boolean.xor offset (fun j => x (p.symm j)))
    (group : Fin e → G) {K : Type} [CommMonoid K] (a b : G → K) (s t : Cube d) :
    (∏ j, if σ s j = σ t j then a (group j) else b (group j)) =
      ∏ i, if s i = t i then a (group (p i)) else b (group (p i)) := by
  symm
  apply Fintype.prod_equiv p
  intro i
  have same : σ s (p i) = σ t (p i) ↔ s i = t i := by
    rw [read,read]
    simp only [PlanarHom.Boolean.xor, Equiv.symm_apply_apply]
    cases offset (p i) <;> simp
  exact if_congr same.symm rfl rfl

end SymPlGH.TwoSorted
