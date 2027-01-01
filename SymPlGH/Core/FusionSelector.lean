module

public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.ProjectiveFrame

/-!
# The fusion selector of a normalized trace table

Lemma 17.15: a nonnegative table on triples whose pointwise powers
lie on finitely many rays, with a unit entry and row sums one, is the indicator of a product
`A → A → A`. Used for the cup table and the fusion table of closed reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Classical

variable {A : Type} [Fintype A]

/-- A nonnegative trace table with finite pointwise powers, a unit
entry and normalized row sums has precisely one unit output in
each row. -/
theorem exists_fusionSelector_of_finitePowers
    (t : (A × A × A) → ℝ) (root : A)
    (finitePowers : (projectiveRay ℂ '' Set.range
      (fun k : ℕ => (fun p => (t p : ℂ)) ^ (k+1))).Finite)
    (anchor : t (root,root,root) = 1)
    (nonnegative : ∀ p, 0 ≤ t p) (row : ∀ a b, ∑ c, t (a,b,c) = 1) :
    ∃ product : A → A → A, ∀ a b c, t (a,b,c) = if c = product a b then 1 else 0 := by
  let u : (A × A × A) → ℂ := fun p => (t p : ℂ)
  have base : u (root,root,root) = 1 := by simp only [u,anchor,Complex.ofReal_one]
  have unit_at (p : A × A × A) (nz : t p ≠ 0) : t p = 1 := by
    obtain ⟨n,pos,ratio⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
      (Set.range (fun k : ℕ => u^(k+1))) finitePowers u id 1 Nat.one_pos
      (fun k => u^(k+1)) (fun k => ⟨k,rfl⟩)
      (fun k p => by simp only [id_eq,mul_one,Pi.pow_apply])
      (Complex.ofReal_ne_zero.mpr nz) (b := (root,root,root)) (by rw [base]; exact one_ne_zero)
    rw [base,div_one] at ratio
    simpa only [u,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonnegative p)] using
      Complex.norm_eq_one_of_pow_eq_one ratio pos.ne'
  have support (a b : A) :
      ∃ c, Finset.univ.filter (fun i => t (a,b,i) ≠ 0) = {c} := by
    apply Finset.card_eq_one.mp
    apply Nat.cast_injective (R := ℝ)
    rw [Finset.card_filter,Nat.cast_sum,Nat.cast_one,← row a b]
    apply Finset.sum_congr rfl
    intro c _
    by_cases live : t (a,b,c) ≠ 0
    · rw [ite_eq_left live,Nat.cast_one,unit_at _ live]
    · rw [ite_eq_right live,Nat.cast_zero,not_ne_iff.mp live]
  choose product unique using support
  have read (a b c : A) : t (a,b,c) = if c = product a b then 1 else 0 := by
    have iff_live : t (a,b,c) ≠ 0 ↔ c = product a b := by
      have mem := Finset.mem_filter (s := Finset.univ) (p := fun i => t (a,b,i) ≠ 0) (a := c)
      simp only [unique a b,Finset.mem_singleton,Finset.mem_univ,true_and] at mem
      exact mem.symm
    by_cases h : c = product a b
    · rw [ite_eq_left h]
      exact unit_at _ (iff_live.mpr h)
    · rw [ite_eq_right h]
      exact not_ne_iff.mp (fun live => h (iff_live.mp live))
  exact ⟨product,read⟩

end SymPlGH
