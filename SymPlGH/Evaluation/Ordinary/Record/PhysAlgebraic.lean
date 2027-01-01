module

public import SymPlGH.Evaluation.Ordinary.Record.PresentedTables
public import SymPlGH.Evaluation.Ordinary.Record.PhysCoords

/-!
# The physical class vectors are algebraic

Lemma 17.26 (the record field contains the entries of the tables) and
Section 17. The core and the phases of a lift are torsion, so
the moments are algebraic; the norms of the line states are sums of squared moduli of algebraic
numbers and their square roots are algebraic. Hence every coordinate of the physical class vectors
(`physVec`: the class points, the presenting isometries of the odd fields and the line states) is
algebraic (`physVec_mem_algNum`), and so are the edge matrix and the weights of the lift
(`liftCore_mem_algNum`, `liftMoment_mem_algNum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open PlanarCounting.Statement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum mem_algNum_of_pow_eq_one)

/-- Roots of unity are algebraic. -/
theorem mem_algNum_of_torsion {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : z ∈ algNum :=
  mem_algNum_of_pow_eq_one h.choose_spec.1 h.choose_spec.2

/-- Natural numbers are algebraic. -/
theorem natCast_mem_algNum (k : ℕ) : (k : ℂ) ∈ algNum := natCast_mem _ k

/-- The square root of a nonnegative real number whose complex reading is algebraic is algebraic. -/
theorem sqrt_mem_algNum {e : ℝ} (he : 0 ≤ e) (h : (e : ℂ) ∈ algNum) : ((Real.sqrt e : ℝ) : ℂ) ∈ algNum := by
  rw [mem_algNum] at h ⊢
  refine IsAlgebraic.of_pow two_pos ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt he]
  exact h

/-- The squared modulus of an algebraic number is algebraic. -/
theorem normSq_mem_algNum {z : ℂ} (h : z ∈ algNum) : (Complex.normSq z : ℂ) ∈ algNum := by
  rw [Complex.normSq_eq_conj_mul_self]
  exact mul_mem (star_mem_algNum h) h

/-- The square root of a sum of squared moduli of algebraic numbers is algebraic. -/
theorem sqrt_sum_normSq_mem_algNum {ι : Type} [Fintype ι] (g : ι → ℂ) (h : ∀ i, g i ∈ algNum) :
    ((Real.sqrt (∑ i, Complex.normSq (g i)) : ℝ) : ℂ) ∈ algNum := by
  refine sqrt_mem_algNum (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) ?_
  rw [Complex.ofReal_sum]
  exact sum_mem fun i _ => normSq_mem_algNum (h i)

section General

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : SymPlGH.Assembly.OrdinaryLift D)

/-- The core entries of the lift are algebraic. -/
theorem liftCore_mem_algNum (C C' : Fin Lf.order) : Lf.core C C' ∈ algNum :=
  mem_algNum_of_torsion (Lf.core_torsion C C')

/-- The row phases of the lift are algebraic. -/
theorem liftPhase_mem_algNum (x : Fin q) : Lf.rowPhase x ∈ algNum :=
  mem_algNum_of_torsion (Lf.rowPhase_torsion x)

/-- The lift moments are algebraic. -/
theorem liftMoment_mem_algNum (C : Fin Lf.order) (r : ℕ) : liftMoment Lf C r ∈ algNum := by
  unfold liftMoment
  refine sum_mem fun x _ => ?_
  split_ifs
  · exact pow_mem (liftPhase_mem_algNum Lf x) r
  · exact zero_mem _

end General

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))

/-- The entries of the field vectors are algebraic. -/
theorem fieldV_mem_algNum (r : ℕ) (b : Fin Lf.order) : fieldV Lf r b ∈ algNum :=
  sum_mem fun x _ => mul_mem (liftCore_mem_algNum Lf b x) (star_mem_algNum (liftMoment_mem_algNum Lf x r))

/-- The entries of the line vectors are algebraic. -/
theorem lineG_mem_algNum (r₀ r : ℕ) (p : Fin Lf.order × Fin Lf.order) : lineG Lf r₀ r p ∈ algNum :=
  mul_mem (mul_mem (star_mem_algNum (liftCore_mem_algNum Lf _ _)) (liftMoment_mem_algNum Lf _ _))
    (fieldV_mem_algNum Lf _ _)

/-- The entries of the normalized line states are algebraic. -/
theorem lineT_mem_algNum (r₀ r : ℕ) (p : Fin Lf.order × Fin Lf.order) : lineT Lf r₀ r p ∈ algNum :=
  mul_mem (inv_mem (sqrt_sum_normSq_mem_algNum _ fun p => lineG_mem_algNum Lf r₀ r p))
    (lineG_mem_algNum Lf r₀ r p)

/-- The entries of the normalized dual line states are algebraic. -/
theorem dualLineT_mem_algNum (r₀ r : ℕ) (p : Fin Lf.order × Fin Lf.order) : dualLineT Lf r₀ r p ∈ algNum :=
  star_mem_algNum (lineT_mem_algNum Lf r₀ r _)

/-- The entries of the normalized even line states are algebraic. -/
theorem evenLineT_mem_algNum (r : ℕ) (C : Fin Lf.order) : evenLineT Lf r C ∈ algNum :=
  mul_mem (inv_mem (sqrt_sum_normSq_mem_algNum _ fun C => liftMoment_mem_algNum Lf C r))
    (liftMoment_mem_algNum Lf C r)

/-- For an algebraic scale, the lifted vector has algebraic entries. -/
theorem liftPhi_mem_algNum (r : ℕ) {c : ℂ} (hc : c ∈ algNum) (b : Fin Lf.order) : liftPhi Lf r c b ∈ algNum :=
  mul_mem (inv_mem hc) (sum_mem fun x _ => mul_mem (mul_mem
    (inv_mem (sqrt_mem_algNum (Nat.cast_nonneg _) (by exact_mod_cast natCast_mem_algNum Lf.order)))
    (liftCore_mem_algNum Lf b x)) (star_mem_algNum (liftMoment_mem_algNum Lf x r)))

variable (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The entries of the reference vector are algebraic. -/
theorem refPhi_mem_algNum (b : Fin Lf.order) : refPhi Lf (r₀ := r₀) b ∈ algNum :=
  liftPhi_mem_algNum Lf r₀ (sqrt_sum_normSq_mem_algNum _ fun C => liftMoment_mem_algNum Lf C r₀) b

/-- The coordinates of the field state of a line letter are algebraic. -/
theorem lineLetterPass_state_mem_algNum (ℓ : LineLetter N) :
    ∀ i, (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state i ∈ algNum := by
  unfold lineLetterPass
  by_cases hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0
  · rw [dite_eq_left hW]
    by_cases hd : Even ((ℓ.1 : ℕ) + N)
    · rw [dite_eq_left hd]
      exact fun i => evenLineT_mem_algNum Lf _ i
    · rw [dite_eq_right hd]
      by_cases ho : ℓ.2 = true
      · rw [ite_eq_left ho]
        exact fun i => dualLineT_mem_algNum Lf _ _ i
      · rw [ite_eq_right ho]
        exact fun i => lineT_mem_algNum Lf _ _ i
  · rw [dite_eq_right hW]
    exact fun _ => one_mem _

/-- **The coordinates of the physical class vectors are algebraic.** -/
theorem physVec_mem_algNum (a : CompiledLetter N) (C : Fin Lf.order) (i) :
    physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a C i ∈ algNum := by
  cases a with
  | even =>
    change (1 : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) _ C ∈ algNum
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | odd o =>
    simp only [physVec]
    split_ifs
    · simp only [oddIso]
      split_ifs
      · exact mul_mem (star_mem_algNum (liftCore_mem_algNum Lf _ _)) (refPhi_mem_algNum Lf _)
      · exact zero_mem _
    · simp only [oddDualIso]
      split_ifs
      · exact mul_mem (liftCore_mem_algNum Lf _ _) (star_mem_algNum (refPhi_mem_algNum Lf _))
      · exact zero_mem _
  | line r o => exact lineLetterPass_state_mem_algNum Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, o) i

end SymPlGH.Evaluation.Ordinary.TypedRecord
