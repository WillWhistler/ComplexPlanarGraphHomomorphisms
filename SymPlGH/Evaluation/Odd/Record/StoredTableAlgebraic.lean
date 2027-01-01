module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.PhaseField
public import SymPlGH.Evaluation.Odd.Record.AlgebraicReading
/-!
# The coefficients of the stored blocks are algebraic

Theorem 15.20 and Lemma 15.24 (the realisation with algebraic entries), Lemma 15.24.

The stored column of a square matrix with algebraic entries is algebraic (`isAlgebraic_projCol`): it is a column of the
matrix divided by the square root of the real part of a diagonal entry. The operator of a state in a reading at an atom
has the coordinates of the reading up to sign (`WholeLifts.AtomReading.isAlgebraic_op`). So when the readings at the
members read the stored states with algebraic coordinates, the coefficients of the fitted table of stored blocks are
algebraic (`WholeLifts.StoredTable.fitCoeff_isAlgebraic`); they vanish off the basis tuples of the words of the
blocks (`WholeLifts.StoredTable.fitCoeff_off`), so the block coefficients of a verification datum whose blocks are
those of the fitted table take finitely many values, all algebraic (`WholeLifts.StoredTable.blockCoeffAlgebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)

section RankOne

variable {ι : Type} [Fintype ι]

/-- **The stored column of a matrix with algebraic entries is algebraic** (Section 15): a column of
the matrix divided by the square root of the real part of a diagonal entry, or zero. -/
theorem isAlgebraic_projCol {P : Matrix ι ι ℂ} (hP : ∀ s t, IsAlgebraic ℚ (P s t)) (s : ι) :
    IsAlgebraic ℚ (projCol P s) := by
  by_cases h : ∃ s, P s s ≠ 0
  · rw [projCol_of_ne h]
    have hre : IsAlgebraic ℚ (((P (projColIdx P h) (projColIdx P h)).re : ℝ) : ℂ) := by
      rw [Complex.re_eq_add_conj, div_eq_mul_inv]
      exact ((hP _ _).add ((hP _ _).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)).mul
        (by exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2).inv)
    have hsq : IsAlgebraic ℚ ((Real.sqrt (P (projColIdx P h) (projColIdx P h)).re : ℝ) : ℂ) := by
      by_cases h0 : 0 ≤ (P (projColIdx P h) (projColIdx P h)).re
      · refine IsAlgebraic.of_pow (n := 2) two_pos ?_
        rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
        exact hre
      · rw [Real.sqrt_eq_zero'.mpr (le_of_lt (not_le.mp h0)), Complex.ofReal_zero]
        exact isAlgebraic_zero
    show IsAlgebraic ℚ (P s (projColIdx P h) / _)
    rw [div_eq_mul_inv]
    exact (hP _ _).mul hsq.inv
  · unfold projCol
    rw [dite_eq_right h]
    exact isAlgebraic_zero

end RankOne

/-- The signs `(-1)^e` are algebraic. -/
alias isAlgebraic_sgn := SymPlGH.Evaluation.Odd.Record.AlgebraicReading.isAlgebraic_sgn

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {p : ℕ}
  {ty : Fin p → W.T} {sp : Fin p → ℕ}

/-- **The operator of a state read with algebraic coordinates is algebraic**: its entries are the coordinates of the
reading up to sign. -/
theorem AtomReading.isAlgebraic_op {par : Fin p → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading ty sp par e)
    {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map ty))}
    (h : ∀ i j, IsAlgebraic ℚ (ρ.omega [] M (cplx x) i j)) (s t : WordIdx sp M) :
    IsAlgebraic ℚ (ρ.op M x s t) :=
  (isAlgebraic_sgn _).mul (h _ _)

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd} {par : W.Atom → Fin p → ℕ → ZMod 2}
  {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e} {bound : ℕ} {F : W.Atom → Prop}

namespace StoredTable

variable (T : W.StoredTable CL X Ch sp par ρ bound F)

/-- **The fitted coefficients vanish off the basis tuples of the words of the blocks**: those of the stored blocks by
the table, the fitting blocks being zero. -/
theorem fitCoeff_off (b : Fin T.fitCount) (l : List ℕ)
    (hl : ∀ s : WordIdx sp (T.fitSites b), wordIdxNats s ≠ l) : T.fitCoeff b l = 0 := by
  revert hl
  refine Fin.addCases (motive := fun b => (∀ s : WordIdx sp (T.fitSites b), wordIdxNats s ≠ l) →
    T.fitCoeff b l = 0) (fun b hl => ?_) (fun i _ => ?_) b
  · rw [T.fitCoeff_castAdd]
    rw [T.fitSites_castAdd] at hl
    exact T.coeff_off b l hl
  · rw [T.fitCoeff_natAdd]

/-- **The fitted coefficients are algebraic** (Section 15): when the reading at its member reads every
stored state with algebraic coordinates, the stored column of every stored state is algebraic, and the fitting blocks
are zero. -/
theorem fitCoeff_isAlgebraic
    (hρ : ∀ (b : Fin T.count) i j, IsAlgebraic ℚ ((ρ (T.member b)).omega [] (T.sites b) (cplx (T.state b)) i j))
    (b : Fin T.fitCount) (l : List ℕ) : IsAlgebraic ℚ (T.fitCoeff b l) := by
  refine Fin.addCases (motive := fun b => IsAlgebraic ℚ (T.fitCoeff b l)) (fun b => ?_) (fun i => ?_) b
  · rw [T.fitCoeff_castAdd]
    by_cases hl : ∃ s : WordIdx sp (T.sites b), wordIdxNats s = l
    · obtain ⟨s, rfl⟩ := hl
      rw [T.coeff_eq b s]
      exact isAlgebraic_projCol ((ρ (T.member b)).isAlgebraic_op (M := T.sites b) (x := T.state b) (hρ b)) s
    · push Not at hl
      rw [T.coeff_off b l hl]
      exact isAlgebraic_zero
  · rw [T.fitCoeff_natAdd]
    exact isAlgebraic_zero

end StoredTable

variable {V : VerificationData R laws} {rd' : R.PieceReaders V.base} {Ch' : W.LocalCharts rd'}
  {par' : W.Atom → Fin V.pieces → ℕ → ZMod 2} {ρ' : ∀ e : W.Atom, W.AtomReading Ch'.ty V.spin (par' e) e}

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
