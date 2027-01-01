module

public import SymPlGH.Core.SplitExpectationCodeAtoms
public import SymPlGH.Core.AlgebraicSeparatedMatrixIdempotents

/-!
# The atoms of a multiplicity-one code are algebraic when its channel is

Section 14: the atoms of a code are the minimal projections of the commutative range of
its commutant channel. The columns of the channel act on the atoms by scalars and separate them, so the atoms have
algebraic entries whenever the channel has (`codeAtom_mem_algebraicClosure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {T : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I T)

/-- **The atoms of a code of multiplicity one are algebraic when its commutant channel is**: the columns of the
channel act on the atoms by scalars and separate them. -/
theorem codeAtom_mem_algebraicClosure (one : ∀ a, D.multiplicity a = 1)
    (hQ : ∀ ij p, D.commutantChannel ij p ∈ algebraicClosure ℚ ℂ) (a : Fin D.blockCount) (x y : I) :
    D.codeAtom a x y ∈ algebraicClosure ℚ ℂ := by
  let B (p : I × I) : Matrix I I ℂ := Matrix.of fun i j => D.commutantChannel (i, j) p
  have algebraic (p : I × I) (i j : I) : B p i j ∈ algebraicClosure ℚ ℂ := hQ (i, j) p
  have fixed (p : I × I) : D.commutantChannel *ᵥ entries (B p) = entries (B p) := by
    funext ij
    exact congrFun (congrFun D.commutantChannel_idempotent.eq ij) p
  choose coeff sumAtoms using fun p => D.coefficients_of_code_fixed one (B p) (fixed p)
  have act (p : I × I) (b : Fin D.blockCount) : B p * D.codeAtom b = coeff p b • D.codeAtom b := by
    rw [sumAtoms p, Matrix.sum_mul]
    simp only [Matrix.smul_mul, D.codeAtom_mul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have live (b : Fin D.blockCount) : D.codeAtom b ≠ 0 := by
    intro h
    have tr := D.codeAtom_trace b
    rw [h, Matrix.trace_zero, ← Nat.cast_zero] at tr
    have notZero : D.size b * D.multiplicity b ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (D.size_pos b) (D.multiplicity_pos b))
    exact notZero (Nat.cast_injective (R := ℂ) tr).symm
  have expands (b : Fin D.blockCount) : D.codeAtom b = ∑ p : I × I, entries (D.codeAtom b) p • B p := by
    have h := D.commutantChannel_fixes_atom b
    ext i j
    have atEntry := congrFun h (i, j)
    rw [Matrix.sum_apply]
    change (entries (D.codeAtom b)) (i, j) =
      ∑ p : I × I, (entries (D.codeAtom b)) p * D.commutantChannel (i, j) p
    rw [← atEntry, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have separates (b c : Fin D.blockCount) (different : b ≠ c) : ∃ p, coeff p b ≠ coeff p c := by
    by_contra! equal
    have diagonal (t : Fin D.blockCount) :
        (∑ p : I × I, entries (D.codeAtom b) p * coeff p t) • D.codeAtom t =
          if b = t then D.codeAtom b else 0 := by
      calc
        _ = (∑ p : I × I, entries (D.codeAtom b) p • B p) * D.codeAtom t := by
          simp only [Matrix.sum_mul, Matrix.smul_mul, act, smul_smul, Finset.sum_smul]
        _ = D.codeAtom b * D.codeAtom t := congrArg (· * D.codeAtom t) (expands b).symm
        _ = _ := D.codeAtom_mul b t
    have selected : (∑ p : I × I, entries (D.codeAtom b) p * coeff p b) = 1 :=
      smul_left_injective ℂ (live b) (by simpa only [ite_true, one_smul] using diagonal b)
    have off : (∑ p : I × I, entries (D.codeAtom b) p * coeff p c) = 0 :=
      smul_left_injective ℂ (live c) (by simpa only [ite_eq_right different, zero_smul] using diagonal c)
    have same : (∑ p : I × I, entries (D.codeAtom b) p * coeff p b) =
        ∑ p : I × I, entries (D.codeAtom b) p * coeff p c :=
      Finset.sum_congr rfl (fun p _ => congrArg (entries (D.codeAtom b) p * ·) (equal p))
    exact one_ne_zero (selected.symm.trans (same.trans off))
  exact algebraic_entries_of_separating_projectors D.codeAtom D.codeAtom_sum live B algebraic coeff act separates
    a x y

end SymPlGH.SplitExpectationModel
