module

public import SymPlGH.Problem.Native.NativeAtomProbeChart
public import SymPlGH.Core.AlgebraicSeparatedMatrixIdempotents
public import SymPlGH.Structure.Sheet.Extension
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The atoms of a native code are algebraic

Theorem 13.6 and Lemma 14.24: the Hilbert–Schmidt projection
`E_Q` of a code is actual up to a nonzero field scale, so its entries are algebraic. The atoms of
the code are the minimal projections of the commutative range of `E_Q`; the columns of `E_Q`
separate them, so their entries are algebraic too (`algebraic_entries_of_separating_projectors`).
Hence the normalized code chart, the atoms divided by the square root of their common rank, has
algebraic entries, and the code coordinates can be adjoined to the field of the replay table.

* `NativeUniformCodeModel.codeAtom_algebraic`: every entry of every atom is algebraic.
* `NativeUniformCodeModel.codeAtomProbeChart_algebraic`,
  `NativeUniformCodeModel.physicalCodeAtomProbeChart_algebraic`: so are the entries of the
  normalized code chart and of its physical reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH ChannelProjection
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)}
  (C : NativeUniformCodeModel R side colour P.field.complexEmbedding)

/-- **The atoms of a native code are algebraic** (for Lemma 14.32). -/
theorem codeAtom_algebraic (a : Fin C.split.blockCount) (x y : I) :
    IsAlgebraic ℚ (C.split.codeAtom a x y) := by
  let Pa := C.split.codeAtom
  let Q := C.split.commutantChannel
  let B (p : I × I) : Matrix I I ℂ := Matrix.of fun i j => Q (i,j) p
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have algebraic (p : I × I) (i j : I) : B p i j ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff.mpr
    have h := congrFun (congrFun read (i,j)) p
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
    have hs : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).2 live
    have e : B p i j = P.field.complexEmbedding (s⁻¹ *
        G.table (physicalChannelNumbering colour (i,j)) (physicalChannelNumbering colour p)) := by
      rw [map_mul, map_inv₀, h, inv_mul_cancel_left₀ hs]
      rfl
    rw [e]
    exact P.field.isAlgebraic_complexEmbedding _
  have fixed (p : I × I) : Q *ᵥ entries (B p) = entries (B p) := by
    funext ij
    exact congrFun (congrFun C.split.commutantChannel_idempotent.eq ij) p
  choose coeff sumAtoms using fun p => C.split.coefficients_of_code_fixed C.oneMultiplicity (B p) (fixed p)
  have act (p : I × I) (b : Fin C.split.blockCount) : B p * Pa b = coeff p b • Pa b := by
    rw [sumAtoms p, Matrix.sum_mul]
    simp only [Matrix.smul_mul, Pa, C.split.codeAtom_mul, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have nonzero (b : Fin C.split.blockCount) : Pa b ≠ 0 := by
    intro h
    have tr := C.split.codeAtom_trace b
    change (Pa b).trace = _ at tr
    rw [h, Matrix.trace_zero, ← Nat.cast_zero] at tr
    have notZero : C.split.size b * C.split.multiplicity b ≠ 0 := by
      exact Nat.ne_of_gt (Nat.mul_pos (C.split.size_pos b) (C.split.multiplicity_pos b))
    exact notZero (Nat.cast_injective (R := ℂ) tr).symm
  have expands (b : Fin C.split.blockCount) :
      Pa b = ∑ p : I × I, entries (Pa b) p • B p := by
    have h := C.split.commutantChannel_fixes_atom b
    ext i j
    have atEntry := congrFun h (i,j)
    rw [Matrix.sum_apply]
    change (entries (Pa b)) (i,j) = ∑ p : I × I, (entries (Pa b)) p * Q (i,j) p
    rw [← atEntry, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have separates (b c : Fin C.split.blockCount) (different : b ≠ c) :
      ∃ p, coeff p b ≠ coeff p c := by
    by_contra! equal
    have diagonal (t : Fin C.split.blockCount) :
        (∑ p : I × I, entries (Pa b) p * coeff p t) • Pa t = if b = t then Pa b else 0 := by
      calc
        _ = (∑ p : I × I, entries (Pa b) p • B p) * Pa t := by
          simp only [Matrix.sum_mul, Matrix.smul_mul, act, smul_smul, Finset.sum_smul]
        _ = Pa b * Pa t := congrArg (· * Pa t) (expands b).symm
        _ = _ := C.split.codeAtom_mul b t
    have selected : (∑ p : I × I, entries (Pa b) p * coeff p b) = 1 :=
      smul_left_injective ℂ (nonzero b) (by simpa only [ite_true, one_smul] using diagonal b)
    have off : (∑ p : I × I, entries (Pa b) p * coeff p c) = 0 :=
      smul_left_injective ℂ (nonzero c) (by simpa only [ite_eq_right different, zero_smul] using diagonal c)
    have same : (∑ p : I × I, entries (Pa b) p * coeff p b) =
        ∑ p : I × I, entries (Pa b) p * coeff p c :=
      Finset.sum_congr rfl (fun p _ => congrArg (entries (Pa b) p * ·) (equal p))
    exact one_ne_zero (selected.symm.trans (same.trans off))
  exact mem_algebraicClosure_iff.mp
    (algebraic_entries_of_separating_projectors Pa C.split.codeAtom_sum nonzero B algebraic coeff act separates a x y)

/-- **The normalized code chart is algebraic**: the atoms divided by the square root of their
common rank. -/
theorem codeAtomProbeChart_algebraic (anchor : Fin C.split.blockCount) (p : I × I) (a : Fin C.split.blockCount) :
    IsAlgebraic ℚ (C.codeAtomProbeChart anchor p a) := by
  have root : IsAlgebraic ℚ (C.codeAtomLength anchor) := by
    unfold codeAtomLength
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((C.split.size anchor : ℕ) : ℚ), ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.natDegree) h
      rw [Polynomial.natDegree_X_pow_sub_C] at this
      simp at this
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp
  have atom := mem_algebraicClosure_iff.mpr (C.codeAtom_algebraic a p.1 p.2)
  have e : C.codeAtomProbeChart anchor p a = (C.codeAtomLength anchor)⁻¹ * C.split.codeAtom a p.1 p.2 := rfl
  rw [e]
  exact mem_algebraicClosure_iff.mp (mul_mem (inv_mem (mem_algebraicClosure_iff.mpr root)) atom)

/-- **The physical code chart is algebraic.** -/
theorem physicalCodeAtomProbeChart_algebraic (anchor : Fin C.split.blockCount)
    (y : Fin 2 → Fin l ⊕ Fin r) (a : Fin C.split.blockCount) :
    IsAlgebraic ℚ (C.physicalCodeAtomProbeChart anchor y a) := by
  unfold physicalCodeAtomProbeChart
  rw [Matrix.mul_apply]
  refine mem_algebraicClosure_iff.mp (sum_mem fun p _ => mul_mem ?_ ?_)
  · unfold physicalPinChart
    rw [Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact mem_algebraicClosure_iff.mpr (C.codeAtomProbeChart_algebraic anchor p a)

end SymPlGH.TwoSorted.NativeUniformCodeModel
