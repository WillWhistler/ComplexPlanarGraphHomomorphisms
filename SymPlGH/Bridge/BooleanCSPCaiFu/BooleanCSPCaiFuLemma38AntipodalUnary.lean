module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38OverlapCap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalTraceStep
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstZeroCap

/-!
# The exceptional antipodal table in Cai–Fu Lemma 3.8

Adjacent unit parity gates remove pairs of ports. The even case
closes its last binary diagonal with the available fourth-root
probe, which leaves the non-fourth-root ratio outside the roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- A fourth-root-weighted cap on an antipodal two-point support
preserves unequal fourth powers and reduces arity, even when both
extreme vacuum words vanish. -/
theorem caiFuActualAntipodalPair_exists_outsideAffineUnary
    (P : Presentation 2)
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] = scale * (if bit = 0 then 1 else weight)) :
    ∀ (n : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false))
      (first second : Fin (n + 1) → Fin 2),
      source.sourceValue first ≠ 0 → source.sourceValue second ≠ 0 →
      source.sourceValue first ^ 4 ≠ source.sourceValue second ^ 4 →
      (∀ port, first port ≠ second port) →
      (∀ word, source.sourceValue word ≠ 0 → word = first ∨ word = second) →
      ∃ unary : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false),
        ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P unary) := by
  intro n
  induction n with
  | zero =>
    intro source first second firstNe secondNe unequal _ _
    exact ⟨source, fun inside => unequal
      (caiFuLiteralComplexAffine_nonzeroEntries_equal_fourthPower
        (presentationComplexEmbedding P) source.sourceValue inside first second firstNe secondNe)⟩
  | succ n ih =>
    intro source first second firstNe secondNe unequal different support
    let child := caiFuActualFreeUnaryCapAfterRotation P.palette n (n + 1) source probe
    have capRead (tail : Fin (n + 1) → Fin 2) :
        child.sourceValue tail = scale * (source.sourceValue (Fin.cons 0 tail) +
          weight * source.sourceValue (Fin.cons 1 tail)) := by
      rw [caiFuActualFreeUnaryCapAfterRotation_weightedValue P n (n + 1) source probe weight scale probeRead]
      dsimp only
      rw [cai_fu_rotate_last_bit_to_first, cai_fu_rotate_last_bit_to_first]
    have tailDifferent : Fin.tail first ≠ Fin.tail second :=
      fun eq => different (0 : Fin (n + 1)).succ (congrFun eq 0)
    have readOne (word other : Fin (n + 2) → Fin 2)
        (distinct : Fin.tail word ≠ Fin.tail other)
        (localSupport : ∀ w, source.sourceValue w ≠ 0 → w = word ∨ w = other) :
        child.sourceValue (Fin.tail word) =
          scale * ((if word 0 = 0 then 1 else weight) * source.sourceValue word) := by
      have zero (bit : Fin 2) (wrong : bit ≠ word 0) :
          source.sourceValue (Fin.cons bit (Fin.tail word)) = 0 := by
        by_contra present
        rcases localSupport _ present with same | different
        · exact wrong (congrFun same 0)
        · have tailEq : Fin.tail (Fin.cons bit (Fin.tail word)) = Fin.tail other :=
            congrArg Fin.tail different
          exact distinct tailEq
      rw [capRead]
      rcases show word 0 = 0 ∨ word 0 = 1 by omega with atZero | atOne
      · rw [zero 1 (by simp [atZero]), mul_zero, add_zero, ite_eq_left atZero, one_mul, ← atZero,
          Fin.cons_self_tail]
      · rw [zero 0 (by simp [atOne]), zero_add, ite_eq_right (by simp [atOne]), ← atOne,
          Fin.cons_self_tail]
    have phaseFourth (bit : Fin 2) : (if bit = 0 then 1 else weight) ^ 4 = 1 := by
      by_cases zero : bit = 0 <;> simp [zero, root]
    have firstFourth : child.sourceValue (Fin.tail first) ^ 4 = scale ^ 4 * source.sourceValue first ^ 4 := by
      rw [readOne first second tailDifferent support, mul_pow, mul_pow, phaseFourth, one_mul]
    have secondFourth : child.sourceValue (Fin.tail second) ^ 4 = scale ^ 4 * source.sourceValue second ^ 4 := by
      rw [readOne second first (Ne.symm tailDifferent) (fun word live => (support word live).symm),
        mul_pow, mul_pow, phaseFourth, one_mul]
    have childSupport (tail : Fin (n + 1) → Fin 2) (live : child.sourceValue tail ≠ 0) :
        tail = Fin.tail first ∨ tail = Fin.tail second := by
      have atLeast : source.sourceValue (Fin.cons 0 tail) ≠ 0 ∨ source.sourceValue (Fin.cons 1 tail) ≠ 0 := by
        by_contra! none
        exact live (by rw [capRead, none.1, none.2, mul_zero, add_zero, mul_zero])
      rcases atLeast with low | high
      · exact (support _ low).imp (congrArg Fin.tail) (congrArg Fin.tail)
      · exact (support _ high).imp (congrArg Fin.tail) (congrArg Fin.tail)
    refine ih child (Fin.tail first) (Fin.tail second) ?_ ?_ ?_ (fun port => different port.succ) childSupport
    · rintro atZero
      rw [atZero, zero_pow (by decide)] at firstFourth
      exact mul_ne_zero (pow_ne_zero _ scaleNe) (pow_ne_zero _ firstNe) firstFourth.symm
    · rintro atZero
      rw [atZero, zero_pow (by decide)] at secondFourth
      exact mul_ne_zero (pow_ne_zero _ scaleNe) (pow_ne_zero _ secondNe) secondFourth.symm
    · intro equal
      rw [firstFourth, secondFourth] at equal
      exact unequal (mul_left_cancel₀ (pow_ne_zero _ scaleNe) equal)

end SymPlGH.Bridge
