module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualIndicatorDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenNonRootEntryHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma47AdjacentMergeBoundary

/-!
# The indicator case of the even-parity hardness theorem

A scaled Boolean indicator with nonzero vacuum descends in arity.
After a merge either the surviving nonzero coefficients remain equal,
or their ratio has fourth power different from one. In the latter
case the checked diagonal hard seed applies over the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Core
open SymPlGH.GHStatement (IsCFGWBinaryAffine IsBinaryAffineSupport BinaryAffineSupport
  binaryOneCount binaryOneCount_eq_zero_iff_allZero binaryXor binaryXor_self_zero
  binaryXor_zero_left binaryXor_zero_right)

private theorem evenSmallScaledIndicator_affine {n : ℕ} (small : n < 3)
    (f : (Fin n → Fin 2) → ℂ) (scale : ℂ)
    (indicator : ∀ x, f x = 0 ∨ f x = scale) (vacuum : f (fun _ => 0) ≠ 0)
    (even : ∀ x, booleanHammingWeight x % 2 ≠ 0 → f x = 0) :
    IsCFGWBinaryAffine Complex.I ⟨n, f⟩ := by
  have extremes (x : Fin n → Fin 2) (nonzero : f x ≠ 0) :
      x = (fun _ => 0) ∨ x = (fun _ => 1) := by
    have parity : booleanHammingWeight x % 2 = 0 := by
      by_contra h
      exact nonzero (even x h)
    by_cases empty : booleanHammingWeight x = 0
    · left
      apply funext
      apply (binaryOneCount_eq_zero_iff_allZero x).mp
      rwa [← caiFuHammingWeight_eq_binaryOneCount]
    · right
      by_contra notOnes
      have less := booleanHammingWeight_lt_arity_of_ne_ones x notOnes
      omega
  let g : SymPlGH.Statement.Signature ℂ 2 := ⟨n, f⟩
  have support : IsBinaryAffineSupport g := by
    apply IsBinaryAffineSupport.of_vacuum_xor g vacuum
    intro x y xIn yIn
    change f (binaryXor x y) ≠ 0
    rcases extremes x xIn with zero | full
    · rw [zero, binaryXor_zero_left]
      exact yIn
    · rcases extremes y yIn with zero | full'
      · rw [zero, binaryXor_zero_right]
        exact xIn
      · rw [full, full', binaryXor_self_zero]
        exact vacuum
  obtain ⟨rows, supportRows⟩ := support
  refine ⟨scale, rows, [], fun x => ?_⟩
  change f x = _
  by_cases hs : BinaryAffineSupport rows x
  · have nonzero : f x ≠ 0 := (supportRows x).mpr hs
    simp [hs, (indicator x).resolve_left nonzero, fourthPhase, affineCoefficientRawExponent]
  · have zero : f x = 0 := by
      by_contra nonzero
      exact hs ((supportRows x).mp nonzero)
    simp [hs, zero]

private theorem indicatorChild_ratio_not_fourthRoot (P : Presentation 2)
    (scale a b : P.K) (hscale : scale ≠ 0)
    (ha : a = scale ∨ a = 2 * scale) (hb : b = scale ∨ b = 2 * scale)
    (different : b ≠ a) : (b / a) ^ 4 ≠ 1 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have twiceNonzero : (2 : P.K) * scale ≠ 0 := mul_ne_zero (by norm_num) hscale
  have aNonzero : a ≠ 0 := ha.elim (fun eq => eq.symm ▸ hscale) (fun eq => eq.symm ▸ twiceNonzero)
  have powers : scale ^ 4 ≠ ((2 : P.K) * scale) ^ 4 := by
    intro eq
    rw [mul_pow] at eq
    have equal := mul_right_cancel₀ (pow_ne_zero 4 hscale)
      (show (1 : P.K) * scale ^ 4 = 2 ^ 4 * scale ^ 4 by simpa only [one_mul] using eq)
    norm_num at equal
  intro root
  rw [div_pow] at root
  have powerEqual : b ^ 4 = a ^ 4 := by
    have := (div_eq_iff (pow_ne_zero 4 aNonzero)).mp root
    simpa only [one_mul] using this
  rcases ha with aOne | aTwo <;> rcases hb with bOne | bTwo
  · exact different (bOne.trans aOne.symm)
  · exact powers (by simpa only [aOne, bTwo] using powerEqual.symm)
  · exact powers (by simpa only [aTwo, bOne] using powerEqual)
  · exact different (bTwo.trans aTwo.symm)

/-- The nonaffine, scaled-indicator case of Cai–Fu Theorem 4.9 with
nonzero vacuum. Every recursive table is an actual boundary over the
same original palette. Equal nonzero coefficients continue the arity
descent and unequal ones give the exact diagonal hard seed. -/
theorem caiFuEvenScaledIndicator_structuredHard_of_actualMerge (P : Presentation 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ u : Fin 2, pin.sourceValue ![u] = if u = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (merge : ∀ n : ℕ, 0 < n → PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false) →
      PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false))
    (mergeValue : ∀ n positive boundary,
      (merge n positive boundary).sourceValue = caiFuXorMergeValue boundary.sourceValue) :
    ∀ (arity : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
      (scale : P.K), scale ≠ 0 →
      (∀ x, source.sourceValue x = 0 ∨ source.sourceValue x = scale) →
      source.sourceValue (fun _ => 0) = scale →
      (∀ x, booleanHammingWeight x % 2 ≠ 0 → source.sourceValue x = 0) →
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) → CaiFuStructuredPlanarHard P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let embed := presentationComplexEmbedding P
  let leftPin := caiFuEvenSourceLeftZeroPin eqFour wire pin
  have leftPinValue := caiFuEvenSourceLeftZeroPin_value eqFour wire pin copyValue wireValue pinValue
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity smaller =>
    intro source scale hscale indicator vacuum even nonaffine
    have large : 3 ≤ arity := by
      by_contra! small
      apply nonaffine
      apply evenSmallScaledIndicator_affine small (fun x => embed (source.sourceValue x)) (embed scale)
      · intro x
        exact (indicator x).imp (fun zero => by simp [zero]) (congrArg embed)
      · exact (map_ne_zero embed).mpr (by simpa only [vacuum] using hscale)
      · intro x odd
        simp [even x odd]
    obtain ⟨n, rfl⟩ : ∃ n, arity = n + 2 := ⟨arity - 2, by omega⟩
    have positive : 0 < n := by omega
    obtain ⟨child, childNonaffine, childEven, atZero, childRange⟩ :=
      cai_fu_actual_scaled_indicator_descent P n source leftPin leftPinValue (merge n positive)
        (mergeValue n positive) scale hscale indicator vacuum even nonaffine
    have childVacuum : child.sourceValue (fun _ => 0) ≠ 0 := by
      rcases atZero with one | two
      · rwa [one]
      · rw [two]
        exact mul_ne_zero (by norm_num) hscale
    by_cases mixed : ∃ x : Fin (n + 1) → Fin 2,
        child.sourceValue x ≠ 0 ∧ child.sourceValue x ≠ child.sourceValue (fun _ => 0)
    · obtain ⟨point, pointNonzero, distinct⟩ := mixed
      have pointEven : booleanHammingWeight point % 2 = 0 := by
        by_contra odd
        exact pointNonzero (childEven point odd)
      exact caiFuEvenSource_nonRootEntry_structuredHard P (n + 1) child point pointEven
        eqFour wire pin parity copyValue parityValue wireValue pinValue childVacuum pointNonzero
        (indicatorChild_ratio_not_fourthRoot P scale _ _ hscale atZero
          ((childRange point).resolve_left pointNonzero) distinct)
    · apply smaller (n + 1) (by omega) child _ childVacuum _ rfl childEven childNonaffine
      intro x
      by_contra! both
      exact mixed ⟨x, both⟩


/-- Case (D) of Theorem 4.9 with actual EQ₄ and the right pin,
equality, and ternary even-parity resources. The composite left
parity gate is supplied by three unit equality collars. -/
theorem caiFuEvenScaledIndicator_structuredHard (P : Presentation 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ u : Fin 2, pin.sourceValue ![u] = if u = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table) :
    ∀ (arity : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
      (scale : P.K), scale ≠ 0 →
      (∀ x, source.sourceValue x = 0 ∨ source.sourceValue x = scale) →
      source.sourceValue (fun _ => 0) = scale →
      (∀ x, booleanHammingWeight x % 2 ≠ 0 → source.sourceValue x = 0) →
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) → CaiFuStructuredPlanarHard P := by
  let merge := fun n positive boundary =>
    caiFuActualTransferredParityMergeRight n positive 0 boundary eqFour wire parity copyValue wireValue
  refine caiFuEvenScaledIndicator_structuredHard_of_actualMerge P eqFour wire pin parity
    copyValue wireValue pinValue parityValue merge ?_
  intro n positive boundary
  funext x
  have table := caiFuActualTransferredParityMergeRight_xor n positive 0 boundary eqFour wire parity
    copyValue wireValue (fun bits => congrFun parityValue bits) (Fin.tail x) (x 0)
  simpa only [Fin.cons_self_tail, SymPlGH.Diagram.OrderedGadget.rotateAssignmentN_zero,
    caiFuXorMergeValue, caiFuXorMergeLift, zero_add] using table

end SymPlGH.Bridge
