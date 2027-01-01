module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55ClearedSource

/-!
# Paid preparation for Theorem 5.7's sign-and-paired-one case

The sign and paired-one resources pay the nonaffine diagonal from
Lemma 4.6. The actual nonmatchgate then passes through the full
Theorem 5.5 outer clearing over the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

private theorem rightDoubleOne_value
    {K : Type} [Field K] {palette : Palette K 2}
    (pairedOne : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) (scale : K)
    (value : ∀ x y : Fin 2, pairedOne.sourceValue ![x,y] = if x = 1 ∧ y = 1 then scale else 0) :
    pairedOne.sourceValue (fun _ => 1) = scale ∧
      ∀ word, pairedOne.sourceValue word ≠ 0 → word = fun _ => 1 := by
  constructor
  · have uniform : (fun _ : Fin 2 => (1 : Fin 2)) = ![1,1] := by decide
    rw [uniform, value]
    simp
  · intro word nonzero
    have form : word = ![word 0,word 1] := by
      funext port
      fin_cases port <;> rfl
    have read := (congrArg pairedOne.sourceValue form).trans (value (word 0) (word 1))
    by_cases both : word 0 = 1 ∧ word 1 = 1
    · funext port
      fin_cases port
      · exact both.1
      · exact both.2
    · exact (nonzero (read.trans (ite_eq_right both))).elim

private theorem paid_cleared_source_of_named_diagonal
    (P : Presentation 2) (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (ratio : P.K) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (n : ℕ) (arity : 2 ≤ n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (parity : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) ∨
      (∀ word, source.sourceValue word ≠ 0 → booleanHammingWeight word % 2 = 1))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    Nonempty (CaiFuTheorem55ClearedFourPort (caiFuMarkedRightDiagonalPresentation P 1 ratio)) := by
  let mark := guoWilliamsMarkedDiagonalSignature (1 : P.K) ratio
  let Q := caiFuMarkedRightDiagonalPresentation P 1 ratio
  let cap := caiFuAppendedRightDiagonal P.palette ratio
  have capValue (x y : Fin 2) : cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then (1 : P.K) else 1 * ratio) else 0 := by
    simpa only [one_mul] using caiFuAppendedRightDiagonal_value P.palette ratio x y
  exact caiFuTheorem55_paidClearedSource Q (pin.extendRight [mark]) (binary.extendRight [mark])
    (ternary.extendRight [mark]) cap 1 ratio one_ne_zero ratioNZ notRoot capValue
    n arity (source.extend [] [mark]) parity outside

/-- Theorem 5.7(B) reaches the cleared Theorem 5.5 source using the
actual sign, paired-one, parity nonmatchgate and nonaffine witnesses. -/
theorem caiFuTheorem57_signAndPairedOne_paidClearedSource
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (sign pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (signScale pairScale : P.K) (signNZ : signScale ≠ 0) (pairNZ : pairScale ≠ 0)
    (signValue : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
      if x = y then (if x = 0 then signScale else -signScale) else 0)
    (pairValue : ∀ x y : Fin 2, pairedOne.sourceValue ![x,y] = if x = 1 ∧ y = 1 then pairScale else 0)
    (m : ℕ) (nonaffine : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → nonaffine.sourceValue word = 0)
    (outsideAffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P nonaffine))
    (n : ℕ) (arity : 2 ≤ n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (parity : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) ∨
      (∀ word, source.sourceValue word ≠ 0 → booleanHammingWeight word % 2 = 1))
    (outsideMatchgate : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  obtain ⟨atOne, onlyOne⟩ := rightDoubleOne_value pairedOne pairScale pairValue
  obtain ⟨ratio, ratioNZ, notRoot, ⟨remove⟩⟩ :=
    caiFuLemma46_diagonalAndEqualityFiniteQuery P pin binary ternary sign pairedOne
      signScale signNZ signValue pairScale pairNZ atOne onlyOne m nonaffine parityClass supported outsideAffine
  let eq := caiFuRightEqualitySignature (F := P.K)
  let Q := P.extend [] [eq]
  obtain ⟨cleared⟩ := paid_cleared_source_of_named_diagonal Q (pin.extendRight [eq]) (binary.extendRight [eq])
    (ternary.extendRight [eq]) ratio ratioNZ notRoot n arity (source.extend [] [eq]) parity outsideMatchgate
  exact ⟨cleared.ofQuery remove⟩

end SymPlGH.Bridge
