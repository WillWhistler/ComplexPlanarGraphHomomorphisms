module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricTernaryPowerContraction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWeightedGramTransfer

/-!
# Symmetric binary outcome of the cube-root ternary base

The exceptional cube-root orbit has only three projective powers, so
the five-probe theorem does not apply. Cai–Fu Corollary 7.8 instead
forms a two-copy weighted crossed Gram binary when all three unary
contractions are product type. The Gram binary is symmetric for every
ordered ternary source, even before assuming source symmetry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- Swapping the two retained ports exchanges the two summation
indices in the weighted crossed Gram. The two connector weights are
identical, so no orientation sign appears. -/
theorem caiFuThreeProbeWeightedCrossedGram_symmetric
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K)
    (weight : K) (first second : Fin 2) :
    caiFuThreeProbeWeightedCrossedGram table weight
        ![first, second] =
      caiFuThreeProbeWeightedCrossedGram table weight
        ![second, first] := by
  simp [caiFuThreeProbeWeightedCrossedGram, Fin.sum_univ_two]
  ring

/-- A selected cube-menu connector is a bounded power of the one
original unary ratio. -/
theorem caiFuCubeWeight_eq_smallPower
    {K : Type} [Field K]
    (omega weight : K)
    (hweight : CaiFuCubeWeight omega weight) :
    ∃ power : Fin 3, weight = omega ^ power.val := by
  rcases hweight with h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by simpa using h⟩

/-- Convert any symmetric ordered binary table to its literal three
Hamming layers and apply the checked three-power GW selector. -/
theorem caiFuSymmetricBinaryRaw_threePower_hardEquations
    (P : Presentation 2)
    (binary : (Fin 2 → Fin 2) → P.K)
    (weight : P.K)
    (hsymmetric : binary ![0, 1] = binary ![1, 0])
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage binary))
    (hweight : weight ≠ 0) (hfourth : weight ^ 4 ≠ 1) :
    ∃ power : Fin 3,
      ¬ GuoWilliamsBinaryEasyEquations
        (binary ![0, 0])
        (binary ![0, 1] * weight ^ power.val)
        (binary ![1, 1] * weight ^ (2 * power.val)) := by
  let x := binary ![0, 0]
  let y := binary ![0, 1]
  let z := binary ![1, 1]
  have htable : binary =
      fun bits : Fin 2 → Fin 2 =>
        caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1) := by
    funext bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits]
    generalize hfirst : bits 0 = first
    generalize hsecond : bits 1 = second
    fin_cases first <;> fin_cases second
    · simp [caiFuSymmetricBinaryMatrix, x]
    · simp [caiFuSymmetricBinaryMatrix, y]
    · simpa [caiFuSymmetricBinaryMatrix, y] using hsymmetric.symm
    · simp [caiFuSymmetricBinaryMatrix, z]
  have hnotMatrix : ¬ FixedLanguageProductType P
      (SymPlGH.Problem.GraphMatrix.matrixLanguage
        (caiFuSymmetricBinaryMatrix x y z)) := by
    intro hproduct
    apply hnot
    rw [htable]
    exact hproduct
  exact caiFuSymmetricBinary_nonproduct_threePower_hardEquations
    P x y z weight hnotMatrix hweight hfourth

/-- On a symmetric source, the normalized middle contraction is the
same ordered binary as the normalized first contraction. -/
theorem caiFuSymmetricTernary_middle_eq_first
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (weight : P.K) :
    caiFuTernaryMiddleContraction P table weight =
      caiFuFirstUnaryContraction table weight := by
  have hraw := caiFuSymmetricTernary_rawMiddle_eq_first P table hsymmetric
    ![1, weight]
  funext bits
  have h := congrFun hraw bits
  have hcons (state : Fin 2) :
      Fin.cons state bits = ![state, bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  simpa [caiFuTernaryMiddleRawContraction,
    caiFuTernaryFirstRawContraction,
    caiFuTernaryMiddleContraction,
    caiFuFirstUnaryContraction, hcons] using h

/-- The normalized last contraction is likewise the first one. -/
theorem caiFuSymmetricTernary_last_eq_first
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (weight : P.K) :
    caiFuTernaryLastContraction P table weight =
      caiFuFirstUnaryContraction table weight := by
  have hraw := caiFuSymmetricTernary_rawLast_eq_first P table hsymmetric
    ![1, weight]
  funext bits
  have h := congrFun hraw bits
  have hcons (state : Fin 2) :
      Fin.cons state bits = ![state, bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  simpa [caiFuTernaryLastRawContraction,
    caiFuTernaryFirstRawContraction,
    caiFuTernaryLastContraction,
    caiFuFirstUnaryContraction, hcons] using h

/-- The three cube-root powers either give a non-product symmetric
binary by one unary contraction, or the checked Corollary 7.8
two-copy gadget gives a non-product symmetric weighted Gram binary.
This is an algebraic table outcome; the physical gadget realization
and source-paid compiler are separate. -/
theorem caiFuSymmetricTernary_cube_binaryOutcome
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    (∃ index : Fin 3,
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table
            (caiFuThreeCubeWeightAt omega index)))) ∨
    (∃ turns : Fin 3, ∃ weight : P.K,
      CaiFuCubeWeight omega weight ∧
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuThreeProbeWeightedCrossedGram
            (caiFuTernaryCyclicTurns turns table) weight))) := by
  by_cases hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table
            (caiFuThreeCubeWeightAt omega index)))
  · have hmiddle (index : Fin 3) :
        FixedLanguageProductType P
          (caiFuOneTableLanguage
            (caiFuTernaryMiddleContraction P table
              (caiFuThreeCubeWeightAt omega index))) := by
      rw [caiFuSymmetricTernary_middle_eq_first P table hsymmetric]
      exact hfirst index
    have hlast (index : Fin 3) :
        FixedLanguageProductType P
          (caiFuOneTableLanguage
            (caiFuTernaryLastContraction P table
              (caiFuThreeCubeWeightAt omega index))) := by
      rw [caiFuSymmetricTernary_last_eq_first P table hsymmetric]
      exact hfirst index
    let H := CaiFuThreeProbeCubeHypotheses.of_three_weights
      P table omega hpoly hnot hfirst hmiddle hlast
    obtain ⟨turns, _x, y, z, _hx, _hy, _hz, hweight,
      hgram⟩ := caiFuThreeProbe_cubeCor78_weightedBinary
        P table omega H
    exact Or.inr ⟨turns, y * z, hweight, hgram⟩
  · exact Or.inl (by simpa only [not_forall] using hfirst)

/-- The fourth-power exclusion removes the trivial root from a
third-order unary orbit, leaving Cai–Fu's primitive cube relation. -/
theorem caiFuCubePolynomial_of_thirdAndNotFourth
    {K : Type} [Field K]
    (omega : K) (hthird : omega ^ 3 = 1)
    (hfourth : omega ^ 4 ≠ 1) :
    omega ^ 2 + omega + 1 = 0 := by
  have hone : omega ≠ 1 := by
    intro h
    exact hfourth (by simp [h])
  have hfactor :
      (omega - 1) * (omega ^ 2 + omega + 1) =
        omega ^ 3 - 1 := by ring
  have hzero : (omega - 1) *
      (omega ^ 2 + omega + 1) = 0 := by
    rw [hfactor, hthird]
    ring
  exact (mul_eq_zero.mp hzero).resolve_left
    (sub_ne_zero.mpr hone)

/-- The cube-root branch also reaches a binary table outside the
GW 2.11 easy equations, by either a unary contraction or the exact
two-copy crossed Gram table. The disjunction records which local
gadget supplies that table and keeps the required source compiler
visible. -/
theorem caiFuSymmetricTernary_cube_GWBinaryEscape
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hweight : omega ≠ 0)
    (hthird : omega ^ 3 = 1)
    (hfourth : omega ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    (∃ firstPower : Fin 3, ∃ secondPower : Fin 3,
      let binary := caiFuFirstUnaryContraction table
        (caiFuThreeCubeWeightAt omega firstPower)
      ¬ GuoWilliamsBinaryEasyEquations
        (binary ![0, 0])
        (binary ![0, 1] * omega ^ secondPower.val)
        (binary ![1, 1] * omega ^ (2 * secondPower.val))) ∨
    (∃ turns : Fin 3, ∃ wireWeight : P.K,
      ∃ secondPower : Fin 3,
      let binary := caiFuThreeProbeWeightedCrossedGram
        (caiFuTernaryCyclicTurns turns table) wireWeight
      CaiFuCubeWeight omega wireWeight ∧
      ¬ GuoWilliamsBinaryEasyEquations
        (binary ![0, 0])
        (binary ![0, 1] * omega ^ secondPower.val)
        (binary ![1, 1] * omega ^ (2 * secondPower.val))) := by
  have hpoly := caiFuCubePolynomial_of_thirdAndNotFourth
    omega hthird hfourth
  rcases caiFuSymmetricTernary_cube_binaryOutcome
      P table omega hsymmetric hpoly hnot with
    ⟨firstPower, hbinary⟩ |
    ⟨turns, wireWeight, hmenu, hbinary⟩
  · let weight := caiFuThreeCubeWeightAt omega firstPower
    have hraw :
        caiFuFirstUnaryContraction table weight =
          caiFuTernaryFirstRawContraction table ![1, weight] := by
      funext bits
      have hcons (state : Fin 2) :
          Fin.cons state bits = ![state, bits 0, bits 1] := by
        funext port
        fin_cases port <;> rfl
      simp [caiFuFirstUnaryContraction,
        caiFuTernaryFirstRawContraction, hcons]
    have hbinarySymmetric :
        caiFuFirstUnaryContraction table weight ![0, 1] =
          caiFuFirstUnaryContraction table weight ![1, 0] := by
      rw [hraw]
      exact caiFuSymmetricTernary_firstRaw_symmetric
        P table hsymmetric ![1, weight] 0 1
    obtain ⟨secondPower, hescape⟩ :=
      caiFuSymmetricBinaryRaw_threePower_hardEquations
        P (caiFuFirstUnaryContraction table weight)
        omega hbinarySymmetric hbinary hweight hfourth
    exact Or.inl ⟨firstPower, secondPower, hescape⟩
  · have hbinarySymmetric :=
      caiFuThreeProbeWeightedCrossedGram_symmetric
        (caiFuTernaryCyclicTurns turns table)
        wireWeight 0 1
    obtain ⟨secondPower, hescape⟩ :=
      caiFuSymmetricBinaryRaw_threePower_hardEquations
        P (caiFuThreeProbeWeightedCrossedGram
          (caiFuTernaryCyclicTurns turns table)
          wireWeight) omega hbinarySymmetric hbinary
        hweight hfourth
    exact Or.inr ⟨turns, wireWeight, secondPower,
      hmenu, hescape⟩

/-- Complete algebraic symmetric ternary seed under the exact unary
condition used by Cai–Fu Theorem 3.11(A). One of two explicit local
table constructions, followed by at most two further unary leaves
per retained port, reaches the binary region outside GW 2.11's four
easy equations. No #P-hardness or encoded planar compiler is
inferred from the equation exclusion. -/
theorem caiFuSymmetricTernary_GWBinaryEscape
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hweight : weight ≠ 0)
    (hfourth : weight ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    (∃ firstPower : Fin 5, ∃ secondPower : Fin 3,
      let binary := caiFuTernaryFirstRawContraction table
        (caiFuPowerUnary 1 weight firstPower)
      ¬ GuoWilliamsBinaryEasyEquations
        (binary ![0, 0])
        (binary ![0, 1] * weight ^ secondPower.val)
        (binary ![1, 1] * weight ^ (2 * secondPower.val))) ∨
    (∃ turns : Fin 3, ∃ wireWeight : P.K,
      ∃ secondPower : Fin 3,
      let binary := caiFuThreeProbeWeightedCrossedGram
        (caiFuTernaryCyclicTurns turns table) wireWeight
      CaiFuCubeWeight weight wireWeight ∧
      ¬ GuoWilliamsBinaryEasyEquations
        (binary ![0, 0])
        (binary ![0, 1] * weight ^ secondPower.val)
        (binary ![1, 1] * weight ^ (2 * secondPower.val))) := by
  by_cases hthird : weight ^ 3 = 1
  · rcases caiFuSymmetricTernary_cube_GWBinaryEscape
      P table weight hsymmetric hweight hthird hfourth hnot with
      ⟨index, secondPower, hescape⟩ |
      ⟨turns, wireWeight, secondPower, hmenu, hescape⟩
    · let firstPower : Fin 5 :=
        ⟨index.val, by have := index.isLt; omega⟩
      have hpower : weight ^ firstPower.val =
          caiFuThreeCubeWeightAt weight index := by
        fin_cases index <;>
          simp [firstPower, caiFuThreeCubeWeightAt]
      have hraw :
          caiFuTernaryFirstRawContraction table
              (caiFuPowerUnary 1 weight firstPower) =
            caiFuFirstUnaryContraction table
              (caiFuThreeCubeWeightAt weight index) := by
        funext bits
        have hcons (state : Fin 2) :
            Fin.cons state bits = ![state, bits 0, bits 1] := by
          funext port
          fin_cases port <;> rfl
        simp [caiFuTernaryFirstRawContraction,
          caiFuPowerUnary, caiFuFirstUnaryContraction,
          hcons, hpower]
      refine Or.inl ⟨firstPower, secondPower, ?_⟩
      simpa only [hraw] using hescape
    · exact Or.inr ⟨turns, wireWeight, secondPower,
        hmenu, hescape⟩
  · exact Or.inl (caiFuSymmetricTernary_nonCube_GWBinaryEscape
      P table weight hsymmetric hweight hthird hfourth hnot)

end SymPlGH.Bridge
