module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerActualBinary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryUnaryDressing

/-!
# A symmetric ternary seed yields a binary seed at five unary powers

For a symmetric ternary table, the three port contractions by one
unary have the same ordered binary table. Thus the checked five-probe
product theorem needs only first-port contractions. The result below
isolates the finite-orbit algebra needed by the symmetric hardness
proof; its planar source compiler and the binary hardness theorem are
separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

private def symmetricSwap12 : Fin 3 ≃ Fin 3 where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by intro port; fin_cases port <;> rfl
  right_inv := by intro port; fin_cases port <;> rfl

/-- Contracting a symmetric ternary at its first port leaves the
second and third ports in symmetric matrix order. -/
theorem caiFuSymmetricTernary_firstRaw_symmetric
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (unary : Fin 2 → P.K)
    (first second : Fin 2) :
    caiFuTernaryFirstRawContraction table unary
        ![first, second] =
      caiFuTernaryFirstRawContraction table unary
        ![second, first] := by
  have hentry (state : Fin 2) :
      table ![state, second, first] =
        table ![state, first, second] := by
    have h := hsymmetric symmetricSwap12
      ![state, first, second]
    have hperm :
        (![state, first, second] ∘ symmetricSwap12) =
          ![state, second, first] := by
      funext port
      fin_cases port <;> rfl
    simpa only [hperm] using h
  simp only [caiFuTernaryFirstRawContraction]
  dsimp
  rw [hentry 0, hentry 1]

/-- Literal Hamming-layer matrix for the two retained ports. -/
theorem caiFuSymmetricTernary_firstRaw_layers
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (unary : Fin 2 → P.K)
    (first second : Fin 2) :
    caiFuTernaryFirstRawContraction table unary
        ![first, second] =
      caiFuSymmetricBinaryMatrix
        (caiFuTernaryFirstRawContraction table unary ![0, 0])
        (caiFuTernaryFirstRawContraction table unary ![0, 1])
        (caiFuTernaryFirstRawContraction table unary ![1, 1])
        first second := by
  fin_cases first <;> fin_cases second
  · simp [caiFuSymmetricBinaryMatrix]
  · simp [caiFuSymmetricBinaryMatrix]
  · simpa [caiFuSymmetricBinaryMatrix] using
      caiFuSymmetricTernary_firstRaw_symmetric
        P table hsymmetric unary 1 0
  · simp [caiFuSymmetricBinaryMatrix]

/-- For a symmetric ternary table, contracting the middle port agrees with contracting the first. -/
theorem caiFuSymmetricTernary_rawMiddle_eq_first
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (unary : Fin 2 → P.K) :
    caiFuTernaryMiddleRawContraction table unary =
      caiFuTernaryFirstRawContraction table unary := by
  funext bits
  have hentry (state : Fin 2) :
      table ![bits 0, state, bits 1] =
        table ![state, bits 0, bits 1] := by
    have h := hsymmetric caiFuTernarySwap01
      ![state, bits 0, bits 1]
    have hperm :
        (![state, bits 0, bits 1] ∘
            caiFuTernarySwap01) =
          ![bits 0, state, bits 1] := by
      funext port
      fin_cases port <;> rfl
    simpa only [hperm] using h
  simp only [caiFuTernaryMiddleRawContraction,
    caiFuTernaryFirstRawContraction, hentry]

/-- For a symmetric ternary table, contracting the last port agrees with contracting the first. -/
theorem caiFuSymmetricTernary_rawLast_eq_first
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (unary : Fin 2 → P.K) :
    caiFuTernaryLastRawContraction table unary =
      caiFuTernaryFirstRawContraction table unary := by
  funext bits
  have hentry (state : Fin 2) :
      table ![bits 0, bits 1, state] =
        table ![state, bits 0, bits 1] := by
    have h := hsymmetric caiFuTernaryLastFirst.symm
      ![bits 0, bits 1, state]
    have hperm :
        (![bits 0, bits 1, state] ∘
            caiFuTernaryLastFirst.symm) =
          ![state, bits 0, bits 1] := by
      funext port
      fin_cases port <;> rfl
    simpa only [hperm] using h.symm
  simp only [caiFuTernaryLastRawContraction,
    caiFuTernaryFirstRawContraction, hentry]

/-- Under the symmetric-seed fourth-power condition, the only
possible collision among the first five nonzero unary powers is the
primitive cube-root case. -/
theorem caiFuFivePowers_injective_of_not_cube_fourth
    {K : Type} [Field K]
    (weight : K) (hweight : weight ≠ 0)
    (hcube : weight ^ 3 ≠ 1)
    (hfourth : weight ^ 4 ≠ 1) :
    Function.Injective
      (fun index : Fin 5 => weight ^ index.val) := by
  rcases caiFuFivePowers_or_smallRoot weight hweight with
    hpower | hone | hminus | hcube' | hfourth'
  · exact hpower
  · exact False.elim (hfourth (by simp [hone]))
  · exact False.elim (hfourth (by rw [hminus]; ring))
  · exfalso
    apply hcube
    have hfactor :
        (weight - 1) * (weight ^ 2 + weight + 1) =
          weight ^ 3 - 1 := by ring
    have hzero : weight ^ 3 - 1 = 0 := by
      rw [← hfactor, hcube']
      ring
    exact sub_eq_zero.mp hzero
  · exfalso
    apply hfourth
    have hfactor :
        (weight ^ 2 - 1) * (weight ^ 2 + 1) =
          weight ^ 4 - 1 := by ring
    have hzero : weight ^ 4 - 1 = 0 := by
      rw [← hfactor, hfourth']
      ring
    exact sub_eq_zero.mp hzero

/-- Five pairwise independent unary vectors cannot all give
product-type first-port contractions of a symmetric non-product
ternary table. -/
theorem caiFuSymmetricTernary_fiveRaw_firstNonproduct
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 5 → Fin 2 → P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hindependent : ∀ i j : Fin 5, i ≠ j →
      unary i 0 * unary j 1 - unary i 1 * unary j 0 ≠ 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    ∃ index : Fin 5,
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction table
            (unary index))) := by
  by_contra hnone
  have hproducts (index : Fin 5) :
      CaiFuTernaryRawProducts P table (unary index) := by
    have hfirst : FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction table
            (unary index))) := by
      by_contra hfailed
      exact hnone ⟨index, hfailed⟩
    exact ⟨hfirst,
      (caiFuSymmetricTernary_rawMiddle_eq_first P table hsymmetric
        (unary index)) ▸ hfirst,
      (caiFuSymmetricTernary_rawLast_eq_first P table hsymmetric
        (unary index)) ▸ hfirst⟩
  exact hnot (caiFuTernary_fiveIndependentRawProbes_productType
    P table unary hindependent hproducts)

/-- Five distinct projective powers of one unary ratio yield a
symmetric non-product binary contraction at one first-port power.
The unary vectors are normalized; a named nonzero scalar is handled
by `caiFuPowerUnary` and the checked scale-reflection lemma. -/
theorem caiFuSymmetricTernary_fivePowers_firstNonproduct
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hpower : Function.Injective
      (fun index : Fin 5 => weight ^ index.val))
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    ∃ index : Fin 5,
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction table
            (caiFuPowerUnary 1 weight index))) := by
  exact caiFuSymmetricTernary_fiveRaw_firstNonproduct
    P table (fun index => caiFuPowerUnary 1 weight index)
    hsymmetric
    (caiFuPowerUnary_det_ne_zero weight (fun _ => 1)
      (by intro; exact one_ne_zero) hpower)
    hnot

/-- The non-cube-root branch of the symmetric ternary seed has a
non-product symmetric binary contraction at one of five powers of
its original projective unary. The remaining cube-root case is kept
separate. -/
theorem caiFuSymmetricTernary_nonCube_firstNonproduct
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hweight : weight ≠ 0)
    (hcube : weight ^ 3 ≠ 1)
    (hfourth : weight ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    ∃ index : Fin 5,
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction table
            (caiFuPowerUnary 1 weight index))) := by
  exact caiFuSymmetricTernary_fivePowers_firstNonproduct
    P table weight hsymmetric
    (caiFuFivePowers_injective_of_not_cube_fourth
      weight hweight hcube hfourth) hnot

/-- The non-cube-root ternary branch reaches the exact four-equation
binary hard region used by Guo–Williams Theorem 2.11. First choose
one non-product binary contraction among five unary powers; then
dress that binary by one of three further powers. Both choices are
bounded independently of the input size. -/
theorem caiFuSymmetricTernary_nonCube_GWBinaryEscape
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hweight : weight ≠ 0)
    (hcube : weight ^ 3 ≠ 1)
    (hfourth : weight ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    ∃ firstPower : Fin 5, ∃ secondPower : Fin 3,
      let binary := caiFuTernaryFirstRawContraction table
        (caiFuPowerUnary 1 weight firstPower)
      ¬ GuoWilliamsBinaryEasyEquations
        (binary ![0, 0])
        (binary ![0, 1] * weight ^ secondPower.val)
        (binary ![1, 1] * weight ^ (2 * secondPower.val)) := by
  obtain ⟨firstPower, hnonproduct⟩ :=
    caiFuSymmetricTernary_nonCube_firstNonproduct
      P table weight hsymmetric hweight hcube hfourth hnot
  let binary := caiFuTernaryFirstRawContraction table
    (caiFuPowerUnary 1 weight firstPower)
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
    exact caiFuSymmetricTernary_firstRaw_layers P table hsymmetric
      (caiFuPowerUnary 1 weight firstPower) (bits 0) (bits 1)
  have hnotMatrix : ¬ FixedLanguageProductType P
      (SymPlGH.Problem.GraphMatrix.matrixLanguage
        (caiFuSymmetricBinaryMatrix x y z)) := by
    intro hproduct
    apply hnonproduct
    change FixedLanguageProductType P
      (caiFuOneTableLanguage binary)
    rw [htable]
    exact hproduct
  obtain ⟨secondPower, hescape⟩ :=
    caiFuSymmetricBinary_nonproduct_threePower_hardEquations
      P x y z weight hnotMatrix hweight hfourth
  exact ⟨firstPower, secondPower, hescape⟩

end SymPlGH.Bridge
