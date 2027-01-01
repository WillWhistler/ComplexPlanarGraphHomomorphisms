module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbePairProductGraph
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCubeWeights

/-!
# Two determinant roots in the connected three-probe branch

Once the antipodal pair-product graph is connected, the linear
coefficient of each port's determinant pencil vanishes. Two roots
with different squares then force the polynomial to vanish at
every weight. The checked three-root Lemma 7.3 turns this into
product type, contradicting a non-product source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K]

/-- Every normalized weight in the cube-root menu has cube one. -/
theorem caiFuCubeWeight_pow_three
    (omega weight : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hweight : CaiFuCubeWeight omega weight) :
    weight ^ 3 = 1 := by
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  rcases hweight with h | h | h
  · rw [h]
    ring
  · rw [h]
    exact hthree
  · rw [h]
    calc
      (omega ^ 2) ^ 3 = (omega ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hthree]; ring

/-- Squaring is injective on the three cube-root menu weights. -/
theorem caiFuCubeWeight_square_injective
    (omega first second : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hfirst : CaiFuCubeWeight omega first)
    (hsecond : CaiFuCubeWeight omega second)
    (hne : first ≠ second) :
    first ^ 2 ≠ second ^ 2 := by
  intro hsq
  have hfirstCube :=
    caiFuCubeWeight_pow_three omega first hpoly hfirst
  have hsecondCube :=
    caiFuCubeWeight_pow_three omega second hpoly hsecond
  have hsecondNonzero :=
    caiFuCubeWeight_ne_zero omega second hpoly hsecond
  have hprod :
      (first - second) * second ^ 2 = 0 := by
    calc
      (first - second) * second ^ 2 =
          first * second ^ 2 - second ^ 3 := by ring
      _ = first * first ^ 2 - second ^ 3 := by
        rw [hsq]
      _ = first ^ 3 - second ^ 3 := by ring
      _ = 0 := by rw [hfirstCube, hsecondCube]; ring
  have heq : first = second := by
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_right
        (pow_ne_zero 2 hsecondNonzero))
  exact hne heq

/-- A quadratic with zero linear coefficient and two roots of
different squares vanishes identically. -/
theorem caiFuQuadratic_zeroLinear_twoSquareRoots
    (constant quadratic a b : K)
    (hsquare : a ^ 2 ≠ b ^ 2)
    (ha : constant + quadratic * a ^ 2 = 0)
    (hb : constant + quadratic * b ^ 2 = 0) :
    constant = 0 ∧ quadratic = 0 := by
  have hQprod : quadratic * (a ^ 2 - b ^ 2) = 0 := by
    linear_combination ha - hb
  have hQ : quadratic = 0 :=
    (mul_eq_zero.mp hQprod).resolve_right
      (sub_ne_zero.mpr hsquare)
  have hC : constant = 0 := by
    simpa [hQ] using ha
  exact ⟨hC, hQ⟩

/-- Two determinant roots at different squared weights, together
with equal antipodal pair products, force every first-port
determinant to vanish. -/
theorem caiFuThreeProbe_firstDet_all_of_pairs_twoRoots
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K)
    (hall :
      table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 0, 1] * table ![1, 1, 0] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 0] * table ![1, 0, 1] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 1] * table ![1, 0, 0])
    (hsquare : a ^ 2 ≠ b ^ 2)
    (ha : caiFuTernaryFirstDet table a = 0)
    (hb : caiFuTernaryFirstDet table b = 0) :
    ∀ weight : P.K,
      caiFuTernaryFirstDet table weight = 0 := by
  have hlinear : caiFuTernaryFirstDetCoeff1 table = 0 :=
    caiFuThreeProbe_firstDetLinear_zero_of_pairs P table hall
  have hqa := caiFuTernaryFirstDet_quadratic table a
  have hqb := caiFuTernaryFirstDet_quadratic table b
  rw [hlinear, zero_mul, add_zero] at hqa hqb
  have hzero := caiFuQuadratic_zeroLinear_twoSquareRoots
    (caiFuTernaryFirstDetCoeff0 table)
    (caiFuTernaryFirstDetCoeff2 table)
    a b hsquare (hqa.symm.trans ha) (hqb.symm.trans hb)
  intro weight
  rw [caiFuTernaryFirstDet_quadratic,
    hzero.1, hlinear, hzero.2]
  ring

/-- In the connected branch, two first-port determinant probes
from the three cube-root menu contradict a non-product source. -/
theorem caiFuThreeProbe_first_twoCubeDets_absurd
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (weight : Fin 3 → P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hweight : ∀ i : Fin 3,
      CaiFuCubeWeight omega (weight i))
    (hinjective : Function.Injective weight)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hall :
      table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 0, 1] * table ![1, 1, 0] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 0] * table ![1, 0, 1] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 1] * table ![1, 0, 0])
    (hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table (weight index))))
    (hmiddle : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table (weight index))))
    (hlast : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table (weight index))))
    (i j : Fin 3) (hij : i ≠ j)
    (hdetI : caiFuTernaryFirstDet table (weight i) = 0)
    (hdetJ : caiFuTernaryFirstDet table (weight j) = 0) :
    False := by
  have hneq : weight i ≠ weight j :=
    fun h => hij (hinjective h)
  have hsq : (weight i) ^ 2 ≠ (weight j) ^ 2 :=
    caiFuCubeWeight_square_injective
      omega (weight i) (weight j)
      hpoly (hweight i) (hweight j) hneq
  have hdetAll := caiFuThreeProbe_firstDet_all_of_pairs_twoRoots
    P table (weight i) (weight j) hall hsq hdetI hdetJ
  have h01 : weight 0 ≠ weight 1 :=
    fun h => (show (0 : Fin 3) ≠ 1 by decide) (hinjective h)
  have h02 : weight 0 ≠ weight 2 :=
    fun h => (show (0 : Fin 3) ≠ 2 by decide) (hinjective h)
  have h12 : weight 1 ≠ weight 2 :=
    fun h => (show (1 : Fin 3) ≠ 2 by decide) (hinjective h)
  exact hnot (caiFuTernaryFirstDet_threeWeights_productType
    P table (weight 0) (weight 1) (weight 2)
    h01 h02 h12
    (hdetAll (weight 0))
    (hdetAll (weight 1))
    (hdetAll (weight 2))
    (hfirst 0) (hfirst 1)
    (hlast 0) (hlast 1)
    (hmiddle 0) (hmiddle 1))

/-- The connected two-determinant contradiction at the middle
ordered port, transported through the first/middle swap. -/
theorem caiFuThreeProbe_middle_twoCubeDets_absurd
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (weight : Fin 3 → P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hweight : ∀ i : Fin 3,
      CaiFuCubeWeight omega (weight i))
    (hinjective : Function.Injective weight)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hall :
      table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 0, 1] * table ![1, 1, 0] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 0] * table ![1, 0, 1] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 1] * table ![1, 0, 0])
    (hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table (weight index))))
    (hmiddle : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table (weight index))))
    (hlast : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table (weight index))))
    (i j : Fin 3) (hij : i ≠ j)
    (hdetI : caiFuTernaryMiddleDet P table (weight i) = 0)
    (hdetJ : caiFuTernaryMiddleDet P table (weight j) = 0) :
    False := by
  let permuted :=
    caiFuTernaryPermute caiFuTernarySwap01 table
  have hnot' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage permuted) := by
    intro h
    exact hnot ((caiFuTernaryPermute_productType_iff
      P caiFuTernarySwap01 table).mp h)
  have hall' := caiFuThreeProbe_allPairs_swap01 P table hall
  have hfirst' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction
            permuted (weight index))) := by
    rw [caiFuTernarySwap01_firstContraction]
    exact hmiddle index
  have hmiddle' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction
            P permuted (weight index))) := by
    rw [caiFuTernarySwap01_middleContraction]
    exact hfirst index
  have hlast' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction
            P permuted (weight index))) := by
    rw [caiFuTernarySwap01_lastContraction]
    exact caiFuBinaryTranspose_productType P _ (hlast index)
  exact caiFuThreeProbe_first_twoCubeDets_absurd
    P permuted omega weight hpoly hweight
    hinjective hnot' hall'
    hfirst' hmiddle' hlast'
    i j hij hdetI hdetJ

/-- The connected two-determinant contradiction at the last
ordered port, using the cyclic permutation that puts it first. -/
theorem caiFuThreeProbe_last_twoCubeDets_absurd
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (weight : Fin 3 → P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hweight : ∀ i : Fin 3,
      CaiFuCubeWeight omega (weight i))
    (hinjective : Function.Injective weight)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hall :
      table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 0, 1] * table ![1, 1, 0] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 0] * table ![1, 0, 1] ∧
        table ![0, 0, 0] * table ![1, 1, 1] =
          table ![0, 1, 1] * table ![1, 0, 0])
    (hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table (weight index))))
    (hmiddle : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table (weight index))))
    (hlast : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table (weight index))))
    (i j : Fin 3) (hij : i ≠ j)
    (hdetI : caiFuTernaryLastDet P table (weight i) = 0)
    (hdetJ : caiFuTernaryLastDet P table (weight j) = 0) :
    False := by
  let permuted :=
    caiFuTernaryPermute caiFuTernaryLastFirst table
  have hnot' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage permuted) := by
    intro h
    exact hnot ((caiFuTernaryPermute_productType_iff
      P caiFuTernaryLastFirst table).mp h)
  have hall' := caiFuThreeProbe_allPairs_lastFirst P table hall
  have hfirst' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction
            permuted (weight index))) := by
    rw [caiFuTernaryLastFirst_firstContraction]
    exact hlast index
  have hmiddle' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction
            P permuted (weight index))) := by
    rw [caiFuTernaryLastFirst_middleContraction]
    exact caiFuBinaryTranspose_productType P _ (hfirst index)
  have hlast' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction
            P permuted (weight index))) := by
    rw [caiFuTernaryLastFirst_lastContraction]
    exact caiFuBinaryTranspose_productType P _ (hmiddle index)
  exact caiFuThreeProbe_first_twoCubeDets_absurd
    P permuted omega weight hpoly hweight
    hinjective hnot' hall'
    hfirst' hmiddle' hlast'
    i j hij hdetI hdetJ

end SymPlGH.Bridge
