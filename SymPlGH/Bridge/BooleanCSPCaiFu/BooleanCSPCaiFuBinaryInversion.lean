module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRetainedBinaryExtraction
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion

/-!
# Cai–Fu Theorem 3.5: two-unary inversion

The contractions against `[1,a]` and `[1,b]` recover the two slices
of the original port by the invertible two-by-two system in equations
(3.11)–(3.13). The recovered slices stay independent when the two
contractions are independent. For a retained Boolean port this gives
the ordered binary table used in the final product-type case split.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Slice at original bit zero recovered from the two normalized
unary contractions. -/
def caiFuRecoveredZeroSlice
    {K I : Type} [Field K]
    (a b : K) (first second : I → K) (i : I) : K :=
  (b * first i - a * second i) / (b - a)

/-- Slice at original bit one recovered from the same contractions. -/
def caiFuRecoveredOneSlice
    {K I : Type} [Field K]
    (a b : K) (first second : I → K) (i : I) : K :=
  (second i - first i) / (b - a)

/-- A pair of independent contractions yields two independent
recovered slices because the two distinct unary weights make the
change of basis invertible. -/
theorem caiFuRecoveredSlices_independent
    {K I : Type} [Field K]
    (a b : K) (hab : a ≠ b)
    (first second : I → K)
    (hindependent :
      CaiFuTablePairIndependent first second) :
    CaiFuTablePairIndependent
      (caiFuRecoveredZeroSlice a b first second)
      (caiFuRecoveredOneSlice a b first second) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  intro x y hrelation
  have hcoeff :
      b * x - y = 0 ∧ y - a * x = 0 := by
    apply hindependent (b * x - y) (y - a * x)
    intro i
    have h := hrelation i
    dsimp [caiFuRecoveredZeroSlice,
      caiFuRecoveredOneSlice] at h
    have hscaled := congrArg (fun value : K =>
      (b - a) * value) h
    field_simp [hba] at hscaled
    linear_combination hscaled
  have hxScaled : (b - a) * x = 0 := by
    linear_combination hcoeff.1 + hcoeff.2
  have hx : x = 0 :=
    (mul_eq_zero.mp hxScaled).resolve_left hba
  have hy : y = 0 := by
    simpa [hx] using hcoeff.2
  exact ⟨hx, hy⟩

/-- The ordered binary table reconstructed from two unary
contractions on one retained Boolean port. -/
def caiFuRecoveredBinaryCore
    {K : Type} [Field K]
    (a b : K) (first second : Fin 2 → K)
    (originalBit retainedBit : Fin 2) : K :=
  if originalBit = 0 then
    caiFuRecoveredZeroSlice a b first second retainedBit
  else caiFuRecoveredOneSlice a b first second retainedBit

/-- The recovered binary core at `0` is the recovered zero slice. -/
@[simp] theorem caiFuRecoveredBinaryCore_zero
    {K : Type} [Field K]
    (a b : K) (first second : Fin 2 → K)
    (retainedBit : Fin 2) :
    caiFuRecoveredBinaryCore a b first second
      0 retainedBit =
        caiFuRecoveredZeroSlice a b first second
          retainedBit := by
  simp [caiFuRecoveredBinaryCore]

/-- The recovered binary core at `1` is the recovered one slice. -/
@[simp] theorem caiFuRecoveredBinaryCore_one
    {K : Type} [Field K]
    (a b : K) (first second : Fin 2 → K)
    (retainedBit : Fin 2) :
    caiFuRecoveredBinaryCore a b first second
      1 retainedBit =
        caiFuRecoveredOneSlice a b first second
          retainedBit := by
  simp [caiFuRecoveredBinaryCore]

/-- The reconstructed binary table has independent rows whenever
the two unary contractions at the retained port are independent. -/
theorem caiFuRecoveredBinaryCore_rowsIndependent
    {K : Type} [Field K]
    (a b : K) (hab : a ≠ b)
    (first second : Fin 2 → K)
    (hindependent :
      CaiFuTablePairIndependent first second) :
    CaiFuTablePairIndependent
      (caiFuRecoveredBinaryCore a b first second 0)
      (caiFuRecoveredBinaryCore a b first second 1) := by
  change CaiFuTablePairIndependent
    (caiFuRecoveredZeroSlice a b first second)
    (caiFuRecoveredOneSlice a b first second)
  exact caiFuRecoveredSlices_independent
    a b hab first second hindependent

/-- The inversion recovers an actual ordered binary table whose
`[1,a]` and `[1,b]` contractions are the supplied unary rows. -/
theorem caiFuRecoveredBinaryCore_of_contractions
    {K : Type} [Field K]
    (a b : K) (hab : a ≠ b)
    (matrix : Fin 2 → Fin 2 → K)
    (first second : Fin 2 → K)
    (hfirst : ∀ state,
      first state = matrix 0 state +
        a * matrix 1 state)
    (hsecond : ∀ state,
      second state = matrix 0 state +
        b * matrix 1 state)
    (originalBit retainedBit : Fin 2) :
    caiFuRecoveredBinaryCore a b first second
        originalBit retainedBit =
      matrix originalBit retainedBit := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  fin_cases originalBit
  · change caiFuRecoveredBinaryCore a b first second
      0 retainedBit = matrix 0 retainedBit
    simp only [caiFuRecoveredBinaryCore_zero,
      caiFuRecoveredZeroSlice]
    rw [hfirst retainedBit, hsecond retainedBit]
    field_simp
    ring
  · change caiFuRecoveredBinaryCore a b first second
      1 retainedBit = matrix 1 retainedBit
    simp only [caiFuRecoveredBinaryCore_one,
      caiFuRecoveredOneSlice]
    rw [hfirst retainedBit, hsecond retainedBit]
    field_simp
    ring

/-- An independent pair of rows excludes the outer-product case
of the checked Boolean binary product-type criterion. Hence any
product-type binary core must have diagonal or antidiagonal support. -/
theorem caiFuIndependentBinaryCriterion_supportCases
    (P : SymPlGH.Statement.Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (hrows : CaiFuTablePairIndependent
      (matrix 0) (matrix 1))
    (hproduct : BinaryProductTypeCriterion P matrix) :
    (matrix 0 1 = 0 ∧ matrix 1 0 = 0) ∨
      (matrix 0 0 = 0 ∧ matrix 1 1 = 0) := by
  rcases hproduct with ⟨left, right, houter⟩ | hdiag | hanti
  · have hcoeff := hrows (left 1) (-left 0)
      (by
        intro state
        rw [houter 0 state, houter 1 state]
        ring)
    have hleftZero : left 0 = 0 := by
      simpa using hcoeff.2
    have hrowZero : ∀ state, matrix 0 state = 0 := by
      intro state
      simp [houter 0 state, hleftZero]
    have hbad := hrows 1 0 (by
      intro state
      simp [hrowZero state])
    exact False.elim (one_ne_zero hbad.1)
  · exact Or.inl hdiag
  · exact Or.inr hanti

/-- At fixed presentation, an independent binary product-type table
is supported on one of the two generalized-equality patterns. -/
theorem caiFuIndependentBinaryProductType_supportCases
    (P : SymPlGH.Statement.Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (hrows : CaiFuTablePairIndependent
      (matrix 0) (matrix 1))
    (hproduct : SymPlGH.Bridge.FixedLanguageProductType
      P (SymPlGH.Problem.GraphMatrix.matrixLanguage matrix)) :
    (matrix 0 1 = 0 ∧ matrix 1 0 = 0) ∨
      (matrix 0 0 = 0 ∧ matrix 1 1 = 0) := by
  exact caiFuIndependentBinaryCriterion_supportCases
    P matrix hrows
    (binaryProductTypeCriterion_of_member P matrix hproduct)

end SymPlGH.Bridge
