module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryInversion

/-!
# Cai–Fu Theorem 3.5: lifting binary support to the whole block

The recovered two-slice table is supported only where the two
original contraction tables are supported. On an antipodal retained
block, its two possible values in each slice are exactly the binary
core entries read after contracting the other retained ports with
`[1,1]`. Diagonal or antidiagonal binary support therefore forces an
equality or disequality relation between the original port and the
retained anchor throughout the whole block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The full retained block table reconstructed from the two unary
contractions at the original port. -/
def caiFuRecoveredWholeBlock
    {K Port : Type} [Field K]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (originalBit : Fin 2)
    (bits : Port → Fin 2) : K :=
  if originalBit = 0 then
    caiFuRecoveredZeroSlice a b first second bits
  else caiFuRecoveredOneSlice a b first second bits

/-- The recovered table can be nonzero only at one of the two
support patterns of its input contractions. -/
theorem caiFuRecoveredWholeBlock_support
    {K Port : Type} [Field K]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (originalBit : Fin 2)
    (bits : Port → Fin 2)
    (hvalue : caiFuRecoveredWholeBlock
      a b first second originalBit bits ≠ 0) :
    bits = alpha ∨ bits = beta := by
  by_contra houtside
  have hfirst : first bits = 0 := by
    by_contra hnonzero
    exact houtside (hfirstSupport bits hnonzero)
  have hsecond : second bits = 0 := by
    by_contra hnonzero
    exact houtside (hsecondSupport bits hnonzero)
  apply hvalue
  simp [caiFuRecoveredWholeBlock,
    caiFuRecoveredZeroSlice, caiFuRecoveredOneSlice,
    hfirst, hsecond]

/-- At either antipodal assignment, recovering the full block and
then reading the anchor gives exactly the reconstructed binary core
from the two tail-contracted unary vectors. -/
theorem caiFuRecoveredWholeBlock_atAntipodes
    {K Port : Type} [Field K] [Fintype Port]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hanchor : alpha anchor ≠ beta anchor)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (originalBit : Fin 2) :
    caiFuRecoveredWholeBlock a b first second
        originalBit alpha =
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
        originalBit (alpha anchor) ∧
    caiFuRecoveredWholeBlock a b first second
        originalBit beta =
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
        originalBit (beta anchor) := by
  obtain ⟨hfirstAlpha, hfirstBeta⟩ :=
    caiFuFiniteBlockTailUnary_atAntipodes
      first alpha beta anchor hanchor hfirstSupport
  obtain ⟨hsecondAlpha, hsecondBeta⟩ :=
    caiFuFiniteBlockTailUnary_atAntipodes
      second alpha beta anchor hanchor hsecondSupport
  constructor
  · simp [caiFuRecoveredWholeBlock,
      caiFuRecoveredBinaryCore,
      caiFuRecoveredZeroSlice, caiFuRecoveredOneSlice,
      hfirstAlpha, hsecondAlpha]
  · simp [caiFuRecoveredWholeBlock,
      caiFuRecoveredBinaryCore,
      caiFuRecoveredZeroSlice, caiFuRecoveredOneSlice,
      hfirstBeta, hsecondBeta]

/-- A diagonal two-by-two table vanishes whenever its row and
column indices differ. -/
theorem caiFuDiagonalCore_zero_of_ne
    {K : Type} [Zero K]
    (core : Fin 2 → Fin 2 → K)
    (h01 : core 0 1 = 0)
    (h10 : core 1 0 = 0)
    (row column : Fin 2) (hne : row ≠ column) :
    core row column = 0 := by
  fin_cases row <;> fin_cases column <;>
    simp_all

/-- An antidiagonal two-by-two table vanishes whenever its row and
column indices agree. -/
theorem caiFuAntidiagonalCore_zero_of_eq
    {K : Type} [Zero K]
    (core : Fin 2 → Fin 2 → K)
    (h00 : core 0 0 = 0)
    (h11 : core 1 1 = 0)
    (row column : Fin 2) (heq : row = column) :
    core row column = 0 := by
  subst column
  fin_cases row <;> simp_all

/-- Diagonal binary support forces the recovered whole block to
obey equality between its original port and the retained anchor. -/
theorem caiFuRecoveredWholeBlock_diagonalSupport
    {K Port : Type} [Field K] [Fintype Port]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hanchor : alpha anchor ≠ beta anchor)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hdiagonal :
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 1 = 0 ∧
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 0 = 0)
    (originalBit : Fin 2)
    (bits : Port → Fin 2)
    (hvalue : caiFuRecoveredWholeBlock
      a b first second originalBit bits ≠ 0) :
    (bits = alpha ∨ bits = beta) ∧
      originalBit = bits anchor := by
  have hsupport := caiFuRecoveredWholeBlock_support
    a b first second alpha beta
    hfirstSupport hsecondSupport
      originalBit bits hvalue
  refine ⟨hsupport, ?_⟩
  by_contra hne
  rcases hsupport with hα | hβ
  · subst bits
    have hread :=
      (caiFuRecoveredWholeBlock_atAntipodes
        a b first second alpha beta anchor hanchor
        hfirstSupport hsecondSupport originalBit).1
    rw [hread] at hvalue
    exact hvalue (caiFuDiagonalCore_zero_of_ne
      _ hdiagonal.1 hdiagonal.2
      originalBit (alpha anchor) hne)
  · subst bits
    have hread :=
      (caiFuRecoveredWholeBlock_atAntipodes
        a b first second alpha beta anchor hanchor
        hfirstSupport hsecondSupport originalBit).2
    rw [hread] at hvalue
    exact hvalue (caiFuDiagonalCore_zero_of_ne
      _ hdiagonal.1 hdiagonal.2
      originalBit (beta anchor) hne)

/-- Antidiagonal binary support forces disequality between the
original port and the retained anchor on the entire recovered block. -/
theorem caiFuRecoveredWholeBlock_antidiagonalSupport
    {K Port : Type} [Field K] [Fintype Port]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hanchor : alpha anchor ≠ beta anchor)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hantidiagonal :
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 0 = 0 ∧
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 1 = 0)
    (originalBit : Fin 2)
    (bits : Port → Fin 2)
    (hvalue : caiFuRecoveredWholeBlock
      a b first second originalBit bits ≠ 0) :
    (bits = alpha ∨ bits = beta) ∧
      originalBit ≠ bits anchor := by
  have hsupport := caiFuRecoveredWholeBlock_support
    a b first second alpha beta
    hfirstSupport hsecondSupport
      originalBit bits hvalue
  refine ⟨hsupport, ?_⟩
  intro heq
  rcases hsupport with hα | hβ
  · subst bits
    have hread :=
      (caiFuRecoveredWholeBlock_atAntipodes
        a b first second alpha beta anchor hanchor
        hfirstSupport hsecondSupport originalBit).1
    rw [hread] at hvalue
    exact hvalue (caiFuAntidiagonalCore_zero_of_eq
      _ hantidiagonal.1 hantidiagonal.2
      originalBit (alpha anchor) heq)
  · subst bits
    have hread :=
      (caiFuRecoveredWholeBlock_atAntipodes
        a b first second alpha beta anchor hanchor
        hfirstSupport hsecondSupport originalBit).2
    rw [hread] at hvalue
    exact hvalue (caiFuAntidiagonalCore_zero_of_eq
      _ hantidiagonal.1 hantidiagonal.2
      originalBit (beta anchor) heq)

/-- Put the original port beside all retained block ports. -/
def caiFuWholeBlockPattern
    {Port : Type} (originalBit : Fin 2)
    (bits : Port → Fin 2) : Option Port → Fin 2
  | none => originalBit
  | some port => bits port

/-- Regard the recovered two-slice table as a signature on the
original port plus the entire retained block. -/
def caiFuRecoveredWholeSignature
    {K Port : Type} [Field K]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (assignment : Option Port → Fin 2) : K :=
  caiFuRecoveredWholeBlock a b first second
    (assignment none)
    (fun port => assignment (some port))

/-- On the two-element Boolean domain, two states different from
the same state are equal. -/
theorem caiFuFin2_eq_of_ne_ne
    (first middle last : Fin 2)
    (hfirst : first ≠ middle)
    (hlast : last ≠ middle) :
    first = last := by
  fin_cases first <;> fin_cases middle <;>
    fin_cases last <;> simp_all

/-- A diagonal recovered binary core gives an explicit antipodal
support pair on the original port and every retained block port. -/
theorem caiFuRecoveredWholeSignature_diagonalAntipodalSupport
    {K Port : Type} [Field K] [Fintype Port]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hdiagonal :
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 1 = 0 ∧
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 0 = 0) :
    ∃ firstPattern secondPattern : Option Port → Fin 2,
      (∀ port, firstPattern port ≠ secondPattern port) ∧
      (∀ assignment,
        caiFuRecoveredWholeSignature
          a b first second assignment ≠ 0 →
          assignment = firstPattern ∨
            assignment = secondPattern) := by
  let firstPattern :=
    caiFuWholeBlockPattern (alpha anchor) alpha
  let secondPattern :=
    caiFuWholeBlockPattern (beta anchor) beta
  refine ⟨firstPattern, secondPattern, ?_, ?_⟩
  · intro port
    cases port with
    | none => exact hantipodal anchor
    | some port => exact hantipodal port
  · intro assignment hvalue
    have h := caiFuRecoveredWholeBlock_diagonalSupport
      a b first second alpha beta anchor
      (hantipodal anchor)
      hfirstSupport hsecondSupport hdiagonal
      (assignment none)
      (fun port => assignment (some port)) hvalue
    rcases h.1 with hα | hβ
    · left
      have hroot : assignment none = alpha anchor := by
        exact h.2.trans (congrFun hα anchor)
      funext port
      cases port with
      | none => exact hroot
      | some port =>
          exact congrFun hα port
    · right
      have hroot : assignment none = beta anchor := by
        exact h.2.trans (congrFun hβ anchor)
      funext port
      cases port with
      | none => exact hroot
      | some port =>
          exact congrFun hβ port

/-- An antidiagonal recovered binary core gives the other explicit
antipodal pair: the original bit is opposite the retained anchor. -/
theorem caiFuRecoveredWholeSignature_antidiagonalAntipodalSupport
    {K Port : Type} [Field K] [Fintype Port]
    (a b : K)
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hantidiagonal :
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          0 0 = 0 ∧
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary first anchor 1)
        (caiFuFiniteBlockTailUnary second anchor 1)
          1 1 = 0) :
    ∃ firstPattern secondPattern : Option Port → Fin 2,
      (∀ port, firstPattern port ≠ secondPattern port) ∧
      (∀ assignment,
        caiFuRecoveredWholeSignature
          a b first second assignment ≠ 0 →
          assignment = firstPattern ∨
            assignment = secondPattern) := by
  let firstPattern :=
    caiFuWholeBlockPattern (beta anchor) alpha
  let secondPattern :=
    caiFuWholeBlockPattern (alpha anchor) beta
  refine ⟨firstPattern, secondPattern, ?_, ?_⟩
  · intro port
    cases port with
    | none => exact (hantipodal anchor).symm
    | some port => exact hantipodal port
  · intro assignment hvalue
    have h := caiFuRecoveredWholeBlock_antidiagonalSupport
      a b first second alpha beta anchor
      (hantipodal anchor)
      hfirstSupport hsecondSupport hantidiagonal
      (assignment none)
      (fun port => assignment (some port)) hvalue
    rcases h.1 with hα | hβ
    · left
      have hroot : assignment none = beta anchor :=
        caiFuFin2_eq_of_ne_ne
          (assignment none) (alpha anchor)
          (beta anchor)
          (by
            have hnot := h.2
            rw [congrFun hα anchor] at hnot
            exact hnot)
          (hantipodal anchor).symm
      funext port
      cases port with
      | none => exact hroot
      | some port => exact congrFun hα port
    · right
      have hroot : assignment none = alpha anchor :=
        caiFuFin2_eq_of_ne_ne
          (assignment none) (beta anchor)
          (alpha anchor)
          (by
            have hnot := h.2
            rw [congrFun hβ anchor] at hnot
            exact hnot)
          (hantipodal anchor)
      funext port
      cases port with
      | none => exact hroot
      | some port => exact congrFun hβ port

end SymPlGH.Bridge
