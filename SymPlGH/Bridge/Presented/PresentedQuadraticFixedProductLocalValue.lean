module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalNetwork

/-!
# Multiplication of local quadratic coordinate words

The ordered coefficient-word formula is a product of unary self terms
and strict-upper polarization terms. This file isolates its algebraic
product law before connecting the printed local packet table to the
costed coefficient-word evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

/-- Ordered strict-upper pairs of physical coefficient positions. -/
def fixedProductQuadraticStrictPairs
    (coefficients : List ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let indexed := quadraticIndexedCoefficients coefficients
  (indexed.flatMap fun left =>
      indexed.map fun right => (left, right)).filter
    (fun pair => decide (pair.1.1 < pair.2.1))

/-- The mathematical field polynomial encoded by the unary phases
and the full ordered polarization function. -/
def fixedProductQuadraticPolynomial
    {K : Type*} [CommMonoid K]
    (coefficients : List ℕ)
    (phase : ℕ → K) (polar : ℕ → ℕ → K) : K :=
  ((quadraticIndexedCoefficients coefficients).map fun entry =>
    phase entry.1 ^ entry.2 *
      polar entry.1 entry.1 ^ entry.2.choose 2).prod *
  ((fixedProductQuadraticStrictPairs coefficients).map fun pair =>
    polar pair.1.1 pair.2.1 ^
      (pair.1.2 * pair.2.2)).prod

/-- On a canonical word, the paid field evaluator implements
the same explicit unary/self/cross polynomial. -/
theorem fieldQuadraticCoefficientWordProgram_eq_polynomial
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (coefficients : List ℕ)
    (phases : List P.K) (polarRows : List (List P.K))
    (hcanonical : ∀ value ∈ coefficients, value < modulus) :
    (P.fieldQuadraticCoefficientWordProgram modulus).run
        (coefficients, (phases, polarRows)) =
      fixedProductQuadraticPolynomial coefficients
        (fun i => phases[i]?.getD 1)
        (fun i j =>
          ((polarRows[i]?.getD [])[j]?).getD 1) := by
  rw [P.fieldQuadraticCoefficientWordProgram_exact
    modulus coefficients phases polarRows hcanonical]
  simp only [fixedProductQuadraticPolynomial,
    fixedProductQuadraticStrictPairs,
    quadraticWordSelfPackets,
    quadraticWordCrossPackets,
    quadraticCyclicFieldValue, List.map_map]
  rfl

/-- A canonical physical fixed-product word satisfies the empty
common-modulus system, including the declared width and every
coefficient bound. -/
theorem FixedAffineProductPresentation.physical_emptySystemSolution
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d edgeCount width : ℕ}
    (basis : Fin d ≃ G)
    (assignment : Fin edgeCount → Fin d)
    (hwidth : width = edgeCount * C.factorCount) :
    SystemSolution C.commonModulus (width, [])
      (C.encodeLabelWord basis
        (List.ofFn fun edge => (assignment edge).val)) := by
  refine ⟨⟨C.commonPositive, by simp⟩, ?_, ?_, by simp⟩
  · simpa [hwidth] using
      C.encodeLabelWord_typed_length basis assignment
  · intro value hvalue
    rw [C.encodeLabelWord_typed] at hvalue
    obtain ⟨row, hrow, hval⟩ :=
      List.mem_flatten.mp hvalue
    obtain ⟨edge, _, rfl⟩ := List.mem_ofFn.mp hrow
    unfold FixedAffineProductPresentation.stateRow at hval
    obtain ⟨factor, rfl⟩ := List.mem_ofFn.mp hval
    exact C.encodedCoordinate_lt _ _

/-- Exact local-factor semantics: each local packet contributes its
own affine support test, scalar and fixed-field quadratic word. -/
noncomputable def FixedAffineProductPresentation.fixedProductLocalNetworkValue
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (P : Presentation d)
    (basis : Fin d ≃ G)
    (input : FixedProductLocalQuadraticNetworkWord P) : P.K :=
  ∑ assignment : Fin input.1 → Fin d,
    let word := C.encodeLabelWord basis
      (List.ofFn fun edge => (assignment edge).val)
    (input.2.2.map fun packet =>
      if SystemSolution C.commonModulus
          (input.2.1, packet.1) word then
        packet.2.1 *
          (P.fieldQuadraticCoefficientWordProgram
            C.commonModulus).run
              (word, (packet.2.2.1, packet.2.2.2))
      else 0).prod

/-- A local normalized phase certificate is stated on the *actual*
global affine Smith coset. No local solver or independent local coset
choice is needed. -/
def FixedProductLocalPacketNormalizedPhase
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (embedding : P.K →+* ℂ)
    (packet : FixedProductLocalQuadraticPacket P)
    (coset : CosetWord)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ) :
    Prop :=
  ∀ kernel : (cosetTypedGeneratorHom modulus coset).range,
    embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        ((List.ofFn fun i : Fin coset.1 =>
            (cosetTypedVector modulus coset.1 coset.2.1 i +
              kernel.val i).val),
          (packet.2.2.1, packet.2.2.2))) =
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, (packet.2.2.1, packet.2.2.2))) *
        phase kernel

/-- Source-facing local gauge contract. Every local packet only needs
its normalized quadratic phase law on each successful *global*
support coset. The global easy predicate follows from packet assembly
and product closure. -/
def FixedAffineProductPresentation.FixedProductLocalNetworkEasy
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (input : FixedProductLocalQuadraticNetworkWord P) : Prop :=
  ∀ coset : CosetWord,
    (fixedCyclicQuadraticSupportProgram P C.commonModulus
      C.commonPositive).run
        (C.liftQuadraticNetwork
          (fixedProductLocalAssembledNetwork input)) =
          some coset →
    ∀ packet ∈ input.2.2,
      ∃ phase :
          (cosetTypedGeneratorHom C.commonModulus coset).range → ℂ,
        FixedProductLocalPacketNormalizedPhase P
          C.commonModulus embedding packet coset phase ∧
        GroupCopyQuadraticPhase
          (cosetTypedGeneratorHom C.commonModulus coset).range
          phase

/-- The local-packet evaluator applies the complete fixed-group
radical/primary machine after the source-paid local aggregation. Its
return value stays in the original presented field. -/
noncomputable def FixedAffineProductPresentation.fixedProductLocalExtensionValueProgram
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (P Q : Presentation d)
    [BEq Q.K] [LawfulBEq Q.K] [DecidableEq Q.K]
    (old : P.K →ₐ[ℚ] Q.K)
    (root : Q.K)
    (bounds : (p : C.commonModulus.primeFactors) →
      List (ℕ × ℕ)) :
    Program (FixedProductLocalQuadraticNetworkWord P) P.K
      (fixedProductLocalQuadraticNetworkEncoding P)
      P.bitEncoding :=
  (C.fixedProductQuadraticExtensionValueProgram P Q old
    root bounds).comp
      (fixedProductLocalAssembledNetworkProgram P)

/-- The local extension value program computes the quadratic extension value. -/
@[simp] theorem FixedAffineProductPresentation.fixedProductLocalExtensionValueProgram_run
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    {d : ℕ} (P Q : Presentation d)
    [BEq Q.K] [LawfulBEq Q.K] [DecidableEq Q.K]
    (old : P.K →ₐ[ℚ] Q.K)
    (root : Q.K)
    (bounds : (p : C.commonModulus.primeFactors) →
      List (ℕ × ℕ))
    (input : FixedProductLocalQuadraticNetworkWord P) :
    (C.fixedProductLocalExtensionValueProgram P Q old
      root bounds).run input =
      (C.fixedProductQuadraticExtensionValueProgram P Q old
        root bounds).run
        (fixedProductLocalAssembledNetwork input) := by
  simp [fixedProductLocalExtensionValueProgram]

end SymPlGH.Bridge
