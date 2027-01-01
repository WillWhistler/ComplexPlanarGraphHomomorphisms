module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicRootAcceptance

/-!
# Exact fixed-cyclic affine-coset quadratic evaluator

The source predicate states that the normalized phase on any feasible
Smith support is quadratic. The fixed-root, fixed-cap standard-TM2
program then evaluates every such input exactly. Affine infeasibility,
zero offset phase, and nontrivial radical character are included.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity
open FiniteNetworkCyclicSmith
open scoped Classical

/-- A generic fixed-cyclic source is quadratic on every feasible
affine Smith coset. The pointwise source law is about its actual
coefficient table, not an assumed global sum value. -/
def FixedCyclicQuadraticNetworkEasy
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ) (hpositive : 0 < modulus)
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P) : Prop :=
  ∀ coset : CosetWord,
    (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset →
      ∃ phase : (cosetTypedGeneratorHom modulus coset).range → ℂ,
        FixedCyclicCosetNormalizedPhase P modulus
          embedding input coset phase ∧
        GroupCopyQuadraticPhase
          (cosetTypedGeneratorHom modulus coset).range phase

/-- Exact value of the actual source-paid standard-TM2 program on
every fixed-cyclic quadratic network, including all zero branches.
The caps and primitive root are fixed before the input is read. -/
theorem fixedCyclicQuadraticSourcePacket_exact_of_easy
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (modulus : ℕ) (hpositive : 0 < modulus)
    [NeZero modulus]
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
    (embedding : P.K →+* ℂ)
    (bounds : (p : modulus.primeFactors) → List (ℕ × ℕ))
    (hcap : FixedGroupQuadraticCapsExact P modulus
      (fun p => root ^ (modulus /
        (p.val ^ modulus.factorization p.val)))
      bounds embedding)
    (input : FixedCyclicQuadraticNetworkWord P)
    (heasy : FixedCyclicQuadraticNetworkEasy P modulus
      hpositive embedding input) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticSourcePacket P modulus hpositive root)
      (fun p => root ^ (modulus /
        (p.val ^ modulus.factorization p.val)))
      bounds).run input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  cases hsolve : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input with
  | none =>
      exact fixedCyclicQuadraticSourcePacket_noSupport_value
        P modulus hpositive root
        (fun p => root ^ (modulus /
          (p.val ^ modulus.factorization p.val)))
        bounds input hsolve
  | some coset =>
      obtain ⟨phase, hnormalized, hquad⟩ :=
        heasy coset hsolve
      let K := (cosetTypedGeneratorHom modulus coset).range
      let : Finite K := inferInstance
      let : Fintype (K ⧸ hquad.radical) :=
        Fintype.ofFinite _
      let : ∀ p : modulus.primeFactors,
          Fintype (AddCommGroup.primaryComponent
            (K ⧸ hquad.radical) p.val) :=
        fun _ => Fintype.ofFinite _
      exact fixedCyclicQuadraticSourcePacket_value_exact_of_feasibleQuadratic
        P modulus hpositive root hroot embedding input
        coset hsolve phase hnormalized hquad bounds hcap

/-- A single construction-time cap choice makes the same program
exact on every source satisfying the fixed-cyclic easy predicate. -/
theorem exists_fixedCyclicQuadraticSourcePacket_exact_on_easy
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (modulus : ℕ) (hpositive : 0 < modulus)
    [NeZero modulus]
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
    (embedding : P.K →+* ℂ) :
    ∃ bounds : (p : modulus.primeFactors) → List (ℕ × ℕ),
      ∀ input : FixedCyclicQuadraticNetworkWord P,
        FixedCyclicQuadraticNetworkEasy P modulus
          hpositive embedding input →
        (fixedGroupQuadraticValueProgram P
          (fixedCyclicQuadraticNetworkEncoding P) modulus
          (fixedCyclicQuadraticSourcePacket P modulus
            hpositive root)
          (fun p => root ^ (modulus /
            (p.val ^ modulus.factorization p.val)))
          bounds).run input =
          fixedCyclicQuadraticNetworkValue P modulus
            hpositive input := by
  obtain ⟨bounds, hcap⟩ :=
    exists_fixedCyclicQuadraticCapsExact
      P modulus root embedding hroot
  refine ⟨bounds, ?_⟩
  intro input heasy
  exact fixedCyclicQuadraticSourcePacket_exact_of_easy
    P modulus hpositive root hroot embedding
    bounds hcap input heasy

end SymPlGH.Bridge
