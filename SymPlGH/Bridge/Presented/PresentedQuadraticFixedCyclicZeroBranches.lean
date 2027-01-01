module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicAcceptedPrimary

/-!
# Exact zero branches of the generic cyclic evaluator

Affine infeasibility, a zero Smith-offset scalar, and a nontrivial
quadratic radical character each force exact zero in the source sum
and in the paid packet compositor. These branches need no primary
block state or cap certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
  (modulus : ℕ) (hpositive : 0 < modulus)
  (root : P.K)
  (primeRoot : (p : modulus.primeFactors) → P.K)
  (bounds : (p : modulus.primeFactors) → List (ℕ × ℕ))

/-- Smith infeasibility is an unconditional exact zero result for
the fully source-paid packet. -/
theorem fixedCyclicQuadraticSourcePacket_noSupport_value
    (input : FixedCyclicQuadraticNetworkWord P)
    (hnone : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = none) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticSourcePacket P modulus hpositive root)
      primeRoot bounds).run input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  exact fixedCyclicQuadraticPartialPacket_noSupport_value
    P modulus hpositive root
    (fun p => fixedCyclicQuadraticPrimaryStateProgram
      P modulus hpositive p root)
    primeRoot bounds input hnone

omit [DecidableEq P.K] in
/-- If the physical quadratic phase at the feasible Smith offset
vanishes, pointwise normalization forces the whole source sum to
vanish. The paid scalar field detects the same zero without entering
the primary block computation. -/
theorem fixedCyclicQuadraticSourcePacket_zeroOffset_value
    [NeZero modulus]
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hsolve : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (hzero : (P.fieldQuadraticCoefficientWordProgram modulus).run
      (coset.2.1, input.2.2) = 0) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticSourcePacket P modulus hpositive root)
      primeRoot bounds).run input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  let packet := fixedCyclicQuadraticSourcePacket P modulus
    hpositive root
  have hscalar : packet.scalar.run input = 0 := by
    rw [show packet.scalar.run input =
      input.2.1 *
        (P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, input.2.2) from
        fixedCyclicQuadraticPartialPacket_scalar_accepted
          P modulus hpositive root
          (fun p => fixedCyclicQuadraticPrimaryStateProgram
            P modulus hpositive p root)
          input coset hsolve]
    simp [hzero]
  have hsource :
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input = 0 := by
    apply embedding.injective
    rw [fixedCyclicQuadraticNetworkValue_eq_normalizedSupportSum
      P modulus hpositive embedding input coset hsolve
      phase hnormalized]
    simp [hzero]
  rw [hsource, fixedGroupQuadraticValueProgram_run]
  have hscalar' :
      ((fixedCyclicQuadraticSourcePacket P modulus hpositive
        root).scalar).run input = 0 := hscalar
  split_ifs <;> simp only [hscalar', zero_mul]

/-- A paid false radical flag certifies exact cancellation of the
source's normalized quadratic sum. The field-table interpretation
identifies that flag with the semantic radical character. -/
theorem fixedCyclicQuadraticSourcePacket_nontrivialRadical_value
    [NeZero modulus]
    (embedding : P.K →+* ℂ)
    (hroot : IsPrimitiveRoot (embedding root) modulus)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (rows : List (List ℕ))
    (hpacket : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some rows))
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (hquad : GroupCopyQuadraticPhase
      (cosetTypedGeneratorHom modulus coset).range phase)
    (hfield :
      let field := (fixedCyclicCosetFieldPhaseTableProgram
        P modulus).run (coset, input.2.2)
      let word := (cosetTypedGeneratorHom modulus coset).rangeRestrict
      (field.1.map (List.map embedding),
        field.2.map embedding) =
        (List.ofFn fun i : Fin coset.2.2.length =>
          List.ofFn fun j : Fin coset.2.2.length =>
            groupCopyGeneratorGram
              (cosetTypedGeneratorHom modulus coset).range
              phase modulus coset.2.2.length word i j,
         List.ofFn fun i : Fin coset.2.2.length =>
           phase (word (groupCopyCyclicUnit
             modulus coset.2.2.length i))))
    (r : (cosetTypedGeneratorHom modulus coset).range)
    (hr : r ∈ hquad.radical)
    (hrphase : phase r ≠ 1) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticSourcePacket P modulus hpositive root)
      primeRoot bounds).run input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  obtain ⟨_, hflagIff⟩ :=
    fixedCyclicQuadraticAccepted_radicalCard_flag
      P modulus hpositive root embedding hroot input
      coset rows hpacket phase hquad hfield
  obtain ⟨flag, hflagResult⟩ :=
    fixedCyclicQuadraticRadicalFlagProgram_accepted_some
      P modulus hpositive root input coset rows hpacket
  have hfalse :
      (fixedCyclicQuadraticRadicalFlagProgram P modulus
        hpositive root).run input = some (some false) := by
    cases flag with
    | false => exact hflagResult
    | true =>
        exact False.elim (hrphase (hflagIff.mp hflagResult r hr))
  have hpacketFalse :
      ((fixedCyclicQuadraticSourcePacket P modulus hpositive
        root).radicalTrivial).run input = false := by
    change (fixedCyclicQuadraticTotalRadicalFlagProgram P
      modulus hpositive root).run input = false
    rw [fixedCyclicQuadraticTotalRadicalFlagProgram_run,
      hfalse]
    rfl
  have hsolve : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset := by
    rw [fixedCyclicQuadraticSmithNumericGramProgram_run] at hpacket
    cases hsolver : (cyclicSizedAllPositiveSolver modulus
      hpositive).solve.run input.1 with
    | none => simp [hsolver] at hpacket
    | some printed =>
        simp only [hsolver, Option.map_some, Option.some.injEq]
          at hpacket
        have hcoset : printed = coset := congrArg Prod.fst hpacket
        subst coset
        simpa only [fixedCyclicQuadraticSupportProgram_run]
          using hsolver
  have hsource :
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input = 0 := by
    apply embedding.injective
    rw [fixedCyclicQuadraticNetworkValue_eq_normalizedSupportSum
      P modulus hpositive embedding input coset hsolve
      phase hnormalized]
    rw [hquad.sum_zero_of_radical_phase_ne_one hr hrphase]
    simp
  rw [hsource]
  exact fixedGroupQuadraticValueProgram_zero_of_nontrivial
    P (fixedCyclicQuadraticNetworkEncoding P) modulus
    (fixedCyclicQuadraticSourcePacket P modulus hpositive root)
    primeRoot bounds input hpacketFalse

end SymPlGH.Bridge
