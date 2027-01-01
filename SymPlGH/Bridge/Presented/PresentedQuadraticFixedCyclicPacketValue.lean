module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicGlobalSum
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicPrimarySource

/-!
# Accepted generic fixed-cyclic packet value

This theorem joins the actual four-field source-paid packet with the
exact Smith-support factorization. The certificate identifies the
printed radical count/flag and each accepted physical primary state;
the source phase law is pointwise on the actual affine support. No
global network-sum factorization is assumed.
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

omit [DecidableEq P.K] in
/-- On a successfully interpreted generic source, the fully paid
packet compositor returns the exact encoded network value in the
original fixed field. The source certificate is local: quadraticity
and the pointwise phase law, an exact radical count/flag, and a
semantic interpretation of each accepted primary state. -/
theorem fixedCyclicQuadraticSourcePacket_value_exact_of_accepted
    [NeZero modulus]
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hsolve : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (hquad : GroupCopyQuadraticPhase
      (cosetTypedGeneratorHom modulus coset).range phase)
    [Fintype
      ((cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical)]
    [∀ p : modulus.primeFactors,
      Fintype (AddCommGroup.primaryComponent
        ((cosetTypedGeneratorHom modulus coset).range ⧸
          hquad.radical) p.val)]
    (htrivial : ∀ r ∈ hquad.radical, phase r = 1)
    (qbar :
      (cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical → Circle)
    (hdesc : ∀ x : (cosetTypedGeneratorHom modulus coset).range,
      qbar ((QuotientAddGroup.mk' hquad.radical) x) =
        groupCopyCirclePhase hquad.norm_one x)
    (hcard :
      (fixedCyclicQuadraticSourcePacket P modulus hpositive
        root).radicalCard.run input = Nat.card hquad.radical)
    (hflag :
      (fixedCyclicQuadraticSourcePacket P modulus hpositive
        root).radicalTrivial.run input = true)
    (primeRoot : (p : modulus.primeFactors) → P.K)
    (bounds : (p : modulus.primeFactors) → List (ℕ × ℕ))
    (hcap : FixedGroupQuadraticCapsExact P modulus
      primeRoot bounds embedding)
    (hstates : ∀ p : modulus.primeFactors,
      ∃ state : PrimePowerSourceState P embedding p.val
          (modulus.factorization p.val)
          coset.2.2.length
          (fun x : AddCommGroup.primaryComponent
              ((cosetTypedGeneratorHom modulus coset).range ⧸
                hquad.radical) p.val => (qbar x.val : ℂ)),
        state.root = primeRoot p ∧
        ((fixedCyclicQuadraticSourcePacket P modulus
          hpositive root).primaryState p).run input =
            (state.rows, state.phases)) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticSourcePacket P modulus
        hpositive root) primeRoot bounds).run input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  let packet := fixedCyclicQuadraticSourcePacket P modulus
    hpositive root
  have hscalar : packet.scalar.run input =
      input.2.1 *
        (P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, input.2.2) :=
    fixedCyclicQuadraticPartialPacket_scalar_accepted
      P modulus hpositive root
      (fun p => fixedCyclicQuadraticPrimaryStateProgram
        P modulus hpositive p root)
      input coset hsolve
  let primarySum (p : modulus.primeFactors) : ℂ :=
    ∑ x : AddCommGroup.primaryComponent
        ((cosetTypedGeneratorHom modulus coset).range ⧸
          hquad.radical) p.val,
      (qbar x.val : ℂ)
  have hprimary (p : modulus.primeFactors) :
      embedding
        ((P.quadraticReCappedSumProgram p.val
          (Nat.prime_of_mem_primeFactors p.property)
          (modulus.factorization p.val) (primeRoot p)
          (bounds p)).run
            ((packet.primaryState p).run input)) =
        primarySum p := by
    obtain ⟨state, hrootState, hstate⟩ := hstates p
    rw [hstate]
    exact ((hcap p).2 state hrootState).symm
  have hproduct :
      embedding
        ((fixedGroupQuadraticPrimaryProductProgram P
          (fixedCyclicQuadraticNetworkEncoding P) modulus
          packet primeRoot bounds).run input) =
        ∏ p : modulus.primeFactors, primarySum p := by
    rw [fixedGroupQuadraticPrimaryProductProgram_run,
      map_list_prod, List.map_map]
    change
      (modulus.primeFactors.attach.toList.map fun p =>
        embedding
          ((P.quadraticReCappedSumProgram p.val
            (Nat.prime_of_mem_primeFactors p.property)
            (modulus.factorization p.val) (primeRoot p)
            (bounds p)).run ((packet.primaryState p).run
              input))).prod = _
    have hmap :
        (modulus.primeFactors.attach.toList.map fun p =>
          embedding
            ((P.quadraticReCappedSumProgram p.val
              (Nat.prime_of_mem_primeFactors p.property)
              (modulus.factorization p.val) (primeRoot p)
              (bounds p)).run ((packet.primaryState p).run
                input))) =
        modulus.primeFactors.attach.toList.map primarySum := by
      apply List.map_congr_left
      intro p _
      exact hprimary p
    rw [hmap, Finset.prod_map_toList]
    simp only [Finset.univ_eq_attach]
  have hglobal :=
    fixedCyclicQuadraticNetworkValue_radical_primary_factor_of_descended
      P modulus hpositive embedding input coset hsolve
      phase hnormalized hquad htrivial qbar hdesc
  apply RingHom.injective embedding
  rw [fixedGroupQuadraticValueProgram_run, hflag]
  simp only [ite_true, map_mul, map_natCast, hcard]
  rw [hglobal]
  change embedding (packet.scalar.run input) *
      (Nat.card hquad.radical : ℂ) *
        embedding
          ((fixedGroupQuadraticPrimaryProductProgram P
            (fixedCyclicQuadraticNetworkEncoding P) modulus
            packet primeRoot bounds).run input) = _
  rw [hscalar, hproduct]
  ring

end SymPlGH.Bridge
