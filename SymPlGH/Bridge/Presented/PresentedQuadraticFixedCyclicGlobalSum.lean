module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicSupportSubgroup

/-!
# Exact global sum of a fixed-cyclic affine quadratic source

The source certificate below states the pointwise normalized
quadratic phase on the actual Smith support subgroup. The physical
Smith solver supplies the affine support; this theorem reindexes the
full encoded network sum to that subgroup and extracts the paid
offset scalar. No generator independence is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {d : ℕ} (P : Presentation d)
  (modulus : ℕ) (hpositive : 0 < modulus)

/-- A pointwise certificate that the source's fixed-field coordinate
table restricts to a normalized complex phase on the actual affine
Smith support. This is a local weight law, not an assumed sum value. -/
def FixedCyclicCosetNormalizedPhase
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ) :
    Prop :=
  ∀ kernel : (cosetTypedGeneratorHom modulus coset).range,
    embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        ((List.ofFn fun i : Fin coset.1 =>
            (cosetTypedVector modulus coset.1 coset.2.1 i +
              kernel.val i).val), input.2.2)) =
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, input.2.2)) * phase kernel

/-- Exact encoded value equals the affine-offset scalar times the
sum of the certified normalized phase over the support subgroup. -/
theorem fixedCyclicQuadraticNetworkValue_eq_normalizedSupportSum
    [NeZero modulus]
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hsolve : (fixedCyclicQuadraticSupportProgram P modulus
      hpositive).run input = some coset)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hphase : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase) :
    embedding
      (fixedCyclicQuadraticNetworkValue P modulus
        hpositive input) =
      embedding
        (input.2.1 *
          (P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) *
        ∑ kernel : (cosetTypedGeneratorHom modulus coset).range,
          phase kernel := by
  obtain ⟨hwidth, hvalid, _⟩ :=
    fixedCyclicQuadraticSupportProgram_some_exact
      P modulus hpositive input coset hsolve
  rcases input with ⟨⟨width, system⟩, ⟨scalar, table⟩⟩
  rcases coset with ⟨cosetWidth, offset, generators⟩
  dsimp at hwidth
  subst cosetWidth
  let word : (Fin width → ZMod modulus) → ℂ :=
    fun coefficients =>
      embedding scalar *
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            ((List.ofFn fun i : Fin width =>
              (coefficients i).val), table))
  have hsum :
      embedding
        (fixedCyclicQuadraticNetworkValue P modulus
          hpositive ((width, system), (scalar, table))) =
      ∑ coefficients : Fin width → ZMod modulus,
        if CosetContains modulus
            (width, (offset, generators))
            (List.ofFn fun i : Fin width =>
              (coefficients i).val) then
          word coefficients else 0 := by
    rw [fixedCyclicQuadraticNetworkValue_eq_coset_sum
      P modulus hpositive
      ((width, system), (scalar, table))
      (width, (offset, generators)) hsolve]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro coefficients _
    by_cases hcontains : CosetContains modulus
        (width, (offset, generators))
        (List.ofFn fun i : Fin width =>
          (coefficients i).val)
    · simp [hcontains, word]
    · simp [hcontains]
  rw [hsum]
  rw [cosetSupportedSum_eq_generatorRange_sum
    modulus (width, (offset, generators)) hvalid word]
  simp only [word]
  have hterm (kernel :
      (cosetTypedGeneratorHom modulus
        (width, (offset, generators))).range) :
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          ((List.ofFn fun i : Fin width =>
            ((cosetTypedVector modulus width offset +
              kernel.val) i).val), table)) =
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (offset, table)) * phase kernel :=
    by simpa only [Pi.add_apply] using hphase kernel
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  rw [map_mul]
  conv_rhs => rw [mul_assoc, Finset.mul_sum]

/-- The exact affine support sum factors into the printed offset
scalar, radical cardinality, and all canonical primary quotient
sums. This uses the local normalized phase law, quadraticity, and
the radical-character condition; no global sum identity is supplied
as a source premise. -/
theorem fixedCyclicQuadraticNetworkValue_radical_primary_factor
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
    [primaryFintype : ∀ p : modulus.primeFactors,
      Fintype (AddCommGroup.primaryComponent
        ((cosetTypedGeneratorHom modulus coset).range ⧸
          hquad.radical) p.val)]
    (htrivial : ∀ r ∈ hquad.radical, phase r = 1) :
    ∃ qbar :
      (cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical → Circle,
      (∀ x : (cosetTypedGeneratorHom modulus coset).range,
        qbar ((QuotientAddGroup.mk' hquad.radical) x) =
          groupCopyCirclePhase hquad.norm_one x) ∧
      embedding
        (fixedCyclicQuadraticNetworkValue P modulus
          hpositive input) =
        embedding
          (input.2.1 *
            (P.fieldQuadraticCoefficientWordProgram modulus).run
              (coset.2.1, input.2.2)) *
          ((Nat.card hquad.radical : ℂ) *
            ∏ p : modulus.primeFactors,
              ∑ x : AddCommGroup.primaryComponent
                  ((cosetTypedGeneratorHom modulus coset).range ⧸
                    hquad.radical) p.val,
                (qbar x.val : ℂ)) := by
  let K := (cosetTypedGeneratorHom modulus coset).range
  have hkillZMod : ∀ x : ZMod modulus,
      modulus • x = 0 := fun x =>
    ZModModule.char_nsmul_eq_zero modulus x
  have hkillAmbient :
      ∀ x : Fin coset.1 → ZMod modulus,
        modulus • x = 0 :=
    fixedExponent_pi_killed modulus hkillZMod
  have hkill : ∀ x : K, modulus • x = 0 :=
    fixedExponent_subgroup_killed modulus hkillAmbient K
  have htrivialCircle : ∀ r ∈ hquad.radical,
      groupCopyCirclePhase hquad.norm_one r = 1 := by
    intro r hr
    apply Circle.coe_injective
    simpa using htrivial r hr
  obtain ⟨qbar, hdesc, _, hsum⟩ :=
    fixedExponent_radical_quotient_primary_sum
      modulus hpositive hkill
      (groupCopyCirclePhase hquad.norm_one)
      hquad.circle_at_zero
      hquad.circle_polar_left
      hquad.circle_polar_right
      htrivialCircle
  have hsum' :
      (∑ x : K, phase x) =
        (Nat.card hquad.radical : ℂ) *
          ∏ p : modulus.primeFactors,
            ∑ x : AddCommGroup.primaryComponent
                (K ⧸ hquad.radical) p.val,
              (qbar x.val : ℂ) := by
    convert hsum using 1
    · simp only [groupCopyCirclePhase_coe]
    · simp only [GroupCopyQuadraticPhase.radical]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply Finset.prod_congr
      · ext p
        simp
      · intro p _
        congr 1
        ext c
        constructor
        · intro _
          exact @Finset.mem_univ _ (Subtype.fintype _) c
        · intro _
          exact @Finset.mem_univ _ (primaryFintype p) c
  refine ⟨qbar, hdesc, ?_⟩
  rw [fixedCyclicQuadraticNetworkValue_eq_normalizedSupportSum
    P modulus hpositive embedding input coset hsolve
      phase hnormalized, hsum']

/-- The factorization uses any descended quotient phase with the
stated pointwise descent law. The quotient phase is unique because
the quotient map is surjective. -/
theorem fixedCyclicQuadraticNetworkValue_radical_primary_factor_of_descended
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
        groupCopyCirclePhase hquad.norm_one x) :
    embedding
      (fixedCyclicQuadraticNetworkValue P modulus
        hpositive input) =
      embedding
        (input.2.1 *
          (P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) *
        ((Nat.card hquad.radical : ℂ) *
          ∏ p : modulus.primeFactors,
            ∑ x : AddCommGroup.primaryComponent
                ((cosetTypedGeneratorHom modulus coset).range ⧸
                  hquad.radical) p.val,
              (qbar x.val : ℂ)) := by
  obtain ⟨qbar', hdesc', hfactor⟩ :=
    fixedCyclicQuadraticNetworkValue_radical_primary_factor
      P modulus hpositive embedding input coset hsolve
      phase hnormalized hquad htrivial
  have heq : qbar' = qbar := by
    funext c
    obtain ⟨x, rfl⟩ :=
      QuotientAddGroup.mk'_surjective hquad.radical c
    exact (hdesc' x).trans (hdesc x).symm
  simpa only [heq] using hfactor

end SymPlGH.Bridge
