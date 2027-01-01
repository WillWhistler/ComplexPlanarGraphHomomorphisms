module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicAcceptedRadical

/-!
# Primary states from an accepted generic cyclic field table

The paid Smith field table is indexed at its physical generator
positions. Under the source's pointwise phase and polarization law,
the primary projection produces a certified state at every
fixed prime factor. No separate block decomposition is supplied.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
  (modulus : ℕ) (hpositive : 0 < modulus)
  (root : P.K)

omit [DecidableEq P.K] in
/-- Exact indexed phase and polarization entries of the physical
Smith field table furnish every accepted quotient primary state. -/
theorem fixedCyclicQuadraticAccepted_primaryStates
    (embedding : P.K →+* ℂ)
    (hroot : IsPrimitiveRoot root modulus)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (rows : List (List ℕ))
    (hpacket : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some rows))
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hquad : GroupCopyQuadraticPhase
      (cosetTypedGeneratorHom modulus coset).range phase)
    (htrivial : ∀ r ∈ hquad.radical, phase r = 1)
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
             modulus coset.2.2.length i)))) :
    ∃ qbar :
      (cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical → Circle,
      (∀ x : (cosetTypedGeneratorHom modulus coset).range,
        qbar ((QuotientAddGroup.mk' hquad.radical) x) =
          groupCopyCirclePhase hquad.norm_one x) ∧
      ∀ p : modulus.primeFactors,
        ∃ state : PrimePowerSourceState P embedding p.val
            (modulus.factorization p.val)
            coset.2.2.length
            (fun x : AddCommGroup.primaryComponent
                ((cosetTypedGeneratorHom modulus coset).range ⧸
                  hquad.radical) p.val => (qbar x.val : ℂ)),
          state.root = root ^ (modulus /
            (p.val ^ modulus.factorization p.val)) ∧
          ((fixedCyclicQuadraticSourcePacket P modulus
            hpositive root).primaryState p).run input =
              (state.rows, state.phases) := by
  let : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let K := (cosetTypedGeneratorHom modulus coset).range
  let : Finite K := inferInstance
  let word : (Fin coset.2.2.length → ZMod modulus) →+ K :=
    (cosetTypedGeneratorHom modulus coset).rangeRestrict
  have hwordSurj : Function.Surjective word := by
    intro x
    obtain ⟨coefficients, hcoefficients⟩ := x.property
    exact ⟨coefficients, Subtype.ext hcoefficients⟩
  have hkill : ∀ x : K, modulus • x = 0 :=
    sourceZModWord_killed modulus coset.2.2.length
      word hwordSurj
  obtain ⟨qbar, hbarzero, hbarleft, hbarright,
      hdesc, _, hdetect, _⟩ :=
    GroupCopyQuadraticPhase.fixedExponent_descended_primary_data
      hquad modulus hpositive hkill htrivial
  let field := (fixedCyclicCosetFieldPhaseTableProgram
    P modulus).run (coset, input.2.2)
  obtain ⟨hpolarLength, hpolarRows, hphaseLength⟩ :=
    fixedCyclicCosetFieldPhaseTableProgram_shape
      P modulus coset input.2.2
  let q : Fin coset.2.2.length → P.K :=
    fun i => field.2[i.val]?.getD 0
  let b : Fin coset.2.2.length →
      Fin coset.2.2.length → P.K :=
    fun i j => ((field.1[i.val]?.getD [])[j.val]?.getD 0)
  have hphases : field.2 = List.ofFn q := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hphaseLength
    · intro i hi hj
      simp [q, List.getElem_ofFn, List.getElem?_eq_getElem hi]
  have hpolar : field.1 = List.ofFn fun i => List.ofFn (b i) := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hpolarLength
    · intro i hi hj
      apply List.ext_getElem
      · simp [hpolarRows field.1[i] (List.getElem_mem hi)]
      · intro j hj1 hj2
        simp [b, List.getElem_ofFn,
          List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hj1]
  have hsemantic :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
        (List.ofFn fun i : Fin coset.2.2.length =>
          List.ofFn fun j : Fin coset.2.2.length =>
            groupCopyGeneratorGram K phase modulus
              coset.2.2.length word i j,
         List.ofFn fun i : Fin coset.2.2.length =>
           phase (word (groupCopyCyclicUnit
             modulus coset.2.2.length i))) := hfield
  have hq (i : Fin coset.2.2.length) :
      embedding (q i) =
        phase (word (groupCopyCyclicUnit
          modulus coset.2.2.length i)) := by
    have hi : i.val < field.2.length := by
      rw [hphaseLength]
      exact i.isLt
    have h := congrArg
      (fun xs : List ℂ => xs[i.val]?.getD 0)
      (congrArg Prod.snd hsemantic)
    simpa [q, List.getElem?_map, hi] using h
  have hb (i j : Fin coset.2.2.length) :
      embedding (b i j) =
        groupCopyPolarization K phase
          (word (groupCopyCyclicUnit
            modulus coset.2.2.length i))
          (word (groupCopyCyclicUnit
            modulus coset.2.2.length j)) := by
    have hi : i.val < field.1.length := by
      rw [hpolarLength]
      exact i.isLt
    have hj : j.val < field.1[i.val].length := by
      rw [hpolarRows field.1[i.val] (List.getElem_mem hi)]
      exact j.isLt
    have h := congrArg
      (fun matrix : List (List ℂ) =>
        ((matrix[i.val]?.getD [])[j.val]?.getD 0))
      (congrArg Prod.fst hsemantic)
    simpa [b, groupCopyGeneratorGram,
      List.getElem?_map, hi, hj] using h
  have hsolve : (cyclicSizedAllPositiveSolver modulus
      hpositive).solve.run input.1 = some coset := by
    rw [fixedCyclicQuadraticSmithNumericGramProgram_run] at hpacket
    cases hsolver : (cyclicSizedAllPositiveSolver modulus
      hpositive).solve.run input.1 with
    | none => simp [hsolver] at hpacket
    | some printed =>
        simp only [hsolver, Option.map_some, Option.some.injEq]
          at hpacket
        have hcoset : printed = coset := congrArg Prod.fst hpacket
        simp [hcoset]
  have hfieldProgram :
      (fixedCyclicQuadraticSmithFieldTableProgram P modulus
        hpositive).run input = some (coset, field) := by
    rw [fixedCyclicQuadraticSmithFieldTableProgram_run,
      hsolve]
    rfl
  refine ⟨qbar, hdesc, ?_⟩
  intro p
  obtain ⟨numeric, state, hprimary, _, hrootState⟩ :=
    fixedCyclicQuadraticPrimaryNumericPacket_sourceState
      P modulus hpositive p root
      K phase hquad qbar hbarzero hbarleft hbarright
      hdesc embedding hroot input coset field.1 field.2
      hfieldProgram word hwordSurj (hdetect p)
      q b hphases hpolar hq hb
  refine ⟨state, hrootState, ?_⟩
  exact fixedCyclicQuadraticSourcePacket_primaryAccepted
    P modulus hpositive p root input coset
    state.phases state.rows hprimary

/-- The complete accepted-case evaluator needs only the source's
normalized quadratic phase and exact printed field-table law. The
paid Smith, Gram, radical and primary programs supply every numeric
factor; fixed caps are chosen before reading the input. -/
theorem fixedCyclicQuadraticSourcePacket_value_exact_of_source
    [NeZero modulus]
    (embedding : P.K →+* ℂ)
    (hroot : IsPrimitiveRoot root modulus)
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
    [Fintype
      ((cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical)]
    [∀ p : modulus.primeFactors,
      Fintype (AddCommGroup.primaryComponent
        ((cosetTypedGeneratorHom modulus coset).range ⧸
          hquad.radical) p.val)]
    (htrivial : ∀ r ∈ hquad.radical, phase r = 1)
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
    (bounds : (p : modulus.primeFactors) → List (ℕ × ℕ))
    (hcap : FixedGroupQuadraticCapsExact P modulus
      (fun p => root ^ (modulus /
        (p.val ^ modulus.factorization p.val)))
      bounds embedding) :
    (fixedGroupQuadraticValueProgram P
      (fixedCyclicQuadraticNetworkEncoding P) modulus
      (fixedCyclicQuadraticSourcePacket P modulus hpositive root)
      (fun p => root ^ (modulus /
        (p.val ^ modulus.factorization p.val)))
      bounds).run input =
      fixedCyclicQuadraticNetworkValue P modulus
        hpositive input := by
  obtain ⟨qbar, hdesc, hstates⟩ :=
    fixedCyclicQuadraticAccepted_primaryStates
      P modulus hpositive root embedding hroot
      input coset rows hpacket phase hquad htrivial hfield
  exact fixedCyclicQuadraticSourcePacket_value_exact_of_semanticTable
    P modulus hpositive root embedding
    (hroot.map_of_injective embedding.injective)
    input coset rows hpacket phase hnormalized hquad
    hfield htrivial qbar hdesc
    (fun p => root ^ (modulus /
      (p.val ^ modulus.factorization p.val)))
    bounds hcap hstates

end SymPlGH.Bridge
