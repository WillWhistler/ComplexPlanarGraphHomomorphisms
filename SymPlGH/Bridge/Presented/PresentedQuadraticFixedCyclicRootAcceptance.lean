module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicFieldTableSemantic

/-!
# Fixed-root acceptance of cyclic quadratic polarization

Every polarization entry of a modulus-killed quadratic group has
modulus-torsion. A primitive root already in the presentation field
therefore indexes every entry in the paid root-power catalog.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open SymPlGH.Complexity.Structured
open scoped Classical

/-- The image of a surjective fixed-modulus Smith word is killed by
that modulus, and so are all of its polarization values. -/
theorem fixedCyclicQuadraticPolarization_pow_eq_one
    (modulus : ℕ) [NeZero modulus]
    (coset : CosetWord)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hquad : GroupCopyQuadraticPhase
      (cosetTypedGeneratorHom modulus coset).range phase)
    (x y : (cosetTypedGeneratorHom modulus coset).range) :
    groupCopyPolarization
      (cosetTypedGeneratorHom modulus coset).range
      phase x y ^ modulus = 1 := by
  let word : (Fin coset.2.2.length → ZMod modulus) →+
      (cosetTypedGeneratorHom modulus coset).range :=
    (cosetTypedGeneratorHom modulus coset).rangeRestrict
  have hsurj : Function.Surjective word := by
    intro z
    obtain ⟨coefficients, hcoefficients⟩ := z.property
    exact ⟨coefficients, Subtype.ext hcoefficients⟩
  have hkill : ∀ z : (cosetTypedGeneratorHom modulus coset).range,
      modulus • z = 0 :=
    sourceZModWord_killed modulus coset.2.2.length
      word hsurj
  rw [← hquad.polar_nsmul_left modulus x y, hkill]
  simp [groupCopyPolarization, hquad.at_zero, hquad.ne_zero y]

/-- A paid lookup succeeds on every field value of modulus-torsion
when its fixed root is primitive. -/
theorem fixedCyclicPolarRootIndex_exists
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K]
    (modulus : ℕ) [NeZero modulus]
    (root value : P.K)
    (hroot : IsPrimitiveRoot root modulus)
    (hvalue : value ^ modulus = 1) :
    ∃ index : Fin modulus,
      (P.quadraticPolarRootIndexProgram modulus root).run
        value = some index := by
  obtain ⟨index, hindex, heq⟩ :=
    hroot.eq_pow_of_pow_eq_one hvalue
  refine ⟨⟨index, hindex⟩, ?_⟩
  rw [← heq]
  exact P.quadraticPolarRootIndexProgram_power
    modulus root hroot ⟨index, hindex⟩

/-- A physical table of modulus-torsion entries passes the actual
source-paid two-dimensional root lookup and all-tags-present guard. -/
theorem fixedCyclicPolarRootRows_accept
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K]
    (modulus : ℕ) [NeZero modulus]
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
    (field : List (List P.K))
    (hpower : ∀ row ∈ field,
      ∀ value ∈ row, value ^ modulus = 1) :
    ∃ rows : List (List ℕ),
      (quadraticAcceptPolarRootRowsProgram modulus).run
        ((P.quadraticPolarRootRowsProgram modulus root).run
          field) = some rows := by
  let tags := (P.quadraticPolarRootRowsProgram
    modulus root).run field
  have htag : ∀ row ∈ tags,
      ∀ tag ∈ row, tag.isSome = true := by
    intro row hrow tag htag
    change row ∈ (P.quadraticPolarRootRowsProgram
      modulus root).run field at hrow
    rw [P.quadraticPolarRootRowsProgram_run] at hrow
    obtain ⟨sourceRow, hsourceRow, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨value, hvalue, rfl⟩ := List.mem_map.mp htag
    obtain ⟨index, hindex⟩ :=
      fixedCyclicPolarRootIndex_exists P modulus root value
        hroot (hpower sourceRow hsourceRow value hvalue)
    rw [hindex]
    rfl
  have hrowComplete : ∀ row ∈ tags,
      allBoolFramedListProgram.run (row.map Option.isSome) = true := by
    intro row hrow
    apply (allBoolFramedListProgram_eq_true_iff _).mpr
    intro flag hflag
    obtain ⟨tag, htagRow, rfl⟩ := List.mem_map.mp hflag
    exact htag row hrow tag htagRow
  have hcomplete : allBoolFramedListProgram.run
      (tags.map fun row =>
        allBoolFramedListProgram.run
          (row.map Option.isSome)) = true := by
    apply (allBoolFramedListProgram_eq_true_iff _).mpr
    intro flag hflag
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hflag
    exact hrowComplete row hrow
  refine ⟨tags.map (fun row =>
    row.map fun tag => tag.elim 0 Fin.val), ?_⟩
  change (quadraticAcceptPolarRootRowsProgram modulus).run
    tags = some _
  rw [quadraticAcceptPolarRootRowsProgram_run]
  rw [hcomplete]
  rfl

/-- A valid normalized cyclic quadratic source with a primitive
fixed-field root cannot fail the paid numeric Gram lookup when its
offset phase is nonzero. -/
theorem fixedCyclicCosetNumericGramProgram_accepts
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K]
    (modulus : ℕ) [NeZero modulus]
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
    (embedding : P.K →+* ℂ)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (hquad : GroupCopyQuadraticPhase
      (cosetTypedGeneratorHom modulus coset).range phase)
    (hbase : embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (coset.2.1, input.2.2)) ≠ 0) :
    ∃ rows : List (List ℕ),
      (fixedCyclicCosetNumericGramProgram P modulus root).run
        (coset, input.2.2) = some rows := by
  let field := (fixedCyclicCosetFieldPhaseTableProgram
    P modulus).run (coset, input.2.2)
  let word := (cosetTypedGeneratorHom modulus coset).rangeRestrict
  have hsemantic := fixedCyclicCosetFieldPhaseTable_semantic
    P modulus embedding input coset phase
    hvalid hnormalized hbase
  obtain ⟨hpolarLength, hpolarRows, _⟩ :=
    fixedCyclicCosetFieldPhaseTableProgram_shape
      P modulus coset input.2.2
  change field.1.length = coset.2.2.length at hpolarLength
  change ∀ row ∈ field.1,
    row.length = coset.2.2.length at hpolarRows
  have hsemantic' :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
      (List.ofFn fun i : Fin coset.2.2.length =>
        List.ofFn fun j : Fin coset.2.2.length =>
          groupCopyGeneratorGram
            (cosetTypedGeneratorHom modulus coset).range
            phase modulus coset.2.2.length word i j,
       List.ofFn fun i : Fin coset.2.2.length =>
         phase (word (groupCopyCyclicUnit
           modulus coset.2.2.length i))) := hsemantic
  have hpower : ∀ row ∈ field.1,
      ∀ value ∈ row, value ^ modulus = 1 := by
    intro row hrow value hvalue
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvalue
    have hi' : i < coset.2.2.length := by
      simpa only [hpolarLength] using hi
    have hj' : j < coset.2.2.length := by
      rw [hpolarRows field.1[i] (List.getElem_mem hi)] at hj
      exact hj
    let first : Fin coset.2.2.length := ⟨i, hi'⟩
    let second : Fin coset.2.2.length := ⟨j, hj'⟩
    have hread : embedding (field.1[i][j]) =
        groupCopyGeneratorGram
          (cosetTypedGeneratorHom modulus coset).range
          phase modulus coset.2.2.length word first second := by
      have h := congrArg
        (fun matrix : List (List ℂ) =>
          ((matrix[i]?.getD [])[j]?.getD 0))
        (congrArg Prod.fst hsemantic')
      simpa [List.getElem?_map, List.getElem?_ofFn,
        hi, hj, hi', hj', first, second] using h
    have htorsion :
        groupCopyGeneratorGram
          (cosetTypedGeneratorHom modulus coset).range
          phase modulus coset.2.2.length
          word first second ^ modulus = 1 := by
      exact fixedCyclicQuadraticPolarization_pow_eq_one
        modulus coset phase hquad _ _
    apply embedding.injective
    rw [map_pow, hread]
    simpa only [map_one] using htorsion
  obtain ⟨rows, hrows⟩ :=
    fixedCyclicPolarRootRows_accept
      P modulus root hroot field.1 hpower
  refine ⟨rows, ?_⟩
  simpa only [fixedCyclicCosetNumericGramProgram_run]
    using hrows

/-- The source-paid Smith/Gram machine accepts every feasible
normalized quadratic source with a nonzero offset phase and a
primitive root already present in the fixed field. -/
theorem fixedCyclicQuadraticSmithNumericGramProgram_accepts
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K]
    (modulus : ℕ) (hpositive : 0 < modulus)
    [NeZero modulus]
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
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
    (hbase : embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (coset.2.1, input.2.2)) ≠ 0) :
    ∃ rows : List (List ℕ),
      (fixedCyclicQuadraticSmithNumericGramProgram P modulus
        root hpositive).run input = some (coset, some rows) := by
  obtain ⟨_, hvalid, _⟩ :=
    fixedCyclicQuadraticSupportProgram_some_exact
      P modulus hpositive input coset hsolve
  obtain ⟨rows, hrows⟩ :=
    fixedCyclicCosetNumericGramProgram_accepts
      P modulus root hroot embedding input coset
      hvalid phase hnormalized hquad hbase
  refine ⟨rows, ?_⟩
  rw [fixedCyclicQuadraticSmithNumericGramProgram_run]
  have hsolver : (cyclicSizedAllPositiveSolver modulus
      hpositive).solve.run input.1 = some coset := by
    simpa only [fixedCyclicQuadraticSupportProgram_run]
      using hsolve
  rw [hsolver]
  simp only [Option.map_some, hrows]

/-- The full paid evaluator is exact for every feasible normalized
fixed-cyclic quadratic source. Root lookup acceptance is a theorem,
not an input assumption; a zero offset phase uses the scalar-zero
branch before the root table is needed. -/
theorem fixedCyclicQuadraticSourcePacket_value_exact_of_feasibleQuadratic
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (modulus : ℕ) (hpositive : 0 < modulus)
    [NeZero modulus]
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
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
  by_cases hzero :
      (P.fieldQuadraticCoefficientWordProgram modulus).run
        (coset.2.1, input.2.2) = 0
  · exact fixedCyclicQuadraticSourcePacket_zeroOffset_value
      P modulus hpositive root
      (fun p => root ^ (modulus /
        (p.val ^ modulus.factorization p.val)))
      bounds embedding input coset hsolve phase
      hnormalized hzero
  · have hbase : embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, input.2.2)) ≠ 0 := by
      intro hemb
      exact hzero (embedding.injective (by simpa using hemb))
    obtain ⟨rows, hpacket⟩ :=
      fixedCyclicQuadraticSmithNumericGramProgram_accepts
        P modulus hpositive root hroot embedding input coset
        hsolve phase hnormalized hquad hbase
    exact fixedCyclicQuadraticSourcePacket_value_exact_of_acceptedQuadratic
      P modulus embedding hpositive root hroot input coset
      rows hpacket phase hnormalized hquad bounds hcap

end SymPlGH.Bridge
