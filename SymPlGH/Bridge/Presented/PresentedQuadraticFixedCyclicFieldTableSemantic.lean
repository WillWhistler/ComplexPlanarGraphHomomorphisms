module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicConstructionCaps

/-!
# Semantic Smith field table of a generic cyclic quadratic source

The source's pointwise normalized phase law identifies every
canonical Smith translate with its phase value. When the physical
phase at the Smith offset is nonzero, the paid quotient in each pair
triple removes that scalar and prints the exact generator phase and
polarization. The zero-offset case is handled separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical

variable {d : ℕ} (P : Presentation d)
  (modulus : ℕ) [NeZero modulus]
  (embedding : P.K →+* ℂ)
  (input : FixedCyclicQuadraticNetworkWord P)
  (coset : CosetWord)
  (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)

private theorem printedTranslate_phase
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (printed : List ℕ)
    (hlen : printed.length = coset.1)
    (hcanonical : ∀ value ∈ printed, value < modulus)
    (kernel : (cosetTypedGeneratorHom modulus coset).range)
    (htyped : cosetTypedVector modulus coset.1 printed =
      cosetTypedVector modulus coset.1 coset.2.1 + kernel.val) :
    embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (printed, input.2.2)) =
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, input.2.2)) * phase kernel := by
  have htargetLength :
      (List.ofFn fun i : Fin coset.1 =>
        (cosetTypedVector modulus coset.1 coset.2.1 i +
          kernel.val i).val).length = coset.1 := by simp
  have htargetCanonical :
      ∀ value ∈
        (List.ofFn fun i : Fin coset.1 =>
          (cosetTypedVector modulus coset.1 coset.2.1 i +
            kernel.val i).val), value < modulus := by
    intro value hvalue
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ZMod.val_lt _
  have htargetTyped :
      cosetTypedVector modulus coset.1
          (List.ofFn fun i : Fin coset.1 =>
            (cosetTypedVector modulus coset.1 coset.2.1 i +
              kernel.val i).val) =
        cosetTypedVector modulus coset.1 coset.2.1 +
          kernel.val := by
    rw [cosetTypedVector_ofFn_val]
    funext i
    rfl
  have hprinted : printed =
      List.ofFn fun i : Fin coset.1 =>
        (cosetTypedVector modulus coset.1 coset.2.1 i +
          kernel.val i).val :=
    canonicalWords_eq_of_typedVector_eq
      modulus coset.1 printed _ hlen htargetLength
      hcanonical htargetCanonical (htyped.trans htargetTyped.symm)
  rw [hprinted]
  exact hnormalized kernel

/-- One physical Smith pair triple has exactly the normalized
complex phase of the two generators and their sum. -/
theorem fixedCyclicCosetPairPhaseTriple_embeds
    (hvalid : CosetValid modulus coset)
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (hbase : embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (coset.2.1, input.2.2)) ≠ 0)
    (first second : Fin coset.2.2.length) :
    let word := (cosetTypedGeneratorHom modulus coset).rangeRestrict
    let x := word (groupCopyCyclicUnit modulus coset.2.2.length first)
    let y := word (groupCopyCyclicUnit modulus coset.2.2.length second)
    let triple := (fixedCyclicCosetPairPhaseTripleProgram
      P modulus).run ((coset, input.2.2),
        (first.val, second.val))
    (embedding triple.1,
      (embedding triple.2.1, embedding triple.2.2)) =
      (phase (x + y), (phase x, phase y)) := by
  let word := (cosetTypedGeneratorHom modulus coset).rangeRestrict
  let x := word (groupCopyCyclicUnit modulus coset.2.2.length first)
  let y := word (groupCopyCyclicUnit modulus coset.2.2.length second)
  let packet := (cosetGeneratorPairFlatPacketProgram modulus).run
    (coset, (first.val, second.val))
  obtain ⟨_, hsumTyped, hfirstTyped, hsecondTyped⟩ :=
    cosetGeneratorPairFlatPacketProgram_typed
      modulus coset hvalid first second
  obtain ⟨_, hsumLength, hfirstLength, hsecondLength⟩ :=
    cosetGeneratorPairFlatPacketProgram_shape
      modulus coset hvalid first.val second.val
  obtain ⟨_, hsumCanonical, hfirstCanonical,
      hsecondCanonical⟩ :=
    cosetGeneratorPairFlatPacketProgram_canonical
      modulus coset hvalid first.val second.val
  have hsumPhase :
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (packet.2.1, input.2.2)) =
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) * phase (x + y) := by
    apply printedTranslate_phase P modulus embedding input coset
      phase hnormalized packet.2.1
      hsumLength hsumCanonical (x + y)
    have hxy : (x + y).val =
        (cosetTypedGeneratorHom modulus coset)
          (groupCopyCyclicUnit modulus coset.2.2.length first +
            groupCopyCyclicUnit modulus coset.2.2.length second) := by
      change (cosetTypedGeneratorHom modulus coset)
          (groupCopyCyclicUnit modulus coset.2.2.length first) +
          (cosetTypedGeneratorHom modulus coset)
            (groupCopyCyclicUnit modulus coset.2.2.length second) = _
      rw [map_add]
    rw [hxy]
    exact hsumTyped
  have hfirstPhase :
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (packet.2.2.1, input.2.2)) =
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) * phase x := by
    apply printedTranslate_phase P modulus embedding input coset
      phase hnormalized packet.2.2.1
      hfirstLength hfirstCanonical x
    exact hfirstTyped
  have hsecondPhase :
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (packet.2.2.2, input.2.2)) =
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) * phase y := by
    apply printedTranslate_phase P modulus embedding input coset
      phase hnormalized packet.2.2.2
      hsecondLength hsecondCanonical y
    exact hsecondTyped
  have hbaseWord : packet.1 = coset.2.1 := by
    simp [packet]
  rw [fixedCyclicCosetPairPhaseTripleProgram_run]
  simp only [Prod.mk.injEq, map_div₀ embedding]
  constructor
  · rw [hbaseWord]
    change embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (packet.2.1, input.2.2)) /
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) = phase (x + y)
    rw [hsumPhase]
    simp [hbase]
  constructor
  · rw [hbaseWord]
    change embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (packet.2.2.1, input.2.2)) /
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) = phase x
    rw [hfirstPhase]
    simp [hbase]
  · rw [hbaseWord]
    change embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (packet.2.2.2, input.2.2)) /
        embedding
          ((P.fieldQuadraticCoefficientWordProgram modulus).run
            (coset.2.1, input.2.2)) = phase y
    rw [hsecondPhase]
    simp [hbase]

/-- The complete paid Smith table is the exact normalized
generator Gram and phase row. The only extra hypothesis beyond the
pointwise source law is that the offset phase is nonzero, so division
by it preserves the normalized phase. -/
theorem fixedCyclicCosetFieldPhaseTable_semantic
    (hvalid : CosetValid modulus coset)
    (hnormalized : FixedCyclicCosetNormalizedPhase P modulus
      embedding input coset phase)
    (hbase : embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        (coset.2.1, input.2.2)) ≠ 0) :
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
           modulus coset.2.2.length i))) := by
  let word := (cosetTypedGeneratorHom modulus coset).rangeRestrict
  let unitPhase : Fin coset.2.2.length → ℂ :=
    fun i => phase (word (groupCopyCyclicUnit
      modulus coset.2.2.length i))
  let sumPhase : Fin coset.2.2.length →
      Fin coset.2.2.length → ℂ :=
    fun i j => phase
      (word (groupCopyCyclicUnit modulus coset.2.2.length i) +
        word (groupCopyCyclicUnit modulus coset.2.2.length j))
  let triples := (fixedCyclicCosetAllPhaseTriplesProgram
    P modulus).run (coset, input.2.2)
  have htriples :
      triples.map (fun triple =>
        (embedding triple.1,
          (embedding triple.2.1, embedding triple.2.2))) =
      (List.finRange coset.2.2.length).flatMap fun first =>
        (List.finRange coset.2.2.length).map fun second =>
          (sumPhase first second,
            (unitPhase first, unitPhase second)) := by
    change ((fixedCyclicCosetAllPhaseTriplesProgram P modulus).run
      (coset, input.2.2)).map (fun triple =>
        (embedding triple.1,
          (embedding triple.2.1, embedding triple.2.2))) = _
    rw [fixedCyclicCosetAllPhaseTriplesProgram_run,
      cosetAllGeneratorPairsProgram_eq_typed]
    simp only [allTypedGeneratorPairs, List.map_flatMap,
      List.map_map, Function.comp_def]
    congr 1
    funext first
    congr 1
    funext second
    exact fixedCyclicCosetPairPhaseTriple_embeds
      P modulus embedding input coset phase
      hvalid hnormalized hbase first second
  have htable :=
    P.quadraticSmithPhaseTableProgram_embeds_leftMajor
      embedding coset.2.2.length coset.2.2 rfl
      triples sumPhase unitPhase htriples
  rw [fixedCyclicCosetFieldPhaseTableProgram_run]
  simpa only [triples, List.ofFn_eq_map,
    groupCopyGeneratorGram, groupCopyPolarization,
    sumPhase, unitPhase, word] using htable

/-- On an accepted physical Gram, the source's pointwise normalized
quadratic law suffices for exact evaluation. The offset-zero and
radical-cancellation branches are handled separately; the remaining
branch uses the paid primary states and fixed caps. -/
theorem fixedCyclicQuadraticSourcePacket_value_exact_of_acceptedQuadratic
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (hpositive : 0 < modulus)
    (root : P.K) (hroot : IsPrimitiveRoot root modulus)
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
    obtain ⟨_, hvalid, _, _, _, _⟩ :=
      fixedCyclicQuadraticSmithNumericGramProgram_accepted_exact
        P modulus root hpositive input coset rows hpacket
    have hfield := fixedCyclicCosetFieldPhaseTable_semantic
      P modulus embedding input coset phase
      hvalid hnormalized hbase
    by_cases htrivial : ∀ r ∈ hquad.radical, phase r = 1
    · exact fixedCyclicQuadraticSourcePacket_value_exact_of_source
        P modulus hpositive root embedding hroot
        input coset rows hpacket phase hnormalized hquad
        htrivial hfield bounds hcap
    · push Not at htrivial
      obtain ⟨r, hr, hrphase⟩ := htrivial
      exact fixedCyclicQuadraticSourcePacket_nontrivialRadical_value
        P modulus hpositive root
        (fun p => root ^ (modulus /
          (p.val ^ modulus.factorization p.val)))
        bounds embedding
        (hroot.map_of_injective embedding.injective)
        input coset rows hpacket phase hnormalized hquad
        hfield r hr hrphase

end SymPlGH.Bridge
