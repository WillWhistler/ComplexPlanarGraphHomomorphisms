module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicPacketValue
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramWidthTransport

/-!
# Radical data from an accepted generic cyclic Gram

The Smith generator map is restricted to its actual range. This
retains redundant generators while identifying the printed kernel
with the kernel used by both paid radical programs. An accepted
root-power Gram and an exact field table then certify both radical
cardinality and the radical-character flag.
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

private theorem width_transport
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (modulus n k : ℕ) (hwidth : n = k)
    (field : List (List ℂ) × List ℂ)
    (word : (Fin k → ZMod modulus) →+ L)
    (hfield : field =
      (List.ofFn fun i : Fin k =>
        List.ofFn fun j : Fin k =>
          groupCopyGeneratorGram L phase modulus k word i j,
       List.ofFn fun i : Fin k =>
         phase (word (groupCopyCyclicUnit modulus k i)))) :
    field =
      (List.ofFn fun i : Fin n =>
        List.ofFn fun j : Fin n =>
          groupCopyGeneratorGram L phase modulus n
            (word.comp
              (coefficientWidthAddEquiv modulus n k
                hwidth).toAddMonoidHom) i j,
       List.ofFn fun i : Fin n =>
         phase ((word.comp
           (coefficientWidthAddEquiv modulus n k
             hwidth).toAddMonoidHom)
           (groupCopyCyclicUnit modulus n i))) := by
  cases hwidth
  simpa [coefficientWidthAddEquiv] using hfield

/-- The accepted generic Smith/Gram packet computes the radical
cardinality and tests its character on the actual Smith support.
The field-table premise is pointwise source semantics; all Smith,
numeric Gram, counting and Boolean operations are paid programs. -/
theorem fixedCyclicQuadraticAccepted_radicalCard_flag
    (embedding : P.K →+* ℂ)
    (hroot : IsPrimitiveRoot (embedding root) modulus)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord) (rows : List (List ℕ))
    (hpacket : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some rows))
    (phase : (cosetTypedGeneratorHom modulus coset).range → ℂ)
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
             modulus coset.2.2.length i)))) :
    (fixedCyclicQuadraticRadicalCardProgram P modulus
      hpositive root).run input =
        some (some (Nat.card hquad.radical)) ∧
      ((fixedCyclicQuadraticRadicalFlagProgram P modulus
        hpositive root).run input = some (some true) ↔
          ∀ r ∈ hquad.radical, phase r = 1) := by
  let : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let K := (cosetTypedGeneratorHom modulus coset).range
  let : Finite K := inferInstance
  let word : (Fin coset.2.2.length → ZMod modulus) →+ K :=
    (cosetTypedGeneratorHom modulus coset).rangeRestrict
  have hwordSurj : Function.Surjective word := by
    intro x
    obtain ⟨coefficients, hcoefficients⟩ := x.property
    exact ⟨coefficients, Subtype.ext hcoefficients⟩
  have hwordKer : Nat.card word.ker =
      Nat.card (cosetTypedGeneratorHom modulus coset).ker := by
    rw [show word.ker = (cosetTypedGeneratorHom modulus
      coset).ker from AddMonoidHom.ker_rangeRestrict _]
  obtain ⟨_, hvalid, _, hwidth, hrows, hpower⟩ :=
    fixedCyclicQuadraticSmithNumericGramProgram_accepted_exact
      P modulus root hpositive input coset rows hpacket
  let field := (fixedCyclicCosetFieldPhaseTableProgram
    P modulus).run (coset, input.2.2)
  obtain ⟨hfieldLength, hfieldRows, _⟩ :=
    fixedCyclicCosetFieldPhaseTableProgram_shape
      P modulus coset input.2.2
  have hsemantic :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
        (List.ofFn fun i : Fin coset.2.2.length =>
          List.ofFn fun j : Fin coset.2.2.length =>
            groupCopyGeneratorGram K phase modulus
              coset.2.2.length word i j,
         List.ofFn fun i : Fin coset.2.2.length =>
           phase (word (groupCopyCyclicUnit
             modulus coset.2.2.length i))) := by
    exact hfield
  have hread (first second : Fin coset.2.2.length) :
      embedding (((field.1[first.val]?.getD [])[second.val]?.getD 0)) =
        groupCopyGeneratorGram K phase modulus
          coset.2.2.length word first second := by
    have hfirst : first.val < field.1.length := by
      rw [hfieldLength]
      exact first.isLt
    have hsecond : second.val < field.1[first.val].length := by
      rw [hfieldRows field.1[first.val] (List.getElem_mem hfirst)]
      exact second.isLt
    have h := congrArg
      (fun matrix : List (List ℂ) =>
        ((matrix[first.val]?.getD [])[second.val]?.getD 0))
      (congrArg Prod.fst hsemantic)
    simpa [List.getElem?_map, hfirst, hsecond] using h
  let lifted : (Fin rows.length → ZMod modulus) →+ K :=
    word.comp (coefficientWidthAddEquiv modulus rows.length
      coset.2.2.length hwidth).toAddMonoidHom
  have hliftSurj : Function.Surjective lifted :=
    coefficientWidthLift_surjective modulus rows.length
      coset.2.2.length hwidth word hwordSurj
  have hkernel : Nat.card lifted.ker =
      Nat.card (cosetTypedGeneratorHom modulus coset).ker :=
    (coefficientWidthLift_ker_card modulus rows.length
      coset.2.2.length hwidth word).trans hwordKer
  have hentries (first second : Fin rows.length) :
      groupCopyGeneratorGram K phase modulus rows.length
        lifted first second =
          (embedding root) ^
            ((rows[first.val]?.getD [])[second.val]?.getD 0) := by
    rw [coefficientWidthLift_gram]
    simpa only [Fin.val_cast, map_pow] using
      ((congrArg embedding (hpower (Fin.cast hwidth first)
        (Fin.cast hwidth second))).trans
          (hread (Fin.cast hwidth first)
            (Fin.cast hwidth second))).symm
  have hpreimage (coefficients : Fin rows.length → ZMod modulus) :
      gramTypedRowHom modulus rows.length rows coefficients = 0 ↔
        lifted coefficients ∈ hquad.radical :=
    gramTypedRowHom_ker_iff_semantic_radical
      K phase hquad modulus rows.length hpositive
      (embedding root) hroot rows lifted hliftSurj hentries
      coefficients
  have hcard := fixedCyclicQuadraticRadicalCardProgram_accepted_exact
    P modulus hpositive root input coset rows hpacket
    lifted hliftSurj hquad.radical hpreimage hkernel
  have hshape :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
        (List.ofFn fun i : Fin rows.length =>
          List.ofFn fun j : Fin rows.length =>
            groupCopyPolarization K phase
              (lifted (groupCopyCyclicUnit modulus rows.length i))
              (lifted (groupCopyCyclicUnit modulus rows.length j)),
         List.ofFn fun i : Fin rows.length =>
           phase (lifted
             (groupCopyCyclicUnit modulus rows.length i))) := by
    simpa only [groupCopyGeneratorGram] using
      (width_transport K phase modulus rows.length
        coset.2.2.length hwidth
        (field.1.map (List.map embedding),
          field.2.map embedding) word hsemantic)
  have hflag := fixedCyclicQuadraticRadicalFlagProgram_accepted_iff
    P modulus hpositive root K phase hquad embedding
    input coset rows hpacket lifted hliftSurj hpreimage hshape
  exact ⟨hcard, hflag⟩

/-- The accepted Smith field table and numeric Gram discharge both
radical fields of the fully paid packet. The remaining primary-state
certificate can be supplied by the checked primary-source theorem. -/
theorem fixedCyclicQuadraticSourcePacket_value_exact_of_semanticTable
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
    [Fintype
      ((cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical)]
    [∀ p : modulus.primeFactors,
      Fintype (AddCommGroup.primaryComponent
        ((cosetTypedGeneratorHom modulus coset).range ⧸
          hquad.radical) p.val)]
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
    (htrivial : ∀ r ∈ hquad.radical, phase r = 1)
    (qbar :
      (cosetTypedGeneratorHom modulus coset).range ⧸
        hquad.radical → Circle)
    (hdesc : ∀ x : (cosetTypedGeneratorHom modulus coset).range,
      qbar ((QuotientAddGroup.mk' hquad.radical) x) =
        groupCopyCirclePhase hquad.norm_one x)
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
  obtain ⟨hcardOption, hflagIff⟩ :=
    fixedCyclicQuadraticAccepted_radicalCard_flag
      P modulus hpositive root embedding hroot input
      coset rows hpacket phase hquad hfield
  have hcard :
      ((fixedCyclicQuadraticSourcePacket P modulus hpositive
        root).radicalCard).run input =
          Nat.card hquad.radical := by
    change (fixedCyclicQuadraticTotalRadicalCardProgram P
      modulus hpositive root).run input = _
    rw [fixedCyclicQuadraticTotalRadicalCardProgram_run,
      hcardOption]
    rfl
  have hflag :
      ((fixedCyclicQuadraticSourcePacket P modulus hpositive
        root).radicalTrivial).run input = true := by
    change (fixedCyclicQuadraticTotalRadicalFlagProgram P
      modulus hpositive root).run input = true
    rw [fixedCyclicQuadraticTotalRadicalFlagProgram_run,
      hflagIff.mpr htrivial]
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
  exact fixedCyclicQuadraticSourcePacket_value_exact_of_accepted
    P modulus hpositive root embedding input coset hsolve
    phase hnormalized hquad htrivial qbar hdesc
    hcard hflag primeRoot bounds hcap hstates

end SymPlGH.Bridge
