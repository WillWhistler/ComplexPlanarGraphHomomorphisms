module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseWordSemantic
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramHomogeneousKernelCosetProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramRadicalSemanticBridge

/-!
# Paid character test on physical Smith generators

Every complete numeric generator word is evaluated by the physical
fixed-field quadratic word program. A source-paid equality test compares
each value with one, and the framed Boolean fold checks all generators.
The input list is the actual list printed by the homogeneous Smith
solver; no independent basis or enumeration is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Core
open FiniteNetworkCyclicSmith

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]

noncomputable abbrev E_presentedQuadraticSmithRadicalCharacterProgram (P : Presentation d) :=
  P.bitEncoding
noncomputable abbrev EL_presentedQuadraticSmithRadicalCharacterProgram (P : Presentation d) :=
  listBitEncoding (E_presentedQuadraticSmithRadicalCharacterProgram P)
noncomputable abbrev ELL_presentedQuadraticSmithRadicalCharacterProgram (P : Presentation d) :=
  listBitEncoding (EL_presentedQuadraticSmithRadicalCharacterProgram P)
noncomputable abbrev Field_presentedQuadraticSmithRadicalCharacterProgram (P : Presentation d) :=
  prodBitEncoding (ELL_presentedQuadraticSmithRadicalCharacterProgram P) (EL_presentedQuadraticSmithRadicalCharacterProgram P)
abbrev NL_presentedQuadraticSmithRadicalCharacterProgram := listBitEncoding natBitEncoding
abbrev NLL_presentedQuadraticSmithRadicalCharacterProgram := listBitEncoding NL_presentedQuadraticSmithRadicalCharacterProgram
noncomputable abbrev Source_presentedQuadraticSmithRadicalCharacterProgram (P : Presentation d) :=
  prodBitEncoding (Field_presentedQuadraticSmithRadicalCharacterProgram P) NL_presentedQuadraticSmithRadicalCharacterProgram
noncomputable abbrev RowSource (P : Presentation d) :=
  prodBitEncoding (Field_presentedQuadraticSmithRadicalCharacterProgram P) NLL_presentedQuadraticSmithRadicalCharacterProgram
noncomputable abbrev CosetSource (P : Presentation d) :=
  prodBitEncoding (Field_presentedQuadraticSmithRadicalCharacterProgram P) cosetEncoding

/-- Test one physically evaluated quadratic generator word against
the unit of the fixed field. -/
noncomputable def quadraticPhaseWordOneProgram
    (modulus : ℕ) :
    Program ((List (List P.K) × List P.K) × List ℕ)
      Bool (Source_presentedQuadraticSmithRadicalCharacterProgram P) boolBitEncoding := by
  let value := quadraticPhaseWordValueProgram P modulus
  let one : Program _ (List P.K) (Source_presentedQuadraticSmithRadicalCharacterProgram P) (EL_presentedQuadraticSmithRadicalCharacterProgram P) :=
    constant (Source_presentedQuadraticSmithRadicalCharacterProgram P) (EL_presentedQuadraticSmithRadicalCharacterProgram P) [1]
  let index : Program _ ℕ (Source_presentedQuadraticSmithRadicalCharacterProgram P) natBitEncoding :=
    (firstIndexFramedList (E_presentedQuadraticSmithRadicalCharacterProgram P)).comp
      (value.fanout one)
  let zero : Program _ ℕ (Source_presentedQuadraticSmithRadicalCharacterProgram P) natBitEncoding :=
    constant (Source_presentedQuadraticSmithRadicalCharacterProgram P) natBitEncoding 0
  exact equal.comp (index.fanout zero)

/-- The phase word test checks that the phase of a coefficient word is one. -/
@[simp] theorem quadraticPhaseWordOneProgram_run
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ) :
    (quadraticPhaseWordOneProgram P modulus).run
        (field, coefficients) =
      decide ((quadraticPhaseWordValueProgram P modulus).run
        (field, coefficients) = 1) := by
  by_cases h :
      (quadraticPhaseWordValueProgram P modulus).run
        (field, coefficients) = 1
  · simp [quadraticPhaseWordOneProgram, h, List.idxOf]
  · simp [quadraticPhaseWordOneProgram, List.idxOf]
    exact eq_comm

/-- Evaluate and test every physical generator word printed by the
homogeneous Smith solver. -/
noncomputable def quadraticPhaseWordGeneratorsOneProgram
    (modulus : ℕ) :
    Program ((List (List P.K) × List P.K) ×
      List (List ℕ)) Bool
      (RowSource P) boolBitEncoding :=
  allBoolFramedListProgram.comp
    (retainedWordRow
      (quadraticPhaseWordOneProgram P modulus))

/-- The generators test checks the phase word of every generator. -/
@[simp] theorem quadraticPhaseWordGeneratorsOneProgram_run
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (generators : List (List ℕ)) :
    (quadraticPhaseWordGeneratorsOneProgram P modulus).run
        (field, generators) =
      allBoolFramedListProgram.run
        (generators.map fun coefficients =>
          decide
            ((quadraticPhaseWordValueProgram P modulus).run
              (field, coefficients) = 1)) := by
  simp [quadraticPhaseWordGeneratorsOneProgram]

/-- The generators test succeeds exactly when every generator has phase one. -/
theorem quadraticPhaseWordGeneratorsOneProgram_eq_true_iff
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (generators : List (List ℕ)) :
    (quadraticPhaseWordGeneratorsOneProgram P modulus).run
        (field, generators) = true ↔
      ∀ coefficients ∈ generators,
        (quadraticPhaseWordValueProgram P modulus).run
          (field, coefficients) = 1 := by
  rw [quadraticPhaseWordGeneratorsOneProgram_run,
    allBoolFramedListProgram_eq_true_iff]
  simp

/-- The paid all-generators flag has the exact semantic meaning for
any fixed-width canonical Smith word list and its complete embedded
phase/Gram square. -/
theorem quadraticPhaseWordGeneratorsOneProgram_semantic_iff
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus width : ℕ)
    (field : List (List P.K) × List P.K)
    (generators : List (List ℕ))
    (generatorLift : (Fin width → ZMod modulus) →+ L)
    (hlength : ∀ word ∈ generators,
      word.length = width)
    (hcanonical : ∀ word ∈ generators,
      ∀ value ∈ word, value < modulus)
    (hshape :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
      (List.ofFn fun i : Fin width =>
        List.ofFn fun j : Fin width =>
          groupCopyPolarization L phase
            (generatorLift
              (groupCopyCyclicUnit modulus width i))
            (generatorLift
              (groupCopyCyclicUnit modulus width j)),
       List.ofFn fun i : Fin width =>
         phase (generatorLift
           (groupCopyCyclicUnit modulus width i)))) :
    (quadraticPhaseWordGeneratorsOneProgram P modulus).run
        (field, generators) = true ↔
      ∀ word ∈ generators,
        phase (generatorLift
          (cosetTypedVector modulus width word)) = 1 := by
  rw [quadraticPhaseWordGeneratorsOneProgram_eq_true_iff]
  apply forall_congr'
  intro word
  apply forall_congr'
  intro hword
  have hw := hlength word hword
  subst width
  have hvalue := quadraticPhaseWordValueProgram_embeds_fullTable
    P L phase hphase embedding modulus field word
      generatorLift (hcanonical word hword) hshape
  have htyped :
      cosetTypedVector modulus word.length word =
        (fun i : Fin word.length =>
          (word[i.val] : ZMod modulus)) := by
    funext i
    simp [cosetTypedVector]
  constructor
  · intro hunit
    have h := congrArg embedding hunit
    rw [hvalue, map_one] at h
    simpa [htyped] using h
  · intro hunit
    apply embedding.injective
    rw [hvalue, map_one]
    simpa [htyped] using hunit

/-- Read the actual Smith generator list from a physical coset and
run the paid fixed-field character test on every printed word. -/
noncomputable def quadraticCosetRadicalCharacterProgram
    (modulus : ℕ) :
    Program ((List (List P.K) × List P.K) × CosetWord)
      Bool (CosetSource P) boolBitEncoding := by
  let field : Program _ (List (List P.K) × List P.K)
      (CosetSource P) (Field_presentedQuadraticSmithRadicalCharacterProgram P) :=
    projectFirst (Field_presentedQuadraticSmithRadicalCharacterProgram P) cosetEncoding
  let coset : Program _ CosetWord
      (CosetSource P) cosetEncoding :=
    projectSecond (Field_presentedQuadraticSmithRadicalCharacterProgram P) cosetEncoding
  let payload : Program _ (List ℕ × List (List ℕ))
      (CosetSource P) (prodBitEncoding NL_presentedQuadraticSmithRadicalCharacterProgram NLL_presentedQuadraticSmithRadicalCharacterProgram) :=
    (projectSecond natBitEncoding
      (prodBitEncoding NL_presentedQuadraticSmithRadicalCharacterProgram NLL_presentedQuadraticSmithRadicalCharacterProgram)).comp coset
  let generators : Program _ (List (List ℕ))
      (CosetSource P) NLL_presentedQuadraticSmithRadicalCharacterProgram :=
    (projectSecond NL_presentedQuadraticSmithRadicalCharacterProgram NLL_presentedQuadraticSmithRadicalCharacterProgram).comp payload
  exact (quadraticPhaseWordGeneratorsOneProgram
    P modulus).comp (field.fanout generators)

/-- The coset radical character program tests the generators of the coset. -/
@[simp] theorem quadraticCosetRadicalCharacterProgram_run
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coset : CosetWord) :
    (quadraticCosetRadicalCharacterProgram P modulus).run
        (field, coset) =
      (quadraticPhaseWordGeneratorsOneProgram P modulus).run
        (field, coset.2.2) := by
  simp [quadraticCosetRadicalCharacterProgram]

/-- For the actual successful homogeneous Gram Smith run, the
physical Boolean flag is exactly the triviality test of the
quadratic phase on its radical. -/
theorem quadraticCosetRadicalCharacterProgram_radical_iff
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hrows : ∀ row ∈ rows,
      row.length = rows.length)
    (coset : CosetWord)
    (hrun :
      (gramHomogeneousKernelCosetProgram modulus
        hpositive).run rows = some coset)
    (hwidth : coset.1 = rows.length)
    (field : List (List P.K) × List P.K)
    (generatorLift : (Fin coset.1 → ZMod modulus) →+ L)
    (hliftSurjective : Function.Surjective generatorLift)
    (hpreimage : ∀ coefficients : Fin coset.1 → ZMod modulus,
      gramTypedRowHom modulus coset.1 rows coefficients = 0 ↔
        generatorLift coefficients ∈ hphase.radical)
    (hshape :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
      (List.ofFn fun i : Fin coset.1 =>
        List.ofFn fun j : Fin coset.1 =>
          groupCopyPolarization L phase
            (generatorLift
              (groupCopyCyclicUnit modulus coset.1 i))
            (generatorLift
              (groupCopyCyclicUnit modulus coset.1 j)),
       List.ofFn fun i : Fin coset.1 =>
         phase (generatorLift
           (groupCopyCyclicUnit modulus coset.1 i)))) :
    (quadraticCosetRadicalCharacterProgram P modulus).run
        (field, coset) = true ↔
      ∀ radical ∈ hphase.radical,
        phase radical = 1 := by
  have hvalid : CosetValid modulus coset :=
    (gramHomogeneousKernelCosetProgram_some_exact
      modulus hpositive rows coset hrun).2.1
  have hsemantic :=
    quadraticPhaseWordGeneratorsOneProgram_semantic_iff
      P L phase hphase embedding modulus coset.1
      field coset.2.2 generatorLift
      (fun word hword =>
        (hvalid.2.2.2.2 word hword).1)
      (fun word hword =>
        (hvalid.2.2.2.2 word hword).2)
      hshape
  have hindex :
      (∀ word ∈ coset.2.2,
        phase (generatorLift
          (cosetTypedVector modulus coset.1 word)) = 1) ↔
      ∀ index : Fin coset.2.2.length,
        phase (generatorLift
          (cosetTypedGenerator modulus coset index)) = 1 := by
    constructor
    · intro h index
      have hi := h coset.2.2[index.val]
        (List.getElem_mem index.isLt)
      simpa [cosetTypedGenerator] using hi
    · intro h word hword
      obtain ⟨index, rfl⟩ :=
        List.mem_iff_get.mp hword
      simpa [cosetTypedGenerator] using h index
  have hradical :=
    gramHomogeneousKernelCosetProgram_radical_phase_iff
      hphase modulus hpositive rows hrows coset hrun
        hwidth generatorLift hliftSurjective hpreimage
  rw [quadraticCosetRadicalCharacterProgram_run]
  exact hsemantic.trans (hindex.trans hradical.symm)

/-- Solve the homogeneous numeric Gram system, then test the
quadratic phase on its actual printed radical generators. A failed
solver run remains an explicit absent result. -/
noncomputable def quadraticGramRadicalCharacterProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program ((List (List P.K) × List P.K) ×
      List (List ℕ)) (Option Bool)
      (RowSource P) (optionBitEncoding boolBitEncoding) := by
  let In := RowSource P
  let field : Program _ (List (List P.K) × List P.K)
      In (Field_presentedQuadraticSmithRadicalCharacterProgram P) := projectFirst (Field_presentedQuadraticSmithRadicalCharacterProgram P) NLL_presentedQuadraticSmithRadicalCharacterProgram
  let rows : Program _ (List (List ℕ)) In NLL_presentedQuadraticSmithRadicalCharacterProgram :=
    projectSecond (Field_presentedQuadraticSmithRadicalCharacterProgram P) NLL_presentedQuadraticSmithRadicalCharacterProgram
  let cosetOption : Program _ (Option CosetWord) In
      (optionBitEncoding cosetEncoding) :=
    (gramHomogeneousKernelCosetProgram modulus
      hpositive).comp rows
  let present : Program _ Bool In boolBitEncoding :=
    (optionIsSome cosetEncoding).comp cosetOption
  let coset : Program _ CosetWord In cosetEncoding :=
    (optionGetD cosetEncoding
      (0, ([], []))).comp cosetOption
  let accepted : Program _ (Option Bool) In
      (optionBitEncoding boolBitEncoding) :=
    (optionSome boolBitEncoding).comp
      ((quadraticCosetRadicalCharacterProgram
        P modulus).comp (field.fanout coset))
  let rejected : Program _ (Option Bool) In
      (optionBitEncoding boolBitEncoding) :=
    constant In (optionBitEncoding boolBitEncoding) none
  exact (selectByBool
    (optionBitEncoding boolBitEncoding)).comp
      (present.fanout (accepted.fanout rejected))

/-- The Gram radical character program tests the generators of the Gram kernel. -/
@[simp] theorem quadraticGramRadicalCharacterProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (field : List (List P.K) × List P.K)
    (rows : List (List ℕ)) :
    (quadraticGramRadicalCharacterProgram P modulus
      hpositive).run (field, rows) =
      ((gramHomogeneousKernelCosetProgram modulus
        hpositive).run rows).map fun coset =>
          (quadraticCosetRadicalCharacterProgram
            P modulus).run (field, coset) := by
  simp only [quadraticGramRadicalCharacterProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    optionIsSome_run, optionGetD_run,
    optionSome_run, constant_run, selectByBool_run]
  cases h : (gramHomogeneousKernelCosetProgram modulus
    hpositive).run rows <;> simp

/-- A square Gram source always produces a Boolean answer: the
homogeneous system contains zero, so the paid Smith solve succeeds. -/
theorem quadraticGramRadicalCharacterProgram_exists_some
    (modulus : ℕ) (hpositive : 0 < modulus)
    (field : List (List P.K) × List P.K)
    (rows : List (List ℕ))
    (hrows : ∀ row ∈ rows,
      row.length = rows.length) :
    ∃ result : Bool,
      (quadraticGramRadicalCharacterProgram P modulus
        hpositive).run (field, rows) = some result := by
  obtain ⟨coset, hrun⟩ :=
    gramHomogeneousKernelCosetProgram_exists_some
      modulus hpositive rows hrows
  refine ⟨(quadraticCosetRadicalCharacterProgram
    P modulus).run (field, coset), ?_⟩
  rw [quadraticGramRadicalCharacterProgram_run, hrun]
  rfl

/-- On a square accepted Gram source, the physical solve succeeds
and the returned Boolean exactly tests radical-character triviality. -/
theorem quadraticGramRadicalCharacterProgram_semantic_iff
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hrows : ∀ row ∈ rows,
      row.length = rows.length)
    (field : List (List P.K) × List P.K)
    (generatorLift :
      (Fin rows.length → ZMod modulus) →+ L)
    (hliftSurjective : Function.Surjective generatorLift)
    (hpreimage : ∀ coefficients : Fin rows.length → ZMod modulus,
      gramTypedRowHom modulus rows.length rows coefficients = 0 ↔
        generatorLift coefficients ∈ hphase.radical)
    (hshape :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
      (List.ofFn fun i : Fin rows.length =>
        List.ofFn fun j : Fin rows.length =>
          groupCopyPolarization L phase
            (generatorLift
              (groupCopyCyclicUnit modulus rows.length i))
            (generatorLift
              (groupCopyCyclicUnit modulus rows.length j)),
       List.ofFn fun i : Fin rows.length =>
         phase (generatorLift
           (groupCopyCyclicUnit modulus rows.length i)))) :
    (quadraticGramRadicalCharacterProgram P modulus
        hpositive).run (field, rows) = some true ↔
      ∀ radical ∈ hphase.radical,
        phase radical = 1 := by
  obtain ⟨coset, hrun⟩ :=
    gramHomogeneousKernelCosetProgram_exists_some
      modulus hpositive rows hrows
  have hwidth : coset.1 = rows.length :=
    (gramHomogeneousKernelCosetProgram_some_exact
      modulus hpositive rows coset hrun).1
  rcases coset with ⟨width, offset, generators⟩
  dsimp at hwidth
  subst width
  rw [quadraticGramRadicalCharacterProgram_run,
    hrun]
  simp only [Option.map_some, Option.some.injEq]
  exact quadraticCosetRadicalCharacterProgram_radical_iff
    P L phase hphase embedding modulus hpositive rows
      hrows (rows.length, (offset, generators)) hrun
      rfl field generatorLift hliftSurjective
      hpreimage hshape

end SymPlGH.Bridge
