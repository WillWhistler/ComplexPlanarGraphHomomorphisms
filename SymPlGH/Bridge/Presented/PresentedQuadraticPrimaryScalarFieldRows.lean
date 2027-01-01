module

public import SymPlGH.Core.Finite.FinitePrimaryProjectionNaturality
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticTwoGeneratorReconstruction
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPolarRootIndexProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPolarNumericRowsProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPolarTorsionSource
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithNumericPolarSound
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Statement.FieldQuadraticPairValueRowProgram

/-!
# Fixed-field phase rows for primary projected generators

The primary projector is multiplication by a scalar depending only
on the fixed exponent. A normalized quadratic generator phase uses
its own value and self-polarization; cross polarization uses the
square of the scalar. These formulas retain the 2-primary phase
terms and stay in the original presentation field.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

noncomputable abbrev FieldPair :=
  prodBitEncoding P.bitEncoding P.bitEncoding
noncomputable abbrev PresentedQuadraticPrimaryScalarFieldRows.FieldRow :=
  listBitEncoding P.bitEncoding
open PresentedQuadraticPrimaryScalarFieldRows
noncomputable abbrev PresentedQuadraticPrimaryScalarFieldRows.FieldRows :=
  listBitEncoding (FieldRow P)
noncomputable abbrev PresentedQuadraticPrimaryScalarFieldRows.FieldTable :=
  prodBitEncoding (FieldRow P) (FieldRows P)
abbrev NumericRows :=
  listBitEncoding (listBitEncoding natBitEncoding)

/-- Evaluate a primary projected generator's normalized field phase
from its original phase and self-polarization. -/
noncomputable def Presentation.primaryScalarPhaseProgram
    (scalar : ℕ) :
    Program (P.K × P.K) P.K
      (FieldPair P) P.bitEncoding := by
  let first : Program _ P.K (FieldPair P)
      P.bitEncoding :=
    projectFirst P.bitEncoding P.bitEncoding
  let second : Program _ P.K (FieldPair P)
      P.bitEncoding :=
    projectSecond P.bitEncoding P.bitEncoding
  exact P.multiplicationProgram.comp
    (((P.fieldFixedPowerProgram scalar).comp first).fanout
      ((P.fieldFixedPowerProgram
        (scalar.choose 2)).comp second))

/-- The scalar phase program computes `q ^ s * b ^ (s choose 2)`. -/
@[simp] theorem Presentation.primaryScalarPhaseProgram_run
    (scalar : ℕ) (q b : P.K) :
    (P.primaryScalarPhaseProgram scalar).run
      (q, b) =
        q ^ scalar * b ^ (scalar.choose 2) := by
  simp [Presentation.primaryScalarPhaseProgram]

/-- Cross polarization of two primary projected generators is the
original polarization raised to the square of the fixed scalar. -/
noncomputable def Presentation.primaryScalarPolarProgram
    (scalar : ℕ) :
    Program P.K P.K P.bitEncoding P.bitEncoding :=
  P.fieldFixedPowerProgram (scalar * scalar)

/-- The scalar polar program computes `b ^ (s * s)`. -/
@[simp] theorem Presentation.primaryScalarPolarProgram_run
    (scalar : ℕ) (b : P.K) :
    (P.primaryScalarPolarProgram scalar).run b =
      b ^ (scalar * scalar) := by
  simp [Presentation.primaryScalarPolarProgram]

/-- Apply the fixed scalar phase formula to a framed row of paid
`(phase, self-polarization)` packets. -/
noncomputable def Presentation.primaryScalarPhaseRowProgram
    (scalar : ℕ) :
    Program (List (P.K × P.K)) (List P.K)
      (listBitEncoding (FieldPair P))
      (FieldRow P) :=
  mapFramedList (P.primaryScalarPhaseProgram scalar)

/-- The scalar phase row program applies the scalar phase to each packet. -/
@[simp] theorem Presentation.primaryScalarPhaseRowProgram_run
    (scalar : ℕ) (packets : List (P.K × P.K)) :
    (P.primaryScalarPhaseRowProgram scalar).run
      packets =
      packets.map (fun packet =>
        packet.1 ^ scalar *
          packet.2 ^ (scalar.choose 2)) := by
  simp [Presentation.primaryScalarPhaseRowProgram,
    mapFramedList_run]

/-- Apply the same fixed scalar cross formula to every physically
framed polarization cell. -/
noncomputable def Presentation.primaryScalarPolarRowsProgram
    (scalar : ℕ) :
    Program (List (List P.K)) (List (List P.K))
      (FieldRows P) (FieldRows P) :=
  mapFramedList
    (mapFramedList (P.primaryScalarPolarProgram scalar))

/-- The scalar polar rows program applies the scalar polar to each entry. -/
@[simp] theorem Presentation.primaryScalarPolarRowsProgram_run
    (scalar : ℕ) (rows : List (List P.K)) :
    (P.primaryScalarPolarRowsProgram scalar).run
      rows =
      rows.map (fun row =>
        row.map (fun b => b ^ (scalar * scalar))) := by
  simp [Presentation.primaryScalarPolarRowsProgram,
    mapFramedList_run]

/-- Extract the physical diagonal of a framed polarization square.
An absent cell takes the identity; accepted Smith tables are square. -/
noncomputable def Presentation.fieldPolarDiagonalProgram :
    Program (List (List P.K)) (List P.K)
      (FieldRows P) (FieldRow P) :=
  (mapFramedList
    (selectFramedListGetD P.bitEncoding 1)).comp
      (enumerateFramedList (FieldRow P))

/-- The polar diagonal program reads the diagonal of the polar rows. -/
@[simp] theorem Presentation.fieldPolarDiagonalProgram_run
    (rows : List (List P.K)) :
    P.fieldPolarDiagonalProgram.run rows =
      rows.mapIdx (fun index row =>
        row[index]?.getD 1) := by
  simp [Presentation.fieldPolarDiagonalProgram,
    mapFramedList_run, enumerateFramedList_run,
    List.mapIdx_eq_ofFn, Function.comp_def]

/-- Source-paid assembly of every projected generator phase from
the complete original phase row and polarization square. -/
noncomputable def Presentation.primaryScalarPhaseFromTableProgram
    (scalar : ℕ) :
    Program (List P.K × List (List P.K))
      (List P.K) (FieldTable P) (FieldRow P) := by
  let phases : Program _ (List P.K)
      (FieldTable P) (FieldRow P) :=
    projectFirst (FieldRow P) (FieldRows P)
  let rows : Program _ (List (List P.K))
      (FieldTable P) (FieldRows P) :=
    projectSecond (FieldRow P) (FieldRows P)
  let diagonal : Program _ (List P.K)
      (FieldTable P) (FieldRow P) :=
    P.fieldPolarDiagonalProgram.comp rows
  let packets : Program _ (List (P.K × P.K))
      (FieldTable P)
      (listBitEncoding (FieldPair P)) :=
    (zipFramedListsWithDefault
      P.bitEncoding P.bitEncoding 1).comp
        (phases.fanout diagonal)
  exact (P.primaryScalarPhaseRowProgram
    scalar).comp packets

/-- The scalar phase program reads the phase from the table. -/
@[simp] theorem Presentation.primaryScalarPhaseFromTableProgram_run
    (scalar : ℕ)
    (phases : List P.K)
    (rows : List (List P.K)) :
    (P.primaryScalarPhaseFromTableProgram
      scalar).run (phases, rows) =
      phases.mapIdx (fun index q =>
        q ^ scalar *
          ((rows[index]?.getD [])[index]?.getD 1) ^
            (scalar.choose 2)) := by
  simp only [Presentation.primaryScalarPhaseFromTableProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    P.fieldPolarDiagonalProgram_run,
    zipFramedListsWithDefault_run,
    P.primaryScalarPhaseRowProgram_run]
  simp only [List.mapIdx_eq_ofFn,
    List.map_ofFn, List.ofFn_inj]
  funext i
  by_cases hi : i.val < rows.length
  · simp [hi]
  · simp [hi]

/-- Assemble the complete projected phase row and field
polarization square from an original Smith field table. -/
noncomputable def Presentation.primaryScalarFieldTableProgram
    (scalar : ℕ) :
    Program (List P.K × List (List P.K))
      (List P.K × List (List P.K))
      (FieldTable P) (FieldTable P) := by
  let rows : Program _ (List (List P.K))
      (FieldTable P) (FieldRows P) :=
    projectSecond (FieldRow P) (FieldRows P)
  exact (P.primaryScalarPhaseFromTableProgram
    scalar).fanout
      ((P.primaryScalarPolarRowsProgram
        scalar).comp rows)

/-- The scalar field table program computes the scaled phases and polar rows. -/
@[simp] theorem Presentation.primaryScalarFieldTableProgram_run
    (scalar : ℕ)
    (phases : List P.K)
    (rows : List (List P.K)) :
    (P.primaryScalarFieldTableProgram scalar).run
      (phases, rows) =
      ((P.primaryScalarPhaseFromTableProgram
          scalar).run (phases, rows),
       (P.primaryScalarPolarRowsProgram
          scalar).run rows) := rfl

/-- The projected table's polarizations are immediately converted
to canonical prime-power Gram rows, with an explicit optional
failure if any physical root lookup is absent. -/
noncomputable def Presentation.primaryScalarNumericTableProgram
    [BEq P.K] [LawfulBEq P.K]
    (scalar modulus : ℕ) (root : P.K) :
    Program (List P.K × List (List P.K))
      (List P.K × Option (List (List ℕ)))
      (FieldTable P)
      (prodBitEncoding (FieldRow P)
        (optionBitEncoding NumericRows)) := by
  let rows : Program _ (List (List P.K))
      (FieldTable P) (FieldRows P) :=
    projectSecond (FieldRow P) (FieldRows P)
  let projected : Program _ (List (List P.K))
      (FieldTable P) (FieldRows P) :=
    (P.primaryScalarPolarRowsProgram scalar).comp rows
  let indexed :=
    (P.quadraticPolarRootRowsProgram
      modulus root).comp projected
  let numeric :=
    (quadraticAcceptPolarRootRowsProgram
      modulus).comp indexed
  exact (P.primaryScalarPhaseFromTableProgram
    scalar).fanout numeric

/-- The numeric table program computes the numeric phase table. -/
@[simp] theorem Presentation.primaryScalarNumericTableProgram_run
    [BEq P.K] [LawfulBEq P.K]
    (scalar modulus : ℕ) (root : P.K)
    (phases : List P.K)
    (rows : List (List P.K)) :
    (P.primaryScalarNumericTableProgram
      scalar modulus root).run (phases, rows) =
      ((P.primaryScalarPhaseFromTableProgram
          scalar).run (phases, rows),
       (quadraticAcceptPolarRootRowsProgram
          modulus).run
            ((P.quadraticPolarRootRowsProgram
              modulus root).run
                ((P.primaryScalarPolarRowsProgram
                  scalar).run rows))) := rfl

end SymPlGH.Statement

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)

/-- The scalar phase embeds as the phase of the scaled element. -/
theorem Presentation.primaryScalarPhaseProgram_semantic
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (x : A) (q b : P.K)
    (hq : embedding q = phase x)
    (hb : embedding b =
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun z => phase z.val)
        ⟨x, trivial⟩ ⟨x, trivial⟩) :
    embedding
      ((P.primaryScalarPhaseProgram
        (fixedExponentPrimaryProjectionScalar
          e he p)).run (q, b)) =
      phase
        ((fixedExponentPrimaryProjection
          e he hkill p x).val) := by
  let t := fixedExponentPrimaryProjectionScalar
    e he p
  rw [P.primaryScalarPhaseProgram_run,
    map_mul, map_pow, map_pow, hq, hb]
  rw [← fixedExponent_primary_projection_scalar_apply
    e he hkill p x]
  exact (hphase.phase_nsmul t
    (⟨x, trivial⟩ : (⊤ : AddSubgroup A))).symm

/-- The scalar polar embeds as the polar value of the scaled elements. -/
theorem Presentation.primaryScalarPolarProgram_semantic
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (x y : A) (b : P.K)
    (hb : embedding b =
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun z => phase z.val)
        ⟨x, trivial⟩ ⟨y, trivial⟩) :
    embedding
      ((P.primaryScalarPolarProgram
        (fixedExponentPrimaryProjectionScalar
          e he p)).run b) =
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun z => phase z.val)
        ⟨(fixedExponentPrimaryProjection
          e he hkill p x).val, trivial⟩
        ⟨(fixedExponentPrimaryProjection
          e he hkill p y).val, trivial⟩ := by
  let t := fixedExponentPrimaryProjectionScalar
    e he p
  rw [P.primaryScalarPolarProgram_run, map_pow, hb]
  rw [← fixedExponent_primary_projection_scalar_apply
    e he hkill p x,
    ← fixedExponent_primary_projection_scalar_apply
      e he hkill p y]
  change
    groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun z => phase z.val)
        ⟨x, trivial⟩ ⟨y, trivial⟩ ^ (t * t) =
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun z => phase z.val)
        (t • (⟨x, trivial⟩ : (⊤ : AddSubgroup A)))
        (t • (⟨y, trivial⟩ : (⊤ : AddSubgroup A)))
  rw [hphase.polar_nsmul_left,
    hphase.polar_nsmul_right, pow_mul]

/-- A primitive root for the fixed common modulus yields a primitive
root for every canonical prime-power component inside the same field. -/
theorem fixedExponent_primary_root_primitive
    (e : ℕ) (he : 0 < e)
    (p : e.primeFactors)
    (root : P.K)
    (hroot : IsPrimitiveRoot root e) :
    IsPrimitiveRoot
      (root ^
        (e / (p.val ^ e.factorization p.val)))
      (p.val ^ e.factorization p.val) := by
  have hdiv := fixedExponent_primary_modulus_dvd
    e he p
  apply hroot.pow he
  exact (Nat.div_mul_cancel hdiv).symm

/-- The complete projected table preserves the normalized phase
and polarization of the named primary generators, including the
self-polarization correction needed at the prime two. -/
theorem Presentation.primaryScalarFieldTableProgram_semantic
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun z => phase z.val))
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (width : ℕ) (generators : Fin width → A)
    (q : Fin width → P.K)
    (b : Fin width → Fin width → P.K)
    (hq : ∀ i, embedding (q i) = phase (generators i))
    (hb : ∀ i j, embedding (b i j) =
      groupCopyPolarization
        (⊤ : AddSubgroup A) (fun z => phase z.val)
        ⟨generators i, trivial⟩
        ⟨generators j, trivial⟩) :
    let result := (P.primaryScalarFieldTableProgram
      (fixedExponentPrimaryProjectionScalar e he p)).run
        (List.ofFn q,
          List.ofFn (fun i => List.ofFn (b i)))
    result.1.map embedding =
        List.ofFn (fun i : Fin width =>
          phase ((fixedExponentPrimaryProjection
            e he hkill p (generators i)).val)) ∧
      result.2.map (List.map embedding) =
        List.ofFn (fun i : Fin width =>
          List.ofFn (fun j : Fin width =>
            groupCopyPolarization
              (⊤ : AddSubgroup A) (fun z => phase z.val)
              ⟨(fixedExponentPrimaryProjection
                e he hkill p (generators i)).val, trivial⟩
              ⟨(fixedExponentPrimaryProjection
                e he hkill p (generators j)).val, trivial⟩)) := by
  constructor
  · simp only [P.primaryScalarFieldTableProgram_run,
      P.primaryScalarPhaseFromTableProgram_run,
      List.mapIdx_eq_ofFn, List.map_ofFn]
    simp only [List.length_ofFn, List.get_ofFn,
      List.getElem?_ofFn]
    apply List.ofFn_inj.mpr
    funext i
    simpa using Presentation.primaryScalarPhaseProgram_semantic P
      phase hphase embedding e he hkill p
      (generators i) (q i) (b i i) (hq i) (hb i i)
  · simp only [P.primaryScalarFieldTableProgram_run,
      P.primaryScalarPolarRowsProgram_run,
      List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext i
    simp only [Function.comp_apply, List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext j
    simpa using Presentation.primaryScalarPolarProgram_semantic P
      phase hphase embedding e he hkill p
      (generators i) (generators j) (b i j) (hb i j)

/-- For a fixed primitive common-modulus root, every entry of the
projected polarization square is accepted by the paid prime-power
root-index guard. The output is a canonical numeric square. -/
theorem Presentation.primaryScalarNumericTableProgram_accept
    {A : Type*} [AddCommGroup A]
    [BEq P.K] [LawfulBEq P.K]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun z => phase z.val))
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (root : P.K) (hroot : IsPrimitiveRoot root e)
    (width : ℕ) (generators : Fin width → A)
    (q : Fin width → P.K)
    (b : Fin width → Fin width → P.K)
    (hq : ∀ i, embedding (q i) = phase (generators i))
    (hb : ∀ i j, embedding (b i j) =
      groupCopyPolarization
        (⊤ : AddSubgroup A) (fun z => phase z.val)
        ⟨generators i, trivial⟩
        ⟨generators j, trivial⟩) :
    ∃ numeric : List (List ℕ),
      (P.primaryScalarNumericTableProgram
        (fixedExponentPrimaryProjectionScalar e he p)
        (p.val ^ e.factorization p.val)
        (root ^ (e / (p.val ^ e.factorization p.val)))).run
          (List.ofFn q,
            List.ofFn (fun i => List.ofFn (b i))) =
        ((P.primaryScalarPhaseFromTableProgram
          (fixedExponentPrimaryProjectionScalar e he p)).run
            (List.ofFn q,
              List.ofFn (fun i => List.ofFn (b i))),
          some numeric) ∧
      numeric.length = width ∧
      ∀ row ∈ numeric,
        row.length = width ∧
        ∀ value ∈ row,
          value < p.val ^ e.factorization p.val := by
  let m := p.val ^ e.factorization p.val
  let rootPrimary := root ^ (e / m)
  let scalar := fixedExponentPrimaryProjectionScalar e he p
  let originalRows : List (List P.K) :=
    List.ofFn (fun i : Fin width => List.ofFn (b i))
  let projectedRows :=
    (P.primaryScalarPolarRowsProgram scalar).run originalRows
  let projectedGenerators : List (⊤ : AddSubgroup A) :=
    List.ofFn (fun i : Fin width =>
      (⟨(fixedExponentPrimaryProjection
        e he hkill p (generators i)).val, trivial⟩ :
          (⊤ : AddSubgroup A)))
  have hsemantic :=
    Presentation.primaryScalarFieldTableProgram_semantic P
      phase hphase embedding e he hkill p
      width generators q b hq hb
  have hrows : projectedRows.map (List.map embedding) =
      projectedGenerators.map fun x =>
        projectedGenerators.map fun y =>
          groupCopyPolarization
            (⊤ : AddSubgroup A) (fun z => phase z.val)
            x y := by
    simpa [projectedRows, projectedGenerators,
      originalRows, scalar, List.map_ofFn,
      Function.comp_def] using hsemantic.2
  have hkillGenerators : ∀ generator ∈ projectedGenerators,
      m • generator = 0 := by
    intro generator hgen
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hgen
    apply Subtype.ext
    change m •
      (fixedExponentPrimaryProjection
        e he hkill p (generators i)).val = 0
    simpa [m] using congrArg Subtype.val
      (fixedExponent_primary_component_killed_self
        e he hkill p
        (fixedExponentPrimaryProjection
          e he hkill p (generators i)))
  have hm : 0 < m := by
    exact pow_pos
      (Nat.prime_of_mem_primeFactors p.property).pos _
  have hrootPrimary : IsPrimitiveRoot rootPrimary m :=
    fixedExponent_primary_root_primitive P
      e he p root hroot
  obtain ⟨exponents, hpower, haccept⟩ :=
    P.quadraticPolarRootRows_accept_of_embedded_generators
      (fun x : (⊤ : AddSubgroup A) => phase x.val)
      hphase embedding m rootPrimary hm hrootPrimary
      projectedRows projectedGenerators hrows hkillGenerators
  let numeric := exponents.map fun row => row.map Fin.val
  refine ⟨numeric, ?_, ?_, ?_⟩
  · rw [P.primaryScalarNumericTableProgram_run]
    change
      ((P.primaryScalarPhaseFromTableProgram scalar).run
          (List.ofFn q, originalRows),
        (quadraticAcceptPolarRootRowsProgram m).run
          ((P.quadraticPolarRootRowsProgram
            m rootPrimary).run projectedRows)) =
        ((P.primaryScalarPhaseFromTableProgram scalar).run
          (List.ofFn q, originalRows), some numeric)
    rw [haccept]
  · change (exponents.map fun row => row.map Fin.val).length = width
    simp only [List.length_map]
    have hlength := congrArg List.length hpower
    simpa [projectedRows, originalRows] using hlength.symm
  · intro row hrow
    obtain ⟨sourceRow, hsource, rfl⟩ :=
      List.mem_map.mp hrow
    constructor
    · rw [List.length_map]
      have hsquare : ∀ r ∈ projectedRows,
          r.length = width := by
        simp [projectedRows, originalRows]
      have hsourceRow : sourceRow.map
          (fun index => rootPrimary ^ index.val) ∈
          projectedRows := by
        rw [hpower]
        exact List.mem_map.mpr
          ⟨sourceRow, hsource, rfl⟩
      simpa using hsquare _ hsourceRow
    · intro value hvalue
      obtain ⟨index, _, rfl⟩ :=
        List.mem_map.mp hvalue
      exact index.isLt

/-- Every accepted primary numeric residue denotes the actual
polarization of the corresponding projected generators. This is
the root-power invariant consumed by a prime-power source state. -/
theorem Presentation.primaryScalarNumericTableProgram_semantic_entry
    {A : Type*} [AddCommGroup A]
    [BEq P.K] [LawfulBEq P.K]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun z => phase z.val))
    (embedding : P.K →+* ℂ)
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (root : P.K)
    (width : ℕ) (generators : Fin width → A)
    (q : Fin width → P.K)
    (b : Fin width → Fin width → P.K)
    (hq : ∀ i, embedding (q i) = phase (generators i))
    (hb : ∀ i j, embedding (b i j) =
      groupCopyPolarization
        (⊤ : AddSubgroup A) (fun z => phase z.val)
        ⟨generators i, trivial⟩
        ⟨generators j, trivial⟩)
    (numeric : List (List ℕ))
    (haccept :
      (P.primaryScalarNumericTableProgram
        (fixedExponentPrimaryProjectionScalar e he p)
        (p.val ^ e.factorization p.val)
        (root ^ (e / (p.val ^ e.factorization p.val)))).run
          (List.ofFn q,
            List.ofFn (fun i => List.ofFn (b i))) =
        ((P.primaryScalarPhaseFromTableProgram
          (fixedExponentPrimaryProjectionScalar e he p)).run
            (List.ofFn q,
              List.ofFn (fun i => List.ofFn (b i))),
          some numeric))
    (i j : Fin width) :
    groupCopyPolarization
        (⊤ : AddSubgroup A) (fun z => phase z.val)
        ⟨(fixedExponentPrimaryProjection
          e he hkill p (generators i)).val, trivial⟩
        ⟨(fixedExponentPrimaryProjection
          e he hkill p (generators j)).val, trivial⟩ =
      (embedding
        (root ^ (e / (p.val ^ e.factorization p.val)))) ^
        ((numeric[i.val]?.getD [])[j.val]?.getD 0) := by
  let m := p.val ^ e.factorization p.val
  let rootPrimary := root ^ (e / m)
  let scalar := fixedExponentPrimaryProjectionScalar e he p
  let originalRows : List (List P.K) :=
    List.ofFn (fun first : Fin width => List.ofFn (b first))
  let projectedRows :=
    (P.primaryScalarPolarRowsProgram scalar).run originalRows
  have htable :=
    Presentation.primaryScalarFieldTableProgram_semantic P
      phase hphase embedding e he hkill p
      width generators q b hq hb
  have hshape : projectedRows.length = width ∧
      ∀ row ∈ projectedRows, row.length = width := by
    simp [projectedRows, originalRows]
  have hcell (first second : Fin width) :
      embedding
        ((projectedRows[first.val]?.getD [])[second.val]?.getD 0) =
        groupCopyPolarization
          (⊤ : AddSubgroup A) (fun z => phase z.val)
          ⟨(fixedExponentPrimaryProjection
            e he hkill p (generators first)).val, trivial⟩
          ⟨(fixedExponentPrimaryProjection
            e he hkill p (generators second)).val, trivial⟩ := by
    have h := congrArg
      (fun rows : List (List ℂ) =>
        ((rows[first.val]?.getD [])[second.val]?.getD 0))
      htable.2
    simpa [projectedRows, originalRows] using h
  have hnumeric :
      (quadraticAcceptPolarRootRowsProgram m).run
        ((P.quadraticPolarRootRowsProgram
          m rootPrimary).run projectedRows) = some numeric := by
    have h := congrArg Prod.snd haccept
    simpa only [P.primaryScalarNumericTableProgram_run,
      projectedRows, originalRows, scalar, m,
      rootPrimary] using h
  exact P.quadraticPolarRootRows_accept_semantic_entry
    m width rootPrimary embedding projectedRows numeric
    (fun first second =>
      groupCopyPolarization
        (⊤ : AddSubgroup A) (fun z => phase z.val)
        ⟨(fixedExponentPrimaryProjection
          e he hkill p (generators first)).val, trivial⟩
        ⟨(fixedExponentPrimaryProjection
          e he hkill p (generators second)).val, trivial⟩)
    hshape hcell hnumeric i j

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
