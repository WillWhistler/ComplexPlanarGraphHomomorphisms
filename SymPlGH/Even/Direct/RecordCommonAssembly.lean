module

public import SymPlGH.Even.Direct.PrefixMoves
public import SymPlGH.Evaluation.Odd.Record.Assembly
public import SymPlGH.Evaluation.Summation.BlockLedgerWitness
public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Evaluation.Odd.CommonRoute
public import SymPlGH.Even.OriginalFrame
public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientQueries
public import SymPlGH.Problem.AdaptivePublicInputParser

/-!
# The even cyclic evaluator through the compressed ledger form of the common evaluation

See Section 14. The replay of the direct route carries every connected input to a terminal
state `p` with an S-unit ledger and the outside factor (`PrefixMoves.result`:
`ι(Z(x)) = ι(factor x) · ι(ledger) · Z_prog(p)`). The record of the input on the variables of the text, one per
occurrence and one per strand start, sums to the value `s(p) · Z_prog(p)`, `s(p)` the product of the constants of the
island owners (Section 14), absorbed in the scalar. For a closed plane expression
`compileTerminal p` over an even record
datum with that value, the record on tuples of the expression read on the variables of the text (`compressedRecord`, a
marginal) is such a record (`sum_compressedRecord`; `EvenRecordRoute.ofCompressed`); in the labelled frame the record
is the lifted record over the datum of the typed names (`LabelledRoute.lean`). Entries are computed as ledgers
(Section 14); Theorem 12.10 in its compressed form computes the ledger of the correction times the sum, read on the slot
images of the labels, with the support witness on the slot images (`exists_ledgerProgram_of_blockWitness`), and the
product with the field factor is converted once, its size being bounded by that of the value (Lemma 14.38,
`exists_program_of_scaledLedgerTarget`).

* `EvenRecordRoute`: the inputs at one even cyclic presentation, with the record of the text and its sum.
* `EvenRecordRoute.ofCompressed`: the route whose record is the record of an expression over one datum.
* `EvenRecordRoute.exists_program`: a program for `ι ∘ Z`.
* `compressedRecord_member_of_expanded`: the membership of the record from that of the record of the
  expansion (`marginal_mem`, `blockRecord_marginal`).
* `EvenRecordRouteSuffices`, `evenCyclicEvaluatorsAtRoots_of_recordRoutes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

/-- A closed record family with the zero record adjoined. -/
def familyWithZero {d : ℕ} {P : SymPlGH.Statement.Presentation d} (family : ClosedRecordFamily P) :
    ClosedRecordFamily P where
  functions n := family.functions n ∪ {0}
  one n := Or.inl (family.one n)
  mul := by
    rintro n f g (hf | hf) (hg | hg)
    · exact Or.inl (family.mul hf hg)
    · right; rw [Set.mem_singleton_iff.mp hg]; funext a; simp
    · right; rw [Set.mem_singleton_iff.mp hf]; funext a; simp
    · right; rw [Set.mem_singleton_iff.mp hf]; funext a; simp
  reindex := by
    rintro n m f (hf | hf) index
    · exact Or.inl (family.reindex hf index)
    · right; rw [Set.mem_singleton_iff.mp hf]; rfl
  sumLast := by
    rintro n f (hf | hf)
    · exact Or.inl (family.sumLast hf)
    · right; rw [Set.mem_singleton_iff.mp hf]; funext a; simp

/-- The family with zero has finitely many projective rays. -/
theorem finite_familyWithZero {d : ℕ} {P : SymPlGH.Statement.Presentation d} (family : ClosedRecordFamily P)
    {n : ℕ} (finite : (projectiveRay P.K '' family.functions n).Finite) :
    (projectiveRay P.K '' (familyWithZero family).functions n).Finite := by
  change (projectiveRay P.K '' (family.functions n ∪ {0})).Finite
  rw [Set.image_union, Set.image_singleton]
  exact finite.union (Set.finite_singleton _)

/-- **The inputs of the even record route** at one even cyclic presentation (Lemma 14.38 through
Theorem 12.10 in its compressed form): the replay to terminal states with its move identities over a
replay table on the record field `L`; the scale of the expansion of every terminal state (the island constants); the
record of every input on the variables of the text, summing to the scaled value of its terminal state; the inputs
(ii)–(iii) of Theorem 12.10 for that record, read on the slot images of the labels; the ledger entry program
(Section 14); the correction ledger and field factor of the scalar; the size bound of the value read in `L`. -/
structure EvenRecordRoute {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
    {period : ℕ} (C : FramedCyclicPresentation D period) where
  d : ℕ
  numberField : NumberField (Fld D d)
  G : Type
  group : CommGroup G
  torsion : Fintype (CommGroup.torsion G)
  k : ℕ
  S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d)))
  embedding : ScalarLedger G k →* S.unit (Fld D d)
  finiteS : S.Finite
  faithful : Function.Injective embedding
  /-- The record field and the map of the field of the datum into it. -/
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  starRing : StarRing L.K
  T : @ReplayTable L.K _ starRing
  shoreBit : Input D → ℕ → Bool
  design : @DirectDesign q P R D G group torsion k d MacroState macroStateBits
  /-- The move identities of the replay at its prefixes (Lemmas 14.23 and 14.34). -/
  moves : @PrefixMoves q d P R D G group torsion k numberField S embedding L.K _ starRing ι.toRingHom T shoreBit design
  /-- The scale of the expansion: the product of the constants of the island owners (Lemma 14.37). -/
  compileScale : MacroState → L.K
  /-- The variables of the text (one per occurrence and per strand start, Lemma 14.34) and the alphabet of their
  labels. -/
  textArity : MacroState → ℕ
  labels : ℕ
  labels_pos : 0 < labels
  /-- **The record of an input on the variables of the text.** -/
  record : (x : Input D) → (Fin (textArity (design.replay.run x).1) → Fin labels) → L.K
  /-- **The record sums to the scaled value of the terminal state** (Lemma 14.34). -/
  record_sum : ∀ x, @TerminalState L.K _ starRing T (design.replay.run x).1 →
    ∑ z, record x z = compileScale (design.replay.run x).1 * @stateDenote L.K _ T.alphabet (design.replay.run x).1
  /-- The slot images of the labels Lemma 13.27: the frame alphabet, the kinds of the variables
  with the size of their blocks and the decoders of their codes, and the program listing the kinds
  of the variables of an input. -/
  frameLabels : ℕ
  frameLabels_pos : 0 < frameLabels
  kinds : ℕ
  width : Fin kinds → ℕ
  decode : (κ : Fin kinds) → Fin labels → Option (Fin (width κ) → Fin frameLabels)
  decode_injective : ∀ κ a a' t, decode κ a = some t → decode κ a' = some t → a = a'
  kindOf : (x : Input D) → Fin (textArity (design.replay.run x).1) → Fin kinds
  kindProgram : Program (Input D) (List (Fin kinds)) (InputBits D) (listBitEncoding (finBitEncoding kinds))
  kindProgram_eq : ∀ x, kindProgram.run x = List.ofFn (kindOf x)
  support : ∀ x z, record x z ≠ 0 → ∀ j, ∃ t, decode (kindOf x j) (z j) = some t
  /-- (ii) The closed family on the frame alphabet with finitely many rays at every arity,
  containing every nonzero record read on slot images up to scalar. -/
  family : ClosedRecordFamily (L.toMatrixValuePresentation frameLabels)
  finite : ∀ n, (projectiveRay (L.toMatrixValuePresentation frameLabels).K '' family.functions n).Finite
  member : ∀ x : Input D,
    blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x) = 0 ∨
      blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x) ∈
        family.scaled.functions (∑ j, width (kindOf x j))
  /-- (iii) The support witness program, on the slot images of the labels (Lemma 14.36). -/
  witness : Program (Input D) (List Unit × List (List (Fin frameLabels))) (InputBits D)
    (physicalTypeSearchSourceEncoding frameLabels)
  witness_sound : ∀ x : Input D,
    IsSupportWitness L (blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x))
      (witness.run x)
  /-- The ledgers of the record field (Lemma 14.37): a finitely generated group embedded in the
  units of a finite set of primes of `L`. -/
  recordNumberField : NumberField L.K
  ledgerGroup : Type
  ledgerCommGroup : CommGroup ledgerGroup
  ledgerTorsion : Fintype (CommGroup.torsion ledgerGroup)
  ledgerRank : ℕ
  units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L.K))
  units_finite : units.Finite
  ledgerEmbedding : ScalarLedger ledgerGroup ledgerRank →* units.unit L.K
  ledger_faithful : Function.Injective ledgerEmbedding
  /-- (iv) The entry program of the record on the variables of the text, written as ledgers
  (Section 14). -/
  entry : Program (RecordEntryQuery (Input D) labels) (Option (ScalarLedger ledgerGroup ledgerRank))
    (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits ledgerGroup ledgerRank))
  entry_eq : ∀ (x : Input D) (z : Fin (textArity (design.replay.run x).1) → Fin labels),
    probeCoordinateValue ((units.unit L.K).subtype.comp ledgerEmbedding) (entry.run (x, List.ofFn z)) = record x z
  /-- (v) The scalar: the outside factor times the replay ledger, as a field factor times a
  correction ledger times the scale of the expansion (Lemmas 14.34, 14.37 and 14.38). -/
  correction : Program (Input D) (ScalarLedger ledgerGroup ledgerRank) (InputBits D)
    (scalarLedgerBits ledgerGroup ledgerRank)
  factor : Program (Input D) L.K (InputBits D) (fieldBits L)
  scalar_eq : ∀ x : Input D, ι (design.factor.run x) * ι (ledgerValue S embedding (design.replay.run x).2) =
    factor.run x * ((ledgerEmbedding (correction.run x)).val : L.K) * compileScale (design.replay.run x).1
  /-- The value read in `L` has polynomial size (Lemma 17.29 with the injectivity of `ι`). -/
  valueSize : PolynomialOutputSize (InputBits D) (fieldBits L)
    (fun x : Input D => ι (fieldedValue D.presentation x.val.val.val.val))

namespace EvenRecordRoute

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} {C : FramedCyclicPresentation D period}

attribute [local instance] EvenRecordRoute.numberField EvenRecordRoute.group EvenRecordRoute.torsion
  EvenRecordRoute.starRing EvenRecordRoute.recordNumberField EvenRecordRoute.ledgerCommGroup
  EvenRecordRoute.ledgerTorsion

/-- **The value is the scalar times the sum of the record** (Lemma 14.34). -/
theorem value_eq (route : EvenRecordRoute D C) (x : Input D) :
    route.ι (fieldedValue D.presentation x.val.val.val.val) =
      route.factor.run x * ((route.ledgerEmbedding (route.correction.run x)).val : route.L.K) *
        ∑ z, route.record x z := by
  have final := (route.moves.result x).2
  have terminal : TerminalState route.T (route.design.replay.run x).1 :=
    terminalState_of_denotes (liveMapAt_final_count route.shoreBit x) final.1
  rw [route.record_sum x terminal]
  refine final.2.trans ?_
  change route.ι _ * (route.ι _ * _) = _
  rw [← mul_assoc, route.scalar_eq x]
  ring

/-- **The record route evaluates `ι ∘ Z`** (Lemma 14.38 through Lemma 14.38 in its compressed form):
the ledger program of the correction times the sum of the record read on slot images, then one
conversion of the field factor times that ledger. -/
theorem exists_program (route : EvenRecordRoute D C) :
    ∃ program : Program (Input D) route.L.K (InputBits D) (fieldBits route.L), ∀ x,
      program.run x = route.ι (fieldedValue D.presentation x.val.val.val.val) := by
  have : NumberField (route.L.toMatrixValuePresentation route.frameLabels).K := route.recordNumberField
  let family' := familyWithZero route.family.scaled
  have finite' : ∀ n, (projectiveRay (route.L.toMatrixValuePresentation route.frameLabels).K ''
      family'.functions n).Finite := fun n =>
    finite_familyWithZero _ (route.family.finite_scaledFrame (route.finite n))
  have member' : ∀ x, blockRecord (fun j => route.width (route.kindOf x j))
      (fun j => route.decode (route.kindOf x j)) (route.record x) ∈
        family'.functions (∑ j, route.width (route.kindOf x j)) := fun x => by
    rcases route.member x with zero | mem
    · exact Or.inr zero
    · exact Or.inl mem
  obtain ⟨ledger, represents⟩ := exists_ledgerProgram_of_blockWitness (InputBits D) route.width
    route.decode route.L route.frameLabels_pos route.units route.ledgerEmbedding route.ledger_faithful
    (fun x => route.textArity (route.design.replay.run x).1) route.record route.decode_injective route.kindOf
    route.kindProgram route.kindProgram_eq route.support family' finite' member' ⟨0, route.labels_pos⟩
    route.witness route.witness_sound route.entry route.entry_eq route.correction
  have paid : PolynomialOutputSize (InputBits D)
      (route.L.toMatrixValuePresentation route.frameLabels).bitEncoding
      (fun x : Input D => route.ι (fieldedValue D.presentation x.val.val.val.val)) := route.valueSize
  let factor' : Program (Input D) (route.L.toMatrixValuePresentation route.frameLabels).K (InputBits D)
      (route.L.toMatrixValuePresentation route.frameLabels).bitEncoding := route.factor
  obtain ⟨read, hread⟩ := exists_program_of_scaledLedgerTarget
    (P := route.L.toMatrixValuePresentation route.frameLabels) (InputBits D)
    (fun x : Input D => route.ι (fieldedValue D.presentation x.val.val.val.val)) paid route.units
    route.units_finite (fun j => route.ledgerEmbedding (ledgerUnitGenerator j))
    (ledgerFieldGenerators_independent (route.L.toMatrixValuePresentation route.frameLabels) route.units
      route.ledgerEmbedding route.ledger_faithful) ledger factor' (fun x => (congrArg (factor'.run x * ·)
        (represents x)).trans (by
      rw [route.value_eq x, mul_assoc]
      rfl))
  exact ⟨read, hread⟩

/-- **The even record route of an expression over one datum** (Lemma 14.34): the record of an input is the
record on tuples of the expansion `compileTerminal p` of its terminal state over the datum, read on the variables of
the text (`compressedRecord`); it sums to the scaled value (`sum_compressedRecord` with the value of the expansion). -/
def ofCompressed (d : ℕ) [numberField : NumberField (Fld D d)] (G : Type) [group : CommGroup G]
    [torsion : Fintype (CommGroup.torsion G)] (k : ℕ)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    (embedding : ScalarLedger G k →* S.unit (Fld D d)) (finiteS : S.Finite) (faithful : Function.Injective embedding)
    (L : ExactFieldPresentation) (ι : D.presentation.field.K →ₐ[ℚ] L.K) [starRing : StarRing L.K]
    (T : ReplayTable L.K) (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (moves : PrefixMoves S embedding ι.toRingHom T shoreBit design)
    (datum : RecordDatum L) (laws : datum.Laws)
    (compileTerminal : MacroState → SymPlGH.Evaluation.Odd.Record.Expr datum.signature [] [])
    (compileScale : MacroState → L.K)
    (compileValue : ∀ x, let p := (design.replay.run x).1; TerminalState T p →
      SymPlGH.Evaluation.Odd.Record.Expr.value datum.letterDim datum.signatureMat (compileTerminal p) () () =
        compileScale p * stateDenote T.alphabet p)
    (textArity : MacroState → ℕ)
    (select : ∀ p, Fin (textArity p) ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity (compileTerminal p)))
    (labels : ℕ) (labels_pos : 0 < labels) (code : datum.Perms ↪ Fin labels)
    (readers : ∀ a, datum.readerCount a ≤ labels)
    (frameLabels : ℕ) (frameLabels_pos : 0 < frameLabels) (kinds : ℕ) (width : Fin kinds → ℕ)
    (decode : (κ : Fin kinds) → Fin labels → Option (Fin (width κ) → Fin frameLabels))
    (decode_injective : ∀ κ a a' t, decode κ a = some t → decode κ a' = some t → a = a')
    (kindOf : (x : Input D) → Fin (textArity (design.replay.run x).1) → Fin kinds)
    (kindProgram : Program (Input D) (List (Fin kinds)) (InputBits D) (listBitEncoding (finBitEncoding kinds)))
    (kindProgram_eq : ∀ x, kindProgram.run x = List.ofFn (kindOf x))
    (support : ∀ x z, compressedRecord datum laws code (compileTerminal (design.replay.run x).1)
      (select (design.replay.run x).1) z ≠ 0 → ∀ j, ∃ t, decode (kindOf x j) (z j) = some t)
    (family : ClosedRecordFamily (L.toMatrixValuePresentation frameLabels))
    (finite : ∀ n, (projectiveRay (L.toMatrixValuePresentation frameLabels).K '' family.functions n).Finite)
    (member : ∀ x : Input D,
      let r := compressedRecord datum laws code (compileTerminal (design.replay.run x).1)
        (select (design.replay.run x).1)
      blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) r = 0 ∨
        blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) r ∈
          family.scaled.functions (∑ j, width (kindOf x j)))
    (witness : Program (Input D) (List Unit × List (List (Fin frameLabels))) (InputBits D)
      (physicalTypeSearchSourceEncoding frameLabels))
    (witness_sound : ∀ x : Input D,
      IsSupportWitness L (blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
        (compressedRecord datum laws code (compileTerminal (design.replay.run x).1) (select (design.replay.run x).1)))
        (witness.run x))
    [recordNumberField : NumberField L.K] (ledgerGroup : Type) [ledgerCommGroup : CommGroup ledgerGroup]
    [ledgerTorsion : Fintype (CommGroup.torsion ledgerGroup)] (ledgerRank : ℕ)
    (units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L.K))) (units_finite : units.Finite)
    (ledgerEmbedding : ScalarLedger ledgerGroup ledgerRank →* units.unit L.K)
    (ledger_faithful : Function.Injective ledgerEmbedding)
    (entry : Program (RecordEntryQuery (Input D) labels) (Option (ScalarLedger ledgerGroup ledgerRank))
      (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits ledgerGroup ledgerRank)))
    (entry_eq : ∀ (x : Input D) (z : Fin (textArity (design.replay.run x).1) → Fin labels),
      probeCoordinateValue ((units.unit L.K).subtype.comp ledgerEmbedding) (entry.run (x, List.ofFn z)) =
        compressedRecord datum laws code (compileTerminal (design.replay.run x).1) (select (design.replay.run x).1) z)
    (correction : Program (Input D) (ScalarLedger ledgerGroup ledgerRank) (InputBits D)
      (scalarLedgerBits ledgerGroup ledgerRank))
    (factor : Program (Input D) L.K (InputBits D) (fieldBits L))
    (scalar_eq : ∀ x : Input D, ι (design.factor.run x) * ι (ledgerValue S embedding (design.replay.run x).2) =
      factor.run x * ((ledgerEmbedding (correction.run x)).val : L.K) * compileScale (design.replay.run x).1)
    (valueSize : PolynomialOutputSize (InputBits D) (fieldBits L)
      (fun x : Input D => ι (fieldedValue D.presentation x.val.val.val.val))) :
    EvenRecordRoute D C where
  d := d
  numberField := numberField
  G := G
  group := group
  torsion := torsion
  k := k
  S := S
  embedding := embedding
  finiteS := finiteS
  faithful := faithful
  L := L
  ι := ι
  starRing := starRing
  T := T
  shoreBit := shoreBit
  design := design
  moves := moves
  compileScale := compileScale
  textArity := textArity
  labels := labels
  labels_pos := labels_pos
  record x := compressedRecord datum laws code (compileTerminal (design.replay.run x).1) (select (design.replay.run x).1)
  record_sum x terminal :=
    (sum_compressedRecord datum laws code readers _ _).trans (compileValue x terminal)
  frameLabels := frameLabels
  frameLabels_pos := frameLabels_pos
  kinds := kinds
  width := width
  decode := decode
  decode_injective := decode_injective
  kindOf := kindOf
  kindProgram := kindProgram
  kindProgram_eq := kindProgram_eq
  support := support
  family := family
  finite := finite
  member := member
  witness := witness
  witness_sound := witness_sound
  recordNumberField := recordNumberField
  ledgerGroup := ledgerGroup
  ledgerCommGroup := ledgerCommGroup
  ledgerTorsion := ledgerTorsion
  ledgerRank := ledgerRank
  units := units
  units_finite := units_finite
  ledgerEmbedding := ledgerEmbedding
  ledger_faithful := ledger_faithful
  entry := entry
  entry_eq := entry_eq
  correction := correction
  factor := factor
  scalar_eq := scalar_eq
  valueSize := valueSize

end EvenRecordRoute

/-- **The even record route suffices** (Lemma 14.38 through Theorem 12.10 and the coefficient descent):
the inputs at an even cyclic presentation give its value in FP. -/
def EvenRecordRouteSuffices : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), 0 < q → FramedCyclicPresentation.IsEvenDatum D period →
      Nonempty (EvenRecordRoute D C) → C.ValueInFP

/-- **The even cyclic evaluator at roots** from the even record route at every even datum with finite
raw type and a conjugation with roots. -/
theorem evenCyclicEvaluatorsAtRoots_of_recordRoutes (sufficient : EvenRecordRouteSuffices)
    (routes : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        C.HasFiniteRawType → D.ConjugationRoots → 0 < q ∧ Nonempty (EvenRecordRoute D C)) :
    SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots := by
  intro q P R D period C even raw roots
  obtain ⟨hq,route⟩ := routes C even raw roots
  exact sufficient C hq even route

/-- **The even record route suffices** (Lemma 14.38, conclusion, with the outer conversion): the program
for `ι ∘ Z` on the nonzero connected inputs of the original frame is read back in the field of the
datum by a fixed rational left inverse of `ι`, and the outer conversion gives `C.ValueInFP`. -/
theorem evenRecordRouteSuffices : EvenRecordRouteSuffices := by
  intro q P R D period C hq even ⟨route⟩
  apply C.cyclic_of_original_connected hq even
  obtain ⟨program, exact⟩ := route.exists_program
  obtain ⟨ret, undo, fast⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    D.presentation.field.planarHomBasis route.L.planarHomBasis route.ι.toLinearMap route.ι.injective
  let back : Program route.L.K D.presentation.field.K
      (PlanarHom.Complexity.numberFieldEncoding route.L.planarHomBasis).toFinEncoding
      (PlanarHom.Complexity.numberFieldEncoding D.presentation.field.planarHomBasis).toFinEncoding :=
    Program.ofPolytime _ _ ret fast
  let solver := (SymPlGH.GHStatement.ghFieldAnswerToPublic D.presentation.field).comp
    (back.comp ((SymPlGH.GHStatement.ghPublicAnswerReader route.L).comp
      ((SymPlGH.Evaluation.Odd.publicValueProgram route.L).comp program)))
  have read : solver.run = fun x : Input D => fieldedValue D.presentation x.val.val.val.val := by
    funext x
    change ret (program.run x) = _
    rw [exact x]
    exact undo _
  rw [← read]
  exact solver.polytime

/-- **The even cyclic evaluator at roots** from the even record route at every even datum with
finite raw type and a conjugation with roots. -/
theorem evenCyclicEvaluatorsAtRoots_of_routes
    (routes : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        C.HasFiniteRawType → D.ConjugationRoots → 0 < q ∧ Nonempty (EvenRecordRoute D C)) :
    SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots :=
  evenCyclicEvaluatorsAtRoots_of_recordRoutes evenRecordRouteSuffices routes

end SymPlGH.Record.Direct
