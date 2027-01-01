module

public import SymPlGH.Paper.OddWeightEveryInstanceScale
public import SymPlGH.Paper.OddWeightEveryInstanceLists
public import SymPlGH.Problem.Fielded.FieldedComponentWriter
public import SymPlGH.Problem.BlackFace.BlackFaceEdgeless
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct

/-!
# The components of an instance, read in polynomial time

The numbered components of an instance are written out by a polynomial-time program, each with the
certificate that it is connected if it has an edge (`partsProgram`, `partsProgram_exact`). On a
component, the number of labels of its table (`partArityProgram`) and the entry of its table at a
labelling (`partEntryProgram`) are computed in polynomial time: for an admitted component by the
programs of the odd record evaluation, for a component without an edge by the product of the
weights at its one vertex, and otherwise (a zero state) by zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open scoped BigOperators Classical

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

/-- A component: an instance which is connected if it has an edge. -/
abbrev Part := {y : Instance E // 0 < instanceEdges E y → IsConnected E y}

abbrev partBits : BitEncoding (Part E) :=
  BitEncoding.restrict (instanceBits E) (fun y => 0 < instanceEdges E y → IsConnected E y)

/-- The `i`-th numbered component of an instance, with its certificate. -/
def numberedPart (x : Instance E) (i : Fin x.val.graph.completionComponentParts.length) : Part E :=
  ⟨component E x i, fun _ => component_connected E x i⟩

/-! ## Writing out the components -/

def OddWeightEveryInstanceParts.rawRecord (y : Part E) : FieldedComponentRecord := y.val.val.componentNumericRecord
open OddWeightEveryInstanceParts

private theorem rawRecord_injective : Function.Injective (rawRecord E) := by
  intro a b same
  apply Subtype.ext
  apply Subtype.ext
  exact FieldedInput.componentNumericRecord_injective same

def OddWeightEveryInstanceParts.recordPromise (raw : FieldedComponentRecord) : Prop := ∃ y : Part E, rawRecord E y = raw

def OddWeightEveryInstanceParts.rawComponents :
    Program (Instance E) (List FieldedComponentRecord) (instanceBits E)
      (listBitEncoding fieldedComponentRecordBits) :=
  (fieldedComponentRecordsProgram _).restrictInput

theorem OddWeightEveryInstanceParts.rawComponents_correct (x : Instance E) :
    ∀ row ∈ (rawComponents E).run x, recordPromise E row := by
  intro row member
  change row ∈ (fieldedComponentRecordsProgram _).run x.val at member
  rw [fieldedComponentRecordsProgram_exact] at member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  exact ⟨numberedPart E x i, rfl⟩

def OddWeightEveryInstanceParts.certifiedRawComponents :=
  (proofErasedForallListProgram (recordPromise E) fieldedComponentRecordBits).comp
    ((rawComponents E).certifyOutput (rawComponents_correct E))

private theorem certifiedRawComponents_values (x : Instance E) :
    ((certifiedRawComponents E).run x).map Subtype.val = (rawComponents E).run x :=
  listSubtypeOfForall_map_val _ _ _

def OddWeightEveryInstanceParts.parseComponent (row : Subtype (recordPromise E)) : Part E :=
  Classical.choose row.property

theorem OddWeightEveryInstanceParts.parseComponent_record (row : Subtype (recordPromise E)) :
    rawRecord E (parseComponent E row) = row.val := Classical.choose_spec row.property

def OddWeightEveryInstanceParts.publicComponent :
    Program (Subtype (recordPromise E)) (Part E)
      (BitEncoding.restrict fieldedComponentRecordBits (recordPromise E)) (partBits E) := by
  let read := fieldedComponentCanonicalProgram _ (recordPromise E)
    (fun x => (parseComponent E x).val.val) (parseComponent_record E)
  let writer := (certifiedRecordToFieldedProgram _).comp read
  exact Program.ofPolytime _ _ (parseComponent E) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := parseComponent E)
      (raw := writer.polytime)
    · intro _; rfl
    · intro row
      change (fieldedInputBits _).encode
          ((parseComponent E row).val.val.certifiedRecord.toFieldedInput) =
        (fieldedInputBits _).encode (parseComponent E row).val.val
      rw [FieldedInput.certifiedRecord_toFieldedInput])

/-- The program writing out the numbered components of an instance. -/
def partsProgram : Program (Instance E) (List (Part E)) (instanceBits E) (listBitEncoding (partBits E)) :=
  (mapFramedList (publicComponent E)).comp (certifiedRawComponents E)

/-- The program writes out exactly the numbered components, in their order. -/
theorem partsProgram_exact (x : Instance E) :
    (partsProgram E).run x = List.ofFn (numberedPart E x) := by
  apply (rawRecord_injective E).list_map
  change (((certifiedRawComponents E).run x).map (parseComponent E)).map (rawRecord E) = _
  rw [List.map_map]
  have read : rawRecord E ∘ parseComponent E = Subtype.val := funext (parseComponent_record E)
  rw [read, certifiedRawComponents_values, List.map_ofFn]
  change (fieldedComponentRecordsProgram _).run x.val =
    List.ofFn (fun i => (x.val.numberedComponent i).componentNumericRecord)
  exact fieldedComponentRecordsProgram_exact _ x.val

/-! ## Admitted components and their contexts -/

/-- The instance of a component. -/
def partView : Program (Part E) (Instance E) (partBits E) (instanceBits E) := Program.eraseSubtype _ _

/-- The context of an admitted instance, at zero cost. -/
def contextProgram :
    Program {x : Instance E // IsAdmitted E x} (OddContext D period E.ι)
      (BitEncoding.restrict (instanceBits E) (IsAdmitted E)) (oddContextBits D period E.ι) :=
  Program.ofPolytime _ _ (fun x => admittedContext E x.val x.property) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun x : {x : Instance E // IsAdmitted E x} => admittedContext E x.val x.property)
      (raw := (Program.identity (BitEncoding.restrict (instanceBits E) (IsAdmitted E))).polytime)
    · intro _; rfl
    · intro _; rfl)

@[simp] theorem contextProgram_run (x : {x : Instance E // IsAdmitted E x}) :
    (contextProgram E).run x = admittedContext E x.val x.property := rfl

/-- The context of an admitted instance together with a list of labels, at zero cost. -/
def contextQueryProgram {α : Type} (B : BitEncoding α) :
    Program {q : Instance E × α // IsAdmitted E q.1} (OddContext D period E.ι × α)
      (BitEncoding.restrict (prodBitEncoding (instanceBits E) B) (fun q => IsAdmitted E q.1))
      (prodBitEncoding (oddContextBits D period E.ι) B) :=
  Program.ofPolytime _ _ (fun q => (admittedContext E q.val.1 q.property, q.val.2)) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun q : {q : Instance E × α // IsAdmitted E q.1} =>
        (admittedContext E q.val.1 q.property, q.val.2))
      (raw := (Program.identity (BitEncoding.restrict (prodBitEncoding (instanceBits E) B)
        (fun q => IsAdmitted E q.1))).polytime)
    · intro _; rfl
    · intro _; rfl)

@[simp] theorem contextQueryProgram_run {α : Type} (B : BitEncoding α)
    (q : {q : Instance E × α // IsAdmitted E q.1}) :
    (contextQueryProgram E B).run q = (admittedContext E q.val.1 q.property, q.val.2) := rfl

/-! ## The number of labels of a component -/

/-- The tag of a component: admitted, or not. -/
def partTag :
    Program (Part E) ({y : Part E // IsAdmitted E y.val} ⊕ {y : Part E // ¬ IsAdmitted E y.val})
      (partBits E) (sumBitEncoding (BitEncoding.restrict (partBits E) (fun y => IsAdmitted E y.val))
        (BitEncoding.restrict (partBits E) (fun y => ¬ IsAdmitted E y.val))) :=
  checkerboardTaggedProgram (Program.identity (partBits E)) ((admittedTest E).comp (partView E))
    (fun y => IsAdmitted E y.val) (fun y => ¬ IsAdmitted E y.val)
    (fun y => admittedTest_run E y.val) (fun _ => Classical.em _)

theorem partTag_inl (y : Part E) (h : IsAdmitted E y.val) : (partTag E).run y = .inl ⟨y, h⟩ :=
  checkerboardTaggedProgram_run_inl _ _ _ _ _ _ y ((admittedTest_run E y.val).mpr h)

theorem partTag_inr (y : Part E) (h : ¬ IsAdmitted E y.val) : (partTag E).run y = .inr ⟨y, h⟩ :=
  checkerboardTaggedProgram_run_inr _ _ _ _ _ _ y (fun yes => h ((admittedTest_run E y.val).mp yes))

/-- The context of an admitted component. -/
def partContextProgram :
    Program {y : Part E // IsAdmitted E y.val} (OddContext D period E.ι)
      (BitEncoding.restrict (partBits E) (fun y => IsAdmitted E y.val)) (oddContextBits D period E.ι) :=
  Program.ofPolytime _ _ (fun y => admittedContext E y.val.val y.property) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun y : {y : Part E // IsAdmitted E y.val} => admittedContext E y.val.val y.property)
      (raw := (Program.identity (BitEncoding.restrict (partBits E) (fun y => IsAdmitted E y.val))).polytime)
    · intro _; rfl
    · intro _; rfl)

/-- The program of the number of labels of the table of a component. -/
def partArityProgram : Program (Part E) ℕ (partBits E) natBitEncoding :=
  (twoWaySumProgram ((lengthFramedList (finBitEncoding E.kinds)).comp
      (E.kindProgram.comp (partContextProgram E)))
    (constant _ natBitEncoding 0)).comp (partTag E)

theorem partArityProgram_run (y : Part E) :
    (partArityProgram E).run y = (componentData E y.val).1 := by
  by_cases h : IsAdmitted E y.val
  · change (twoWaySumProgram _ _).run ((partTag E).run y) = _
    rw [partTag_inl E y h, twoWaySumProgram_run_inl, componentData_of_admitted E y.val h]
    change (lengthFramedList (finBitEncoding E.kinds)).run
      (E.kindProgram.run (admittedContext E y.val h)) = _
    rw [lengthFramedList_run, E.kindProgram_eq, List.length_ofFn]
  · change (twoWaySumProgram _ _).run ((partTag E).run y) = _
    rw [partTag_inr E y h, twoWaySumProgram_run_inr, componentData_of_not_admitted E y.val h]
    rfl

/-! ## The entries of the table of a component -/

/-- The value of a component that is not admitted: the product of the weights of its one vertex
when it has no edge, and zero otherwise. -/
def notAdmittedValueProgram {α : Type} (B : BitEncoding α) :
    Program {q : Part E × α // ¬ IsAdmitted E q.1.val} E.L.K
      (BitEncoding.restrict (prodBitEncoding (partBits E) B) (fun q => ¬ IsAdmitted E q.1.val))
      (fieldBits E.L) :=
  let Q := BitEncoding.restrict (prodBitEncoding (partBits E) B) (fun q => ¬ IsAdmitted E q.1.val)
  let view : Program {q : Part E × α // ¬ IsAdmitted E q.1.val} (Instance E) Q (instanceBits E) :=
    (partView E).comp ((projectFirst (partBits E) B).comp (Program.eraseSubtype _ _))
  let tag := checkerboardTaggedProgram (Program.identity Q) ((edgelessProgram E).comp view)
    (fun q => instanceEdges E q.val.1.val = 0) (fun q => instanceEdges E q.val.1.val ≠ 0)
    (fun q => edgelessProgram_run E q.val.1.val) (fun _ => Classical.em _)
  let adapters := presentation_value_encoding_adapters E.L.toValueCodecPresentation
  let isolated := adapters.toCoordinatesProgram.comp
    ((fieldedIsolatedRowsProgram _).comp ((viewProgram E).comp view.restrictInput))
  (twoWaySumProgram isolated (constant _ (fieldBits E.L) 0)).comp tag

theorem notAdmittedValueProgram_run {α : Type} (B : BitEncoding α)
    (q : {q : Part E × α // ¬ IsAdmitted E q.1.val}) :
    (notAdmittedValueProgram E B).run q = instanceValue E q.val.1.val := by
  let Q := BitEncoding.restrict (prodBitEncoding (partBits E) B) (fun q => ¬ IsAdmitted E q.1.val)
  by_cases h0 : instanceEdges E q.val.1.val = 0
  · have tag := checkerboardTaggedProgram_run_inl (Program.identity Q)
      ((edgelessProgram E).comp ((partView E).comp ((projectFirst (partBits E) B).comp
        (Program.eraseSubtype _ _))))
      (fun q => instanceEdges E q.val.1.val = 0) (fun q => instanceEdges E q.val.1.val ≠ 0)
      (fun q => edgelessProgram_run E q.val.1.val) (fun _ => Classical.em _) q
      ((edgelessProgram_run E q.val.1.val).mpr h0)
    change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
    erw [tag, twoWaySumProgram_run_inl]
    change (fieldedIsolatedRowsProgram _).run q.val.1.val.val = _
    exact fieldedIsolatedRowsProgram_exact _ _ (List.length_eq_zero_iff.mp h0)
  · have tag := checkerboardTaggedProgram_run_inr (Program.identity Q)
      ((edgelessProgram E).comp ((partView E).comp ((projectFirst (partBits E) B).comp
        (Program.eraseSubtype _ _))))
      (fun q => instanceEdges E q.val.1.val = 0) (fun q => instanceEdges E q.val.1.val ≠ 0)
      (fun q => edgelessProgram_run E q.val.1.val) (fun _ => Classical.em _) q
      (fun yes => h0 ((edgelessProgram_run E q.val.1.val).mp yes))
    change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
    erw [tag, twoWaySumProgram_run_inr]
    have hpos : 0 < instanceEdges E q.val.1.val := Nat.pos_of_ne_zero h0
    have hz : q.val.1.val.val.HasZeroMarkState := by
      by_contra hz
      exact q.property ⟨hpos, q.val.1.property hpos, hz⟩
    exact (fieldedValue_eq_zero_of_zeroMarkState _ hz).symm

/-- The context of an admitted component with a list of labels. -/
def partContextQueryProgram :
    Program {q : Part E × List (Fin E.d) // IsAdmitted E q.1.val}
      (RecordEntryQuery (OddContext D period E.ι) E.d)
      (BitEncoding.restrict (prodBitEncoding (partBits E) (listBitEncoding (finBitEncoding E.d)))
        (fun q => IsAdmitted E q.1.val))
      (recordEntryQueryBits (oddContextBits D period E.ι)) :=
  Program.ofPolytime _ _ (fun q => (admittedContext E q.val.1.val q.property, q.val.2)) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (function := fun q : {q : Part E × List (Fin E.d) // IsAdmitted E q.1.val} =>
        (admittedContext E q.val.1.val q.property, q.val.2))
      (raw := (Program.identity (BitEncoding.restrict (prodBitEncoding (partBits E)
        (listBitEncoding (finBitEncoding E.d))) (fun q => IsAdmitted E q.1.val))).polytime)
    · intro _; rfl
    · intro _; rfl)

/-- The program of the entry of the table of a component at a list of labels. -/
def partEntryProgram :
    Program (Part E × List (Fin E.d)) E.L.K
      (prodBitEncoding (partBits E) (listBitEncoding (finBitEncoding E.d))) (fieldBits E.L) :=
  let QB := prodBitEncoding (partBits E) (listBitEncoding (finBitEncoding E.d))
  let tag := checkerboardTaggedProgram (Program.identity QB)
    (((admittedTest E).comp (partView E)).comp (projectFirst (partBits E) _))
    (fun q : Part E × List (Fin E.d) => IsAdmitted E q.1.val)
    (fun q => ¬ IsAdmitted E q.1.val) (fun q => admittedTest_run E q.1.val) (fun _ => Classical.em _)
  (twoWaySumProgram (E.entry.comp (partContextQueryProgram E))
    (notAdmittedValueProgram E (listBitEncoding (finBitEncoding E.d)))).comp tag

/-- The entry of the table of a component at every complete labelling. -/
theorem partEntryProgram_run (y : Part E) (w : Fin (componentData E y.val).1 → Fin E.d) :
    (partEntryProgram E).run (y, List.ofFn w) = (componentData E y.val).2.1 w := by
  let QB := prodBitEncoding (partBits E) (listBitEncoding (finBitEncoding E.d))
  have test := fun q : Part E × List (Fin E.d) => admittedTest_run E q.1.val
  revert w
  by_cases h : IsAdmitted E y.val
  · rw [componentData_of_admitted E y.val h]
    intro w
    have tag := checkerboardTaggedProgram_run_inl (Program.identity QB)
      (((admittedTest E).comp (partView E)).comp (projectFirst (partBits E) _))
      (fun q : Part E × List (Fin E.d) => IsAdmitted E q.1.val)
      (fun q => ¬ IsAdmitted E q.1.val) test (fun _ => Classical.em _) (y, List.ofFn w)
      ((admittedTest_run E y.val).mpr h)
    change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
    erw [tag, twoWaySumProgram_run_inl]
    exact E.entry_eq (admittedContext E y.val h) w
  · rw [componentData_of_not_admitted E y.val h]
    intro w
    have tag := checkerboardTaggedProgram_run_inr (Program.identity QB)
      (((admittedTest E).comp (partView E)).comp (projectFirst (partBits E) _))
      (fun q : Part E × List (Fin E.d) => IsAdmitted E q.1.val)
      (fun q => ¬ IsAdmitted E q.1.val) test (fun _ => Classical.em _) (y, List.ofFn w)
      (fun yes => h ((admittedTest_run E y.val).mp yes))
    change (twoWaySumProgram _ _).run (_ : _ ⊕ _) = _
    erw [tag, twoWaySumProgram_run_inr]
    rw [notAdmittedValueProgram_run]
    rfl

end SymPlGH.Paper.OddWeightEveryInstance
