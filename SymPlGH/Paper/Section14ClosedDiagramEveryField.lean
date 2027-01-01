module

public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14RecordWireKit
public import SymPlGH.Paper.WireSystemRouteReplica
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseInput

/-!
# Lemma 14.23 (the closed diagram) with no condition on the field

`Section14Record.lemma14_17` reads the run of Lemma 14.23 at a datum whose field has a
conjugation compatible with the complex embedding and the square roots of the copy scales. The
statement of Lemma 14.23 asks only for finite type: the number field in which the entries are
written is chosen in the proof (Section 14, "The number field"). Every datum reaches such a field
without changing its matrix: the replica of order one at roots (`replicaAtRoots`) reads the datum
in an extension with the conjugation and the roots.

* `relabelMarks`, `relabelMarksProgram`: the same plane graph with every mark relabelled by two
  fixed finite label maps, computed in polynomial time.
* `FramedProductData.replicaOneConnected`: an instance of the datum read as an instance of its
  replica of order one, with the same graph (`FramedProductData.replicaOne_fieldedValue`: the value
  is the image of the value), and `FramedProductData.replicaOneConnectedProgram` computing it.
* `Section14Record.lemma14_17_everyField`: Lemma 14.23 at every even datum of finite raw type.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Bridge SymPlGH.Complexity.Structured
open scoped Classical

section Relabel

variable {l r l' r' : ℕ} {P : Presentation l r} {Q : Presentation l' r'}

/-- **The same plane graph with relabelled marks**: every mark of a left vertex is relabelled by
`τL`, every mark of a right vertex by `τR`, in the order of its word. -/
def relabelMarks (τL : Fin P.leftFields.length → Fin Q.leftFields.length)
    (τR : Fin P.rightFields.length → Fin Q.rightFields.length) (input : FieldedInput P) :
    FieldedInput Q where
  graph := input.graph
  leftMarks v := (input.leftMarks v).map τL
  rightMarks v := (input.rightMarks v).map τR

abbrev RelabelGraphBits := bitizedEncoding encodePlaneInput encodePlaneInput_injective

def printRelabelledRows {a b : ℕ} (label : Fin a → Fin b) :
    Program (List (List (Fin a))) MarkRows (listBitEncoding (listBitEncoding (finBitEncoding a)))
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  mapFramedList (mapFramedList (ofFiniteDomain (finBitEncoding a) natBitEncoding (Fin.val ∘ label)))

theorem printRelabelledRows_run {a b : ℕ} (label : Fin a → Fin b)
    (rows : List (List (Fin a))) :
    (printRelabelledRows label).run rows = rows.map (fun row => (row.map label).map Fin.val) := by
  simp [printRelabelledRows, ofFiniteDomain_run, List.map_map]

set_option backward.isDefEq.respectTransparency false in
/-- **Relabelling the marks is computed in polynomial time**: the public graph bits are copied and
each mark is replaced through a fixed finite table. -/
def relabelMarksProgram (τL : Fin P.leftFields.length → Fin Q.leftFields.length)
    (τR : Fin P.rightFields.length → Fin Q.rightFields.length) :
    Program (FieldedInput P) (FieldedInput Q) (fieldedInputBits P) (fieldedInputBits Q) := by
  let left := printRelabelledRows τL
  let right := printRelabelledRows τR
  let row := ((left.parallel right).mapSecond RelabelGraphBits).comp (typedWordRecordProgram P)
  have read (input : FieldedInput P) :
      row.run input = (relabelMarks τL τR input).publicRecord := by
    simp only [row, left, right, Program.comp_run, Program.mapSecond_run, typedWordRecordProgram_run,
      typedWordRecord, Program.parallel_run, printRelabelledRows_run, List.map_ofFn]
    rfl
  let certified := row.certifyOutput (predicate := FieldedRecordValid Q)
    (fun input => read input ▸ (relabelMarks τL τR input).publicRecord_valid)
  exact ((certifiedRecordToFieldedProgram Q).comp certified).transport (relabelMarks τL τR)
    (fun input => by
      apply FieldedInput.publicRecord_injective Q
      change (CertifiedFieldedRecord.toFieldedInput (certified.run input)).publicRecord = _
      rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
      exact read input)

@[simp] theorem relabelMarksProgram_run (τL : Fin P.leftFields.length → Fin Q.leftFields.length)
    (τR : Fin P.rightFields.length → Fin Q.rightFields.length) (input : FieldedInput P) :
    (relabelMarksProgram τL τR).run input = relabelMarks τL τR input := rfl

end Relabel

namespace FramedProductData

open SymPlGH.Decision.ReplicaDatum SymPlGH.Record

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {F : ExactFieldPresentation} (ψ : P.field.K →+* F.K)

/-- **An input of the datum read at its replica of order one**: the same plane graph, every mark
replaced by its chosen replica label. -/
def replicaOneInput (input : FieldedInput D.presentation) : FieldedInput (D.replica 1 ψ).presentation :=
  relabelMarks (D.replicaLeftLabel 1 ψ) (D.replicaRightLabel 1 ψ) input

theorem replicaOne_leftTable (marks : List (Fin D.presentation.leftFields.length)) (x : Fin (q ^ 1)) :
    gradedProductTable (D.replica 1 ψ).presentation.leftFields (marks.map (D.replicaLeftLabel 1 ψ)) x =
      ∏ i : Fin 1, ψ (gradedProductTable D.presentation.leftFields marks (digits q 1 x i)) := by
  refine gradedProductTable_of_forall₂ ψ ?_ x
  induction marks with
  | nil => exact List.Forall₂.nil
  | cons ν rest ih =>
    exact List.Forall₂.cons (fun x => congrFun (D.replicaLeftLabel_spec 1 ψ ν).2 x) ih

theorem replicaOne_rightTable (marks : List (Fin D.presentation.rightFields.length)) (y : Fin (q ^ 1)) :
    gradedProductTable (D.replica 1 ψ).presentation.rightFields (marks.map (D.replicaRightLabel 1 ψ)) y =
      ∏ i : Fin 1, ψ (gradedProductTable D.presentation.rightFields marks (digits q 1 y i)) := by
  refine gradedProductTable_of_forall₂ ψ ?_ y
  induction marks with
  | nil => exact List.Forall₂.nil
  | cons ν rest ih =>
    exact List.Forall₂.cons (fun y => congrFun (D.replicaRightLabel_spec 1 ψ ν).2 y) ih

/-- **The value at the replica of order one** is the image of the value of the datum. -/
theorem replicaOne_fieldedValue (input : FieldedInput D.presentation) :
    fieldedValue (D.replica 1 ψ).presentation (D.replicaOneInput ψ input) =
      ψ (fieldedValue D.presentation input) := by
  rw [fieldedValue_eq_weightedBaseValue, fieldedValue_eq_weightedBaseValue]
  simp only [← gradedProductTable_apply]
  have hb : (D.replica 1 ψ).presentation.block =
      fun x y => ∏ i : Fin 1, ψ (D.presentation.block (digits q 1 x i) (digits q 1 y i)) :=
    funext fun x => funext fun y => by rw [D.replica_presentation_block 1 ψ, repBlock_apply]
  change input.graph.val.weightedBaseValue (Classical.choose input.graph.property)
      (D.replica 1 ψ).presentation.block
      (fun v c => gradedProductTable (D.replica 1 ψ).presentation.leftFields
        ((input.leftMarks v).map (D.replicaLeftLabel 1 ψ)) c)
      (fun v c => gradedProductTable (D.replica 1 ψ).presentation.rightFields
        ((input.rightMarks v).map (D.replicaRightLabel 1 ψ)) c) = _
  simp only [replicaOne_leftTable, replicaOne_rightTable, hb]
  refine (weightedBaseValue_pi input.graph.val _ (digits q 1) (digits q 1)
    (fun a b => ψ (D.presentation.block a b))
    (fun _ v a => ψ (gradedProductTable D.presentation.leftFields (input.leftMarks v) a))
    (fun _ w b => ψ (gradedProductTable D.presentation.rightFields (input.rightMarks w) b))).trans ?_
  refine (Fin.prod_univ_one _).trans ?_
  exact (map_weightedBaseValue ψ _ _ _ _ _).symm

/-- **A connected nonzero instance of the datum read at its replica of order one**: the same graph,
the marks relabelled; the degree laws, the evenness, the edges, the connectivity and the nonzero
vertex states are kept. -/
def replicaOneConnected (x : FieldedNonzeroConnectedInput D.residuePalette) :
    FieldedNonzeroConnectedInput (D.replica 1 ψ).residuePalette := by
  let I := x.val.val.val.val
  let J := D.replicaOneInput ψ I
  have gradeL : ∀ ν, (D.replica 1 ψ).residuePalette.left_grade (D.replicaLeftLabel 1 ψ ν) =
      D.residuePalette.left_grade ν := fun ν => (D.replicaLeftLabel_spec 1 ψ ν).1
  have gradeR : ∀ ν, (D.replica 1 ψ).residuePalette.right_grade (D.replicaRightLabel 1 ψ ν) =
      D.residuePalette.right_grade ν := fun ν => (D.replicaRightLabel_spec 1 ψ ν).1
  have law : (D.replica 1 ψ).residuePalette.Law J := by
    obtain ⟨hl, hr⟩ := x.val.val.val.property.1
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have e : ((I.leftMarks v).map (D.replicaLeftLabel 1 ψ)).map
          (D.replica 1 ψ).residuePalette.left_grade = (I.leftMarks v).map D.residuePalette.left_grade := by
        rw [List.map_map]
        exact List.map_congr_left fun ν _ => gradeL ν
      change (((I.leftMarks v).map (D.replicaLeftLabel 1 ψ)).map
          (D.replica 1 ψ).residuePalette.left_grade).sum % D.residuePalette.leftOrder =
        I.graph.val.leftDegree v % D.residuePalette.leftOrder
      rw [e]
      exact hl v
    · have e : ((I.rightMarks v).map (D.replicaRightLabel 1 ψ)).map
          (D.replica 1 ψ).residuePalette.right_grade = (I.rightMarks v).map D.residuePalette.right_grade := by
        rw [List.map_map]
        exact List.map_congr_left fun ν _ => gradeR ν
      change (((I.rightMarks v).map (D.replicaRightLabel 1 ψ)).map
          (D.replica 1 ψ).residuePalette.right_grade).sum % D.residuePalette.rightOrder =
        I.graph.val.rightDegree v % D.residuePalette.rightOrder
      rw [e]
      exact hr v
  let even : FieldedEvenInput (D.replica 1 ψ).residuePalette := ⟨J, law, x.val.val.val.property.2⟩
  let edgeful : FieldedEvenEdgefulInput (D.replica 1 ψ).residuePalette := ⟨even, x.val.val.property⟩
  let connected : FieldedEvenConnectedInput (D.replica 1 ψ).residuePalette := ⟨edgeful, x.val.property⟩
  refine ⟨connected, ?_⟩
  intro zero
  apply x.property
  rcases zero with ⟨v, killed⟩ | ⟨v, killed⟩
  · refine Or.inl ⟨v, fun a => ψ.injective ?_⟩
    have k := killed ((digits q 1).symm fun _ => a)
    change (((I.leftMarks v).map (D.replicaLeftLabel 1 ψ)).map
      (fun m => (D.replica 1 ψ).presentation.leftFields.get m ((digits q 1).symm fun _ => a))).prod = 0 at k
    rw [← gradedProductTable_apply, replicaOne_leftTable, Fin.prod_univ_one, Equiv.apply_symm_apply] at k
    exact ((congrArg ψ (gradedProductTable_apply _ _ _).symm).trans k).trans (map_zero ψ).symm
  · refine Or.inr ⟨v, fun a => ψ.injective ?_⟩
    have k := killed ((digits q 1).symm fun _ => a)
    change (((I.rightMarks v).map (D.replicaRightLabel 1 ψ)).map
      (fun m => (D.replica 1 ψ).presentation.rightFields.get m ((digits q 1).symm fun _ => a))).prod = 0 at k
    rw [← gradedProductTable_apply, replicaOne_rightTable, Fin.prod_univ_one, Equiv.apply_symm_apply] at k
    exact ((congrArg ψ (gradedProductTable_apply _ _ _).symm).trans k).trans (map_zero ψ).symm

theorem replicaOneConnected_input (x : FieldedNonzeroConnectedInput D.residuePalette) :
    (D.replicaOneConnected ψ x).val.val.val.val = D.replicaOneInput ψ x.val.val.val.val := rfl

/-- **Reading an instance at the replica of order one is computed in polynomial time.** -/
def replicaOneConnectedProgram :
    Program (FieldedNonzeroConnectedInput D.residuePalette)
      (FieldedNonzeroConnectedInput (D.replica 1 ψ).residuePalette)
      (fieldedNonzeroConnectedInputBits D.residuePalette)
      (fieldedNonzeroConnectedInputBits (D.replica 1 ψ).residuePalette) :=
  Program.ofPolytime _ _ (D.replicaOneConnected ψ) (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun x => x.val.val.val.val)
      (raw := (relabelMarksProgram (D.replicaLeftLabel 1 ψ) (D.replicaRightLabel 1 ψ)).polytime)
    · intro _; rfl
    · intro _; rfl)

@[simp] theorem replicaOneConnectedProgram_run (x : FieldedNonzeroConnectedInput D.residuePalette) :
    (D.replicaOneConnectedProgram ψ).run x = D.replicaOneConnected ψ x := rfl

end FramedProductData

end SymPlGH.TwoSorted

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Decision.ReplicaDatum

/-- **Lemma 14.23 (the closed diagram)**, for an even datum of finite raw type with the matrix `W`
of the datum and `n` colours, with no condition on the field of the datum: for every instance
`(G,w)` the `|E|/2` moves, each followed by the replacement of the detached trees, produce either
the value `0` or a closed diagram `D` and an integer `q` with `0 ≤ q ≤ |E|/2` and
`Z_W(G,w) = n^q Z(D)`; every record of the run (after the entrance and after each move) has trees
in normal form with fewer than `8|G|` nodes, a program of at most `42|G|²` nodes and expressions of
at most `160|G|²` nodes; and the run is computed in polynomial time. The diagrams are those of the
wire system with base vectors of Lemma 14.13 at `W`, read in a field with the conjugation and the
roots (the replica of order one at roots): their values are read in its kit (`IsWireSystemKit`),
and the fixed scalars of the records are among the first `M` of the kit. -/
def Lemma14_17EveryField : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType →
    ∃ (K : RecordKit) (run : Input D → RecordRun) (recordBits : BitEncoding Record),
      IsWireSystemKit (C.replicaAtRoots 1) K ∧
      (∃ M, ∀ x, ∀ r ∈ (run x).records, ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < M) ∧
      (∀ x, (run x).moves ≤ edges D x / 2 ∧ (run x).records.length = (run x).moves + 1 ∧
        ∀ r ∈ (run x).records, r.TreesNormal ∧ Bounded (gsize D x) r) ∧
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        (run x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
          value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∃ program : Program (Input D) (List Record) (InputBits D) (listBitEncoding recordBits),
        ∀ x, program.run x = (run x).records

/-- **The value of an instance read at the replica of order one at roots** is its value. -/
theorem value_replicaOneConnected {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
    {D : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation D period) (x : Input D) :
    value (D.replica 1 (C.rootCoefficients 1)) (D.replicaOneConnected (C.rootCoefficients 1) x) =
      value D x := by
  change (C.rootField 1).complexEmbedding (fieldedValue (D.replica 1 (C.rootCoefficients 1)).presentation
      (D.replicaOneInput (C.rootCoefficients 1) x.val.val.val.val)) =
    P.field.complexEmbedding (fieldedValue D.presentation x.val.val.val.val)
  rw [FramedProductData.replicaOne_fieldedValue]
  change (C.rootField 1).complexEmbedding (C.rootLift 1 (C.embed _)) = _
  rw [complexEmbedding_of_intoQbar _ (C.rootLift_spec 1).1, complexEmbedding_of_intoQbar _ C.preserve]
  rfl

/-- **Lemma 14.23 at every even datum of finite raw type**, with no condition on the field: the run
of the construction at the replica of order one at roots, with the kit of its wire system
(Lemma 14.13), read on the instances of the datum. -/
theorem lemma14_17_everyField : Lemma14_17EveryField := by
  intro n P R D period C hev hraw
  have hev' : FramedCyclicPresentation.IsEvenDatum (D.replica 1 (C.rootCoefficients 1)) period :=
    FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev
  have hraw' := C.hasFiniteRawType_of_replica one_pos (C.replicaAtRoots 1) hraw
  have hroots' := C.replicaAtRoots_conjugationRoots 1
  obtain ⟨E, ⟨W⟩⟩ := WireSystemRoute.exists_routeWireSystem (C.replicaAtRoots 1) hev' hraw' hroots'
  let _ := E.nonempty
  let S := (partsEvery (C.replicaAtRoots 1) hev' hraw' hroots' E W).concrete.pieces
  obtain ⟨hrun, hzero, hclosed, ⟨program, hprog⟩, -⟩ := S.run_spec
  let lift := D.replicaOneConnected (C.rootCoefficients 1)
  refine ⟨S.K, fun x => S.run (lift x), recordData, ⟨E, ⟨W⟩, rfl⟩,
    ⟨S.scalars, fun x => S.scalarsBound (lift x)⟩, fun x => hrun (lift x), fun x h => ?_,
    fun x r root h => ?_, program.comp (D.replicaOneConnectedProgram (C.rootCoefficients 1)),
    fun x => hprog (lift x)⟩
  · rw [← value_replicaOneConnected C x]
    exact hzero (lift x) h
  · obtain ⟨h1, h2, h3, h4, -⟩ := hclosed (lift x) r root h
    refine ⟨h1, h2, h3, ?_⟩
    rw [← value_replicaOneConnected C x, h4]
    simp only [pow_one]

end SymPlGH.Paper.Section14Record
