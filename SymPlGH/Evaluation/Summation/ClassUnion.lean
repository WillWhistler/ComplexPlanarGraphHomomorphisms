module

public import SymPlGH.Evaluation.Summation.LabellingCorrect
public import SymPlGH.Problem.CaiChen.CaiChenQuotientFibreProgram
public import SymPlGH.Problem.Record.RecordUnionFrame
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# A preserved union of classes from complete-tuple tests

See Lemma 12.4: a witness for any preserved union of fibres, where access to `q` can be by a polynomial-time test of
equivalence on complete tuples alone. In that case the desired union is
decided on representatives; see Lemma 12.8 (survival is constant on each class and the union is preserved by the new
norm test, and polynomially many such steps cost polynomial time when their complete tests do) and Lemma 15.23, with
the complete-choice tests and witnesses of the inner application.

Given a frame of a preserved support, a comparison program deciding, on supported tuples, the
kernel of a classifier into `Fin r` that is a congruence for the Mal'tsev operation, and a
test program constant on classes whose passing set is preserved, `classUnionProgram`
prints a frame of the passing part of the support. The program labels words by the
labelling lemma, frames each of the `r` fibres by the quotient program, filters
each fibre frame by the test (a passing class keeps all its rows, a failing class keeps
none) and joins the `r` frames by the union program.

This is one step of the cap rule: with the kernel `K(z,w) ≠ 0` as comparison (Lemma 12.7) and the cap test `Tr(M_z
b^*b) ≠ 0` as test, it maps the frame of the support before a cap to the frame after it.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record

noncomputable section

variable {C : Type} (bits : BitEncoding C) {d : ℕ}

local notation "M" => listBitEncoding unitBitEncoding
local notation "W" => wordBits d
local notation "R" => wordsBits d
local notation "F" => recordFrameCodeBits d
local notation "B" => prodBitEncoding bits (recordFrameCodeBits d)

/-! ## Frames restricted by a test constant on the relation -/

/-- A frame of `relation`, restricted to a predicate constant on `relation`, is a frame of
the restricted relation. -/
theorem MalTsevFrame.restrict_const {n : ℕ} {relation frame pass : (Fin n → Fin d) → Prop}
    (hframe : MalTsevFrame relation frame)
    (const : ∀ a b, relation a → relation b → (pass a ↔ pass b)) :
    MalTsevFrame (fun a => relation a ∧ pass a) (fun a => frame a ∧ pass a) where
  subset a h := ⟨hframe.subset a h.1, h.2⟩
  nonempty_of_nonempty a h := by
    obtain ⟨w, hw⟩ := hframe.nonempty_of_nonempty a h.1
    exact ⟨w, hw, (const a w h.1 (hframe.subset w hw)).mp h.2⟩
  commonPrefix i first second h1 h2 pre := by
    obtain ⟨w1, w2, f1, f2, e1, e2, agree⟩ := hframe.commonPrefix i first second h1.1 h2.1 pre
    exact ⟨w1, w2, ⟨f1, (const first w1 h1.1 (hframe.subset w1 f1)).mp h1.2⟩,
      ⟨f2, (const second w2 h2.1 (hframe.subset w2 f2)).mp h2.2⟩, e1, e2, agree⟩

/-- A predicate constant on a preserved relation restricts it to a preserved relation. -/
theorem preserves_restrict_const {n : ℕ} {operation : Fin d → Fin d → Fin d → Fin d}
    {relation pass : (Fin n → Fin d) → Prop} (preserves : PreservesRelation operation relation)
    (const : ∀ a b, relation a → relation b → (pass a ↔ pass b)) :
    PreservesRelation operation (fun a => relation a ∧ pass a) := by
  intro a b c ha hb hc
  have h := preserves a b c ha.1 hb.1 hc.1
  exact ⟨h, (const a _ ha.1 h).mp ha.2⟩

/-- A fibre of a label congruence of a preserved relation is preserved. -/
theorem preserves_fibre {n r : ℕ} {operation : Fin d → Fin d → Fin d → Fin d}
    (malTsev : IsMalTsev operation) {support : (Fin n → Fin d) → Prop} {label : (Fin n → Fin d) → Fin r}
    (preserves : PreservesRelation operation support)
    (congruent : LabelCongruence operation support label) (tag : Fin r) :
    PreservesRelation operation (fun a => support a ∧ label a = tag) := by
  obtain ⟨quotient, laws, hom⟩ := congruent.exists_operation malTsev
  intro a b c ha hb hc
  refine ⟨preserves _ _ _ ha.1 hb.1 hc.1, ?_⟩
  change label (tupleTernaryOperation operation a b c) = tag
  rw [hom _ _ _ ha.1 hb.1 hc.1, ha.2, hb.2, hc.2, laws.1]

/-! ## The program -/

variable (same : Program (C × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding bits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable (keep : Program (C × List (Fin d)) Bool (prodBitEncoding bits (wordBits d)) boolBitEncoding)
variable (r : ℕ) (positive : 0 < r) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)

/-- The stored seeds of the frame in the context. -/
def seedsOfFrame : Program (C × RecordFrameCode d) (List (List (Fin d))) B R :=
  (projectSecond M R).comp (projectSecond bits F)

/-- The markers of the frame in the context. -/
def markersOfFrame : Program (C × RecordFrameCode d) (List Unit) B M :=
  (projectFirst M R).comp (projectSecond bits F)

/-- The comparison read in the context with its frame. -/
def sameWithFrame : Program ((C × RecordFrameCode d) × (List (Fin d) × List (Fin d))) Bool
    (prodBitEncoding B (prodBitEncoding W W)) boolBitEncoding :=
  same.comp (((projectFirst bits F).comp (projectFirst B (prodBitEncoding W W))).fanout
    (projectSecond B (prodBitEncoding W W)))

/-- The test read in the context with its frame. -/
def keepWithFrame : Program ((C × RecordFrameCode d) × List (Fin d)) Bool
    (prodBitEncoding B W) boolBitEncoding :=
  keep.comp (((projectFirst bits F).comp (projectFirst B W)).fanout (projectSecond B W))

/-- The printed labels (labelling lemma) in the context with its frame. -/
def classQuery : Program ((C × RecordFrameCode d) × List (Fin d)) (Fin r)
    (prodBitEncoding B W) (finBitEncoding r) :=
  labelProgram B (sameWithFrame bits same) r positive fallback operation (seedsOfFrame bits)

/-- The frame rows of the fibre of one printed label. -/
def fibreRows (tag : Fin r) : Program (C × RecordFrameCode d) (List (List (Fin d))) B R :=
  (quotientFibreProgram B (classQuery bits same r positive fallback operation) fallback operation).comp
    (((Program.identity B).fanout (projectSecond bits F)).fanout
      (constant B (finBitEncoding r) tag))

/-- The fibre rows that pass the test, with the markers. -/
def passingFibre (tag : Fin r) : Program (C × RecordFrameCode d) (RecordFrameCode d) B F :=
  (markersOfFrame bits).fanout
    (retainedFramedFilter B W (fibreRows bits same r positive fallback operation tag)
      (keepWithFrame bits keep))

/-- **The class union program** (for Lemma 12.4). -/
def classUnionProgram : Program (C × RecordFrameCode d) (RecordFrameCode d) B F :=
  (recordUnionFrameProgram d fallback operation).comp
    ((markersOfFrame bits).fanout
      (listFixedPrograms B F
        ((List.finRange r).map (passingFibre bits same keep r positive fallback operation))))

/-- The hypotheses at one context: a preserved support, the comparison deciding the kernel
of a congruence classifier on supported tuples, and the test deciding a predicate constant
on classes whose passing part is preserved. -/
structure ClassUnionHypotheses (c : C) {n : ℕ}
    (support : (Fin n → Fin d) → Prop) (cls : (Fin n → Fin d) → Fin r)
    (pass : (Fin n → Fin d) → Prop) : Prop where
  malTsev : IsMalTsev operation
  preserves : PreservesRelation operation support
  congruent : LabelCongruence operation support cls
  compare : ∀ a b, support a → support b →
    (same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ cls a = cls b)
  test : ∀ a, support a → (keep.run (c, List.ofFn a) = true ↔ pass a)
  classConst : ∀ a b, support a → support b → cls a = cls b → (pass a ↔ pass b)
  unionPreserved : PreservesRelation operation (fun a => support a ∧ pass a)

/-- **Correctness of the class union program.** From a frame of the support it prints a
frame of the passing part of the support. -/
theorem classUnionProgram_for (c : C) (code : RecordFrameCode d) {n : ℕ}
    {support : (Fin n → Fin d) → Prop} {cls : (Fin n → Fin d) → Fin r}
    {pass : (Fin n → Fin d) → Prop} (frame : RecordFrameFor support code)
    (hyp : ClassUnionHypotheses bits same keep r operation c support cls pass) :
    RecordFrameFor (fun a => support a ∧ pass a)
      ((classUnionProgram bits same keep r positive fallback operation).run (c, code)) := by
  classical
  obtain ⟨markers, seeds⟩ := code
  have width : markers.length = n := frame.markers
  -- the labelling lemma in the context with its frame
  have labelHyp : LabelHypotheses B (sameWithFrame bits same) operation (c, (markers, seeds))
      ((seedsOfFrame bits).run (c, (markers, seeds))) support cls :=
    { malTsev := hyp.malTsev
      frame := frame.frame
      wellFormed := fun row mem => by
        have := frame.rowLength row mem
        exact ⟨fun i => row.get ⟨i, by omega⟩, by
          apply List.ext_get
          · simp [this]
          · intro i h1 h2
            simp⟩
      preserves := hyp.preserves
      congruent := hyp.congruent
      compare := hyp.compare }
  let query := classQuery bits same r positive fallback operation
  let label : (Fin n → Fin d) → Fin r := fun a => query.run ((c, (markers, seeds)), List.ofFn a)
  have congruent : LabelCongruence operation support label :=
    labelProgram_congruence B (sameWithFrame bits same) fallback operation positive
      (seedsOfFrame bits) labelHyp
  have sameClass : ∀ a b, support a → support b → (label a = label b ↔ cls a = cls b) :=
    fun a b ha hb => labelProgram_eq_iff B (sameWithFrame bits same) fallback operation positive
      (seedsOfFrame bits) labelHyp a b ha hb
  -- the passing part of one fibre
  let piece : Fin r → (Fin n → Fin d) → Prop := fun tag a => (support a ∧ label a = tag) ∧ pass a
  have constOnFibre : ∀ tag a b, (support a ∧ label a = tag) → (support b ∧ label b = tag) →
      (pass a ↔ pass b) := fun tag a b ha hb =>
    hyp.classConst a b ha.1 hb.1 ((sameClass a b ha.1 hb.1).mp (ha.2.trans hb.2.symm))
  have pieceFor : ∀ tag ∈ List.finRange r,
      RecordFrameFor (piece tag)
        ((passingFibre bits same keep r positive fallback operation tag).run (c, (markers, seeds))) := by
    intro tag _
    have exact := quotientFibreProgram_exact B query fallback operation (c, (markers, seeds))
      markers seeds tag support label width frame.frame frame.rowLength
      (fun _ _ => rfl) hyp.preserves hyp.malTsev congruent
    obtain ⟨lengths, fibreFrame⟩ := exact
    have rowsEq : (fibreRows bits same r positive fallback operation tag).run (c, (markers, seeds)) =
        (quotientFibreProgram B query fallback operation).run
          (((c, (markers, seeds)), (markers, seeds)), tag) := rfl
    have restricted := MalTsevFrame.restrict_const fibreFrame (constOnFibre tag)
    refine ⟨width, ?_, ?_⟩
    · intro row mem
      simp only [passingFibre, Program.fanout_run, retainedFramedFilter_run] at mem
      exact lengths row (List.mem_of_mem_filter (rowsEq ▸ mem))
    · simp only [passingFibre, Program.fanout_run, retainedFramedFilter_run]
      rw [rowsEq]
      refine ⟨fun a h => ?_, fun a h => ?_, fun i a b ha hb pre => ?_⟩
      · rw [List.mem_filter] at h
        have inFibre := fibreFrame.subset a h.1
        refine ⟨inFibre, (hyp.test a inFibre.1).mp ?_⟩
        simpa [keepWithFrame] using h.2
      · obtain ⟨w, hw, pw⟩ := restricted.nonempty_of_nonempty a h
        refine ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩⟩
        have := (hyp.test w (fibreFrame.subset w hw).1).mpr pw
        simpa [keepWithFrame] using this
      · obtain ⟨w1, w2, ⟨f1, p1⟩, ⟨f2, p2⟩, e1, e2, agree⟩ := restricted.commonPrefix i a b ha hb pre
        refine ⟨w1, w2, List.mem_filter.mpr ⟨f1, ?_⟩, List.mem_filter.mpr ⟨f2, ?_⟩, e1, e2, agree⟩
        · have := (hyp.test w1 (fibreFrame.subset w1 f1).1).mpr p1
          simpa [keepWithFrame] using this
        · have := (hyp.test w2 (fibreFrame.subset w2 f2).1).mpr p2
          simpa [keepWithFrame] using this
  have piecePreserved : ∀ tag ∈ List.finRange r, PreservesRelation operation (piece tag) :=
    fun tag _ => preserves_restrict_const (preserves_fibre hyp.malTsev hyp.preserves congruent tag)
      (constOnFibre tag)
  have union : (fun a => ∃ tag ∈ List.finRange r, piece tag a) = (fun a => support a ∧ pass a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨tag, _, ⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨label a, List.mem_finRange _, ⟨h1, rfl⟩, h2⟩
  have result := recordUnionFrameProgram_for fallback operation hyp.malTsev piece
    (fun tag => (passingFibre bits same keep r positive fallback operation tag).run (c, (markers, seeds)))
    (List.finRange r) pieceFor piecePreserved (union ▸ hyp.unionPreserved) markers width
  rw [union] at result
  simpa [classUnionProgram, markersOfFrame, List.map_map, Function.comp_def] using result

end

end SymPlGH.Evaluation.Summation
