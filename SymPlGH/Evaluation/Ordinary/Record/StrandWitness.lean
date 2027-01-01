module

public import SymPlGH.Evaluation.Ordinary.Record.StrandTemplates
public import SymPlGH.Evaluation.Summation.CapRule
public import SymPlGH.Algorithm.BlockProductFrameProgram

/-!
# The support witness by caps from a product start

Lemma 17.26, with Lemma 12.8 (cap rule, positive tests). The
witness is computed without the extension oracle of the tree rule. The test starts from the tensor
product of the vertex states of the thickened tree, whose support is a product of local supports
over blocks of the tag coordinates; its frame is `blockFrameProgram`. Every tree edge and every
contour cap, and the final averaging cap, is then one step of the cap rule
(`Summation.capWitness`). The comparison and the test of a step are nonzero tests of the strand
values of two templates at complete tuples (`stepSame`, `stepKeep`).

`capStepWitness_isSupportWitness`: the printed witness is a support witness of the record, given
for every step the facts `CapStepFacts` in terms of the strand values of the step templates, the
product form of the first support, and that the last support is the support of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement
open SymPlGH.Evaluation.Summation SymPlGH.Record SymPlGH.Algorithm.BlockFrame

namespace Strand

variable {m R D : ℕ} [NeZero R] [NeZero D]
variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tagLetter : Fin R → Fin D → Fin m)

/-- A step of the cap rule: the template of the comparison (read at two tuples) and the template
of the test (read at one tuple, given twice). -/
abbrev CapStep (m R : ℕ) := List (TemplateEntry m R) × List (TemplateEntry m R)

/-- Bits of a step. -/
abbrev capStepBits (m R : ℕ) : BitEncoding (CapStep m R) :=
  prodBitEncoding (listBitEncoding (templateBits m R)) (listBitEncoding (templateBits m R))

/-- The comparison of a step. -/
def stepSame : Program (CapStep m R × (List (Fin D) × List (Fin D))) Bool
    (prodBitEncoding (capStepBits m R) (prodBitEncoding (Summation.wordBits D) (Summation.wordBits D)))
    boolBitEncoding :=
  (templateNonzeroProgram L par T tagLetter).comp
    ((projectSecond (capStepBits m R) _).fanout ((projectFirst _ _).comp (projectFirst (capStepBits m R) _)))

/-- The test of a step. -/
def stepKeep : Program (CapStep m R × List (Fin D)) Bool
    (prodBitEncoding (capStepBits m R) (Summation.wordBits D)) boolBitEncoding :=
  (templateNonzeroProgram L par T tagLetter).comp
    (((projectSecond (capStepBits m R) (Summation.wordBits D)).fanout
      (projectSecond (capStepBits m R) (Summation.wordBits D))).fanout
      ((projectSecond _ _).comp (projectFirst (capStepBits m R) (Summation.wordBits D))))

set_option backward.isDefEq.respectTransparency false in
/-- The same-step test returns `true` iff the strand value of the step's first program,
    instantiated at `(a, b)`, is nonzero. -/
theorem stepSame_run (e : CapStep m R) (a b : List (Fin D)) :
    (stepSame L par T tagLetter).run (e, (a, b)) = true ↔
      (strandValueProgram L par T).run (e.1.map (instantiate tagLetter (a, b))) ≠ 0 := by
  rw [stepSame, Program.comp_run]
  exact templateNonzeroProgram_run L par T tagLetter (a, b) e.1

set_option backward.isDefEq.respectTransparency false in
/-- The keep-step test holds iff the instantiated program has nonzero value. -/
theorem stepKeep_run (e : CapStep m R) (a : List (Fin D)) :
    (stepKeep L par T tagLetter).run (e, a) = true ↔
      (strandValueProgram L par T).run (e.2.map (instantiate tagLetter (a, a))) ≠ 0 := by
  rw [stepKeep, Program.comp_run]
  exact templateNonzeroProgram_run L par T tagLetter (a, a) e.2

/-- **The facts at one step of the cap rule**, in terms of the strand values of its templates: the
operation is Mal'tsev and preserves the support, the classifier is a congruence, the comparison
detects equal classes on the support (positive tests), the test decides the passing predicate,
which is constant on classes and whose passing part is preserved. -/
structure CapStepFacts (operation : Fin D → Fin D → Fin D → Fin D) (e : CapStep m R) {n r : ℕ}
    (support : (Fin n → Fin D) → Prop) (cls : (Fin n → Fin D) → Fin r)
    (pass : (Fin n → Fin D) → Prop) : Prop where
  malTsev : IsMalTsev operation
  preserves : PreservesRelation operation support
  congruent : LabelCongruence operation support cls
  compare : ∀ a b, support a → support b →
    ((strandValueProgram L par T).run (e.1.map (instantiate tagLetter (List.ofFn a, List.ofFn b))) ≠ 0 ↔
      cls a = cls b)
  test : ∀ a, support a →
    ((strandValueProgram L par T).run (e.2.map (instantiate tagLetter (List.ofFn a, List.ofFn a))) ≠ 0 ↔
      pass a)
  classConst : ∀ a b, support a → support b → cls a = cls b → (pass a ↔ pass b)
  unionPreserved : PreservesRelation operation (fun a => support a ∧ pass a)

/-- The facts of a cap step combine into a class union bound. -/
theorem CapStepFacts.classUnion {operation : Fin D → Fin D → Fin D → Fin D} {e : CapStep m R} {n r : ℕ}
    {support : (Fin n → Fin D) → Prop} {cls : (Fin n → Fin D) → Fin r} {pass : (Fin n → Fin D) → Prop}
    (h : CapStepFacts L par T tagLetter operation e support cls pass) :
    ClassUnionHypotheses (capStepBits m R) (stepSame L par T tagLetter) (stepKeep L par T tagLetter) r
      operation e support cls pass :=
  { malTsev := h.malTsev
    preserves := h.preserves
    congruent := h.congruent
    compare := fun a b ha hb => (stepSame_run L par T tagLetter e _ _).trans (h.compare a b ha hb)
    test := fun a ha => (stepKeep_run L par T tagLetter e _).trans (h.test a ha)
    classConst := h.classConst
    unionPreserved := h.unionPreserved }

variable {C : Type} (bits : BitEncoding C) (r : ℕ) (positive : 0 < r) (fallback : Fin D)
  (operation : Fin D → Fin D → Fin D → Fin D)

/-- **The support witness program**: the frame of the product start, folded through the caps. -/
def capStepWitness
    (startBlocks : Program C (List Unit × List (List ℕ × List (List (Fin D)))) bits
      (prodBitEncoding (listBitEncoding unitBitEncoding)
        (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
          (listBitEncoding (listBitEncoding (finBitEncoding D)))))))
    (steps : Program C (List (CapStep m R)) bits (listBitEncoding (capStepBits m R))) :
    Program C (RecordFrameCode D) bits (recordFrameCodeBits D) :=
  capWitness (capStepBits m R) (stepSame L par T tagLetter) (stepKeep L par T tagLetter) r positive
    fallback operation bits (blockFrameProgram.comp startBlocks) steps

/-- **The printed witness is a support witness of the record.** -/
theorem capStepWitness_isSupportWitness
    (startBlocks : Program C (List Unit × List (List ℕ × List (List (Fin D)))) bits
      (prodBitEncoding (listBitEncoding unitBitEncoding)
        (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
          (listBitEncoding (listBitEncoding (finBitEncoding D)))))))
    (steps : Program C (List (CapStep m R)) bits (listBitEncoding (capStepBits m R)))
    (c : C) {n : ℕ} (hn : (startBlocks.run c).1.length = n)
    (hpart : Partition (startBlocks.run c).2 n)
    (record : (Fin n → Fin D) → L.K) (support : ℕ → (Fin n → Fin D) → Prop)
    (cls : ℕ → (Fin n → Fin D) → Fin r) (pass : ℕ → (Fin n → Fin D) → Prop)
    (first : support 0 = BlockRel (startBlocks.run c).2)
    (next : ∀ j, support (j + 1) = fun a => support j a ∧ pass j a)
    (facts : ∀ j (h : j < (steps.run c).length),
      CapStepFacts L par T tagLetter operation (steps.run c)[j] (support j) (cls j) (pass j))
    (last : support (steps.run c).length = fun z => record z ≠ 0) :
    IsSupportWitness L record
      ((capStepWitness L par T tagLetter bits r positive fallback operation startBlocks steps).run c) := by
  subst hn
  refine capWitness_isSupportWitness (capStepBits m R) (stepSame L par T tagLetter)
    (stepKeep L par T tagLetter) r positive fallback operation bits L _ steps c record support cls pass
    next (fun j h => (facts j h).classUnion) ?_ last
  rw [first, Program.comp_run]
  exact blockFrameProgram_for _ _ hpart

/-! ## Generic start and classifier lemmas -/

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
