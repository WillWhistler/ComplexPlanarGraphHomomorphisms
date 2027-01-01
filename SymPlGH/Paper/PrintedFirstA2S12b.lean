module

public import SymPlGH.Paper.Section12WitnessSetsBound

/-!
# Lemma 12.4 as printed

From a witness set (a frame) of a preserved set and a comparison deciding "same class", the
labelling program computes the class of every tuple; the class union program, run with the frame
stored in the context and the test "the label is `tag`", computes a witness set of each class,
with a tuple of the class among its rows; and with any test constant on the classes whose
passing part is preserved it computes a witness set of that preserved union. Every witness set so
computed has at most `r + 2k(|ℒ| r)²` tuples, `r` bounding the number of classes, `k = n` the number
of positions and `|ℒ| = d` the number of labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record

variable {C : Type} (bits : BitEncoding C) {d : ℕ}

local notation "W" => wordBits d
local notation "F" => recordFrameCodeBits d
local notation "B" => prodBitEncoding bits (recordFrameCodeBits d)

variable (same : Program (C × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding bits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable (r : ℕ) (positive : 0 < r) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)

/-- The test "the computed label is `tag`", read in the context with its frame. -/
def classTest (tag : Fin r) : Program ((C × RecordFrameCode d) × List (Fin d)) Bool
    (prodBitEncoding B W) boolBitEncoding :=
  (ofFiniteDomain (finBitEncoding r) boolBitEncoding (fun t => decide (t = tag))).comp
    (classQuery bits same r positive fallback operation)

/-- The witness set of the class with the computed label `tag`: the class union program with the
frame stored in the context and the test `classTest tag`. -/
def classWitnessProgram (tag : Fin r) :
    Program ((C × RecordFrameCode d) × RecordFrameCode d) (RecordFrameCode d)
      (prodBitEncoding B F) F :=
  classUnionProgram B (sameWithFrame bits same) (classTest bits same r positive fallback operation tag)
    r positive fallback operation

/-- **Lemma 12.4** (witness sets of the classes). Let `code` be a witness set (a frame) of a
preserved set `support` of tuples with `n` positions, `cls` a classifier into `r` classes that is
a congruence for the Mal'tsev operation, and `same` a program deciding "same class". Then
(1) the labelling program `classQuery` computes, in polynomial time, a label of every tuple, two
tuples having the same label exactly when they are in the same class; (2) for every class, the
program `classWitnessProgram` at its label computes a witness set of the class, with a tuple of the
class among its rows, and with at most `r + 2n(d r)²` tuples; (3) for every test constant on the
classes whose passing part is preserved, `classUnionProgram` computes a witness set of the passing
part, with at most `r + 2n(d r)²` tuples. -/
theorem lemma_12_4_printed (c : C) (code : RecordFrameCode d) {n : ℕ}
    {support : (Fin n → Fin d) → Prop} {cls : (Fin n → Fin d) → Fin r}
    (frame : RecordFrameFor support code) (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation support)
    (congruent : LabelCongruence operation support cls)
    (compare : ∀ a b, support a → support b →
      (same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ cls a = cls b)) :
    -- (1) the classes are computed
    (∀ a b, support a → support b →
      ((classQuery bits same r positive fallback operation).run ((c, code), List.ofFn a) =
          (classQuery bits same r positive fallback operation).run ((c, code), List.ofFn b) ↔
        cls a = cls b)) ∧
    -- (2) a witness set of each class, with a tuple of the class, and the bound
    (∀ a, support a →
      let out := (classWitnessProgram bits same r positive fallback operation
        ((classQuery bits same r positive fallback operation).run ((c, code), List.ofFn a))).run
          ((c, code), code)
      RecordFrameFor (fun b => support b ∧ cls b = cls a) out ∧
        out.2.length ≤ r + 2 * n * (d * r) ^ 2 ∧
        ∃ row ∈ out.2, ∃ b, row = List.ofFn b ∧ support b ∧ cls b = cls a) ∧
    -- (3) a witness set of every preserved union of classes, and the bound
    (∀ (keep : Program (C × List (Fin d)) Bool (prodBitEncoding bits (wordBits d)) boolBitEncoding)
      {pass : (Fin n → Fin d) → Prop},
      ClassUnionHypotheses bits same keep r operation c support cls pass →
      RecordFrameFor (fun a => support a ∧ pass a)
          ((classUnionProgram bits same keep r positive fallback operation).run (c, code)) ∧
        ((classUnionProgram bits same keep r positive fallback operation).run (c, code)).2.length ≤
          r + 2 * n * (d * r) ^ 2) := by
  classical
  -- the labelling hypotheses in the context with its frame
  have labelHyp : LabelHypotheses B (sameWithFrame bits same) operation (c, code)
      ((seedsOfFrame bits).run (c, code)) support cls :=
    { malTsev := malTsev
      frame := frame.frame
      wellFormed := fun row mem => by
        have := frame.rowLength row mem
        exact ⟨fun i => row.get ⟨i, by omega⟩, by
          apply List.ext_get
          · simp [this]
          · intro i h1 h2
            simp⟩
      preserves := preserves
      congruent := congruent
      compare := compare }
  let label : (Fin n → Fin d) → Fin r := fun a =>
    (classQuery bits same r positive fallback operation).run ((c, code), List.ofFn a)
  have sameClass : ∀ a b, support a → support b → (label a = label b ↔ cls a = cls b) :=
    fun a b ha hb => labelProgram_eq_iff B (sameWithFrame bits same) fallback operation positive
      (seedsOfFrame bits) labelHyp a b ha hb
  have labelCong : LabelCongruence operation support label :=
    labelProgram_congruence B (sameWithFrame bits same) fallback operation positive
      (seedsOfFrame bits) labelHyp
  refine ⟨sameClass, fun a ha => ?_, fun keep pass hyp =>
    classUnionProgram_witness_bound bits same keep r positive fallback operation c code frame hyp⟩
  -- the class of `a` as a passing part
  let tag := label a
  have hyp : ClassUnionHypotheses B (sameWithFrame bits same)
      (classTest bits same r positive fallback operation tag) r operation (c, code) support cls
      (fun b => label b = tag) :=
    { malTsev := malTsev
      preserves := preserves
      congruent := congruent
      compare := fun x y hx hy => compare x y hx hy
      test := fun x _ => by
        show decide (label x = tag) = true ↔ label x = tag
        exact decide_eq_true_iff
      classConst := fun x y hx hy hxy => by
        have e := (sameClass x y hx hy).mpr hxy
        exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
      unionPreserved := by
        rintro x y z ⟨sx, lx⟩ ⟨sy, ly⟩ ⟨sz, lz⟩
        refine ⟨preserves x y z sx sy sz, ?_⟩
        have e := labelCong x y z x x x sx sy sz sx sx sx rfl (ly.trans lx.symm) (lz.trans lx.symm)
        have fixed : tupleTernaryOperation operation x x x = x := by
          funext i
          exact malTsev.1 (x i) (x i)
        rw [fixed] at e
        exact e.trans lx }
  have bound := classUnionProgram_witness_bound B (sameWithFrame bits same)
    (classTest bits same r positive fallback operation tag) r positive fallback operation (c, code)
    code frame hyp
  have rel : (fun b => support b ∧ label b = tag) = (fun b => support b ∧ cls b = cls a) := by
    funext b
    apply propext
    exact ⟨fun ⟨hb, e⟩ => ⟨hb, (sameClass b a hb ha).mp e⟩,
      fun ⟨hb, e⟩ => ⟨hb, (sameClass b a hb ha).mpr e⟩⟩
  rw [rel] at bound
  refine ⟨bound.1, bound.2, ?_⟩
  obtain ⟨b, hb⟩ := bound.1.frame.nonempty_of_nonempty a ⟨ha, rfl⟩
  exact ⟨List.ofFn b, hb, b, rfl, bound.1.frame.subset b hb⟩

end SymPlGH.Evaluation.Summation
