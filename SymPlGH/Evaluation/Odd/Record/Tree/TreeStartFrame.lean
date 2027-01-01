module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEnd
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRuleSurvive
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalAssembly
public import SymPlGH.Evaluation.Odd.Record.Cap.CapCountProgram
public import SymPlGH.Problem.NormWitnessFrame
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The frame of the first support from the local steps of the tree

Lemmas 12.7 and 12.8 (the local step: one can start at the unit with all labels already
present and unused labels free, and the witness is updated using only key comparison and complete zero tests of the
kernel and next norm), Lemmas 15.18, 15.23 and 15.24.

The first support `Σ_0` of the cap order of a compiled record (`capRuleL`) is the support after the local steps of its
tree (`capSupport_treeRule_last`), and the cap order of these steps (`treeRule`) starts from a support that does not
depend on the tuple (`treeRule_tree_iff`). So `Σ_0` has a frame computed by the cap rule over the tree steps
(`treeStart_of_steps`): start from the frame of all tuples on the legs, or from the empty frame (`treeFirstFrame`),
and fold the class union step over the steps, each a positive cap step (`CapRuleData.positive_cap_step_fk`), given

* the squared norms and kernels of the tree steps in the family of the code legs with zero adjoined
  (`TreeStepsInFamily`);
* the programs of the tree steps: their number, the markers of the legs, a test that labels exist, and at every step
  the kernel and the test of the step at complete tuples of the support before it (`TreeStepPrograms`).

The support after the last step is preserved because the squared norm before the first cap lies in the family
(`norms_capMLoc`), and without caps because the block record does (`preserves_treeLast`). With the program of the cap
count this gives the programs of the cap order (`capOrderPrograms_of_treeSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.States
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- **A frame of the support after the tree is a frame of the first support of the cap order**
(Lemmas 12.7, 12.8, 15.18 and 15.23), for every decomposition of the record expression into its read
tree and its cap system. -/
theorem frameFor_capRuleL_tree (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) (hnat : R.CapsNaturalE laws e)
    (frame : RecordFrameCode q)
    (h : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w [])
      (_ : e = Expr.comp (Bend.readAll t) c) (ht : Bend.IsFlatTreeState t), IsCapSystem c →
      RecordFrameFor (capSupport (R.treeRule code hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).tree
        (R.treeRule code hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).pass
        (R.treeStepCount (Bend.readAll t) + 1)) frame) :
    RecordFrameFor (R.capRuleL code hr CL he hnat).tree frame := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  have h1 := h t c rfl ht hc
  rw [R.capSupport_treeRule_last code hr CL (Bend.readAll t) c (Bend.readAll_flat ht) hc hRS hself] at h1
  exact h1

/-- **The support after the tree is preserved** (Lemma 15.19): it is the support before the first cap, where the
squared norm lies in the family of the code legs with zero adjoined, and without caps the support of the block
record, which lies in that family. -/
theorem preserves_treeLast {A : R.TermAdjoints laws} (S : AdjSources A code hr) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root)
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (planarFamily R laws CL).functions (q * q)).Finite)
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w [])
    (ht : Bend.IsFlatTreeState t) (hc : IsCapSystem c) (hgood : A.Good (Expr.comp (Bend.readAll t) c)) :
    PreservesRelation (capOp (planarFamily R laws CL).withZero (ClosedRecordFamily.finite_withZero _ finite))
      (capSupport (R.treeRule code hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).tree
        (R.treeRule code hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).pass
        (R.treeStepCount (Bend.readAll t) + 1)) := by
  rw [R.capSupport_treeRule_last code hr CL (Bend.readAll t) c (Bend.readAll_flat ht) hc hRS hself]
  by_cases h0 : R.capSteps (Expr.comp (Bend.readAll t) c) = 0
  · simp only [h0, ↓reduceIte]
    exact (capOp_spec _ _).2 _ _
      (blockRecord_mem_withZero code (maskedRecordsInFamily_planarFamily R laws CL code hr) _)
  · simp only [h0, ↓reduceIte]
    obtain ⟨f, hf, hval⟩ := norms_capMLoc (CL := CL) A hRS hself S ⟨w, t, c, rfl, ht, hc⟩ hgood
      (Nat.pos_of_ne_zero h0)
    have e1 : (fun z => R.capMLoc code hr CL (Expr.comp (Bend.readAll t) c) 0 z ≠ 0) = fun z => f z ≠ 0 := by
      funext z
      apply propext
      refine (not_congr (trace_eq_zero_iff_of_isGram (R.isGram_capMLoc code hr CL _ 0 z))).symm.trans ?_
      rw [← hval]
      exact embedding_ne_zero_iff (f z)
    rw [e1]
    exact (capOp_spec _ _).2 _ f hf

end RecordDatum

/-! ## The first frame and the steps as programs -/

/-- The frame with the given markers and no rows. -/
def emptyFrameProgram (q : ℕ) :
    Program (List Unit) (RecordFrameCode q) (listBitEncoding unitBitEncoding) (recordFrameCodeBits q) :=
  (Program.identity (listBitEncoding unitBitEncoding)).fanout
    (constant (listBitEncoding unitBitEncoding) (listBitEncoding (listBitEncoding (finBitEncoding q))) [])

/-- Running the empty frame program gives the input with no frames. -/
theorem emptyFrameProgram_run {q : ℕ} (m : List Unit) : (emptyFrameProgram q).run m = (m, []) := by
  simp [emptyFrameProgram]

/-- **The frame without rows frames the empty relation.** -/
theorem emptyFrame_for {q n : ℕ} (m : List Unit) (hm : m.length = n) :
    RecordFrameFor (fun _ : Fin n → Fin q => False) (m, []) :=
  ⟨hm, fun _ h => by simp at h, ⟨fun _ h => by simp at h, fun _ h => h.elim, fun _ _ _ h => h.elim⟩⟩

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The programs of the tree steps** (Lemmas 12.7, 12.8, 15.23 and 15.24): for every compiled expression the
number of the local steps of its tree, the markers of its legs and a test that it has labels, and at every step and
complete tuples of the support before it the test of the step and the kernel of the local operators. -/
def TreeStepPrograms (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) : Prop :=
  ∃ (count legs : Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι)
        (listBitEncoding unitBitEncoding))
    (labelled : Program (OddContext D period I.ι) Bool (oddContextBits D period I.ι) boolBitEncoding)
    (keep : Program ((ℕ × OddContext D period I.ι) × List (Fin q)) Bool
        (prodBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι)) (wordBits q))
        boolBitEncoding)
    (same : Program ((ℕ × OddContext D period I.ι) × (List (Fin q) × List (Fin q))) Bool
        (prodBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι))
          (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding),
    (∀ x, (legs.run x).length = I.datum.legArity I.laws CL (C.expr x)) ∧
    (∀ x, labelled.run x = true ↔ Nonempty (Expr.Labels I.datum.Perms I.datum.readerCount (C.expr x))) ∧
    ∀ x {w : List (Fin I.datum.letters)} (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w [])
      (_ : C.expr x = Expr.comp (Bend.readAll t) c) (ht : Bend.IsFlatTreeState t), IsCapSystem c →
      (count.run x).length = I.datum.treeStepCount (Bend.readAll t) + 1 ∧
      (∀ j, j < I.datum.treeStepCount (Bend.readAll t) + 1 →
        ∀ a : Fin (I.datum.legArity I.laws CL (Expr.comp (Bend.readAll t) c)) → Fin q,
        (I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).M j a ≠ 0 →
          (keep.run ((j, x), List.ofFn a) = true ↔
            (I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).pass j a)) ∧
      ∀ j, j < I.datum.treeStepCount (Bend.readAll t) + 1 →
        ∀ a b : Fin (I.datum.legArity I.laws CL (Expr.comp (Bend.readAll t) c)) → Fin q,
        (I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).M j a ≠ 0 →
        (I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).M j b ≠ 0 →
          (same.run ((j, x), (List.ofFn a, List.ofFn b)) = true ↔
            ((I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).M j a *
              (I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).M j b).trace ≠ 0)

/-- **The squared norms and kernels of the tree steps lie in the family** of the code legs with zero adjoined
(Lemmas 12.7, 12.8 and 15.19), for every compiled expression. -/
def TreeStepsInFamily (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) : Prop :=
  ∀ x {w : List (Fin I.datum.letters)} (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w [])
    (_ : C.expr x = Expr.comp (Bend.readAll t) c) (ht : Bend.IsFlatTreeState t), IsCapSystem c →
    ∀ j, j < I.datum.treeStepCount (Bend.readAll t) + 1 →
      (I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)).InFamilyFK
        (planarFamily I.datum I.laws CL).withZero j

/-- **The contexts of the tree steps**: `(j, x)` for every `j` below the number of steps. -/
def treeStepList (count : Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι)
      (listBitEncoding unitBitEncoding)) :
    Program (OddContext D period I.ι) (List (ℕ × OddContext D period I.ι)) (oddContextBits D period I.ι)
      (listBitEncoding (prodBitEncoding natBitEncoding (oddContextBits D period I.ι))) :=
  (attachRetainedToFramedList natBitEncoding (oddContextBits D period I.ι)).comp
    (((mapFramedList (projectFirst natBitEncoding unitBitEncoding)).comp
      ((enumerateFramedList unitBitEncoding).comp count)).fanout (Program.identity (oddContextBits D period I.ι)))

/-- Running the tree step list pairs each step index with the context. -/
theorem treeStepList_run (count : Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι)
      (listBitEncoding unitBitEncoding)) (x : OddContext D period I.ι) :
    (treeStepList I count).run x = (List.range (count.run x).length).map fun j => (j, x) := by
  simp only [treeStepList, Program.comp_run, Program.fanout_run, attachRetainedToFramedList_run, mapFramedList_run,
    enumerateFramedList_run, Program.identity_run]
  have hpf : (projectFirst natBitEncoding unitBitEncoding).run = Prod.fst :=
    funext fun pr => projectFirst_run natBitEncoding unitBitEncoding pr
  rw [hpf, map_fst_mapIdx_units]

open Classical in
/-- **The test of the first support**: the test that labels exist when `L_h` has a nonzero column, `false`
otherwise. -/
def treeLive (labelled : Program (OddContext D period I.ι) Bool (oddContextBits D period I.ι) boolBitEncoding) :
    Program (OddContext D period I.ι) Bool (oddContextBits D period I.ι) boolBitEncoding :=
  if ∃ s, I.datum.rootStart s ≠ 0 then labelled
  else constant (oddContextBits D period I.ι) boolBitEncoding false

/-- **The first frame of the tree steps**: the frame of all tuples on the legs when the first support is full, the
frame without rows otherwise. -/
def treeFirstFrame (legs : Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι)
      (listBitEncoding unitBitEncoding))
    (live : Program (OddContext D period I.ι) Bool (oddContextBits D period I.ι) boolBitEncoding) {q : ℕ}
    (fallback : Fin q) :
    Program (OddContext D period I.ι) (RecordFrameCode q) (oddContextBits D period I.ι) (recordFrameCodeBits q) :=
  (selectByBool (recordFrameCodeBits q)).comp
    (live.fanout (((freeRecordFrameProgram fallback).comp legs).fanout ((emptyFrameProgram q).comp legs)))

/-- Running the first frame program builds the first frame. -/
theorem treeFirstFrame_run (legs : Program (OddContext D period I.ι) (List Unit) (oddContextBits D period I.ι)
      (listBitEncoding unitBitEncoding))
    (live : Program (OddContext D period I.ι) Bool (oddContextBits D period I.ι) boolBitEncoding) {q : ℕ}
    (fallback : Fin q) (x : OddContext D period I.ι) :
    (treeFirstFrame I legs live fallback).run x =
      if live.run x then (freeRecordFrameProgram fallback).run (legs.run x) else (legs.run x, []) := by
  simp only [treeFirstFrame, Program.comp_run, Program.fanout_run, selectByBool_run, emptyFrameProgram_run]

/-! ## The frame of the first support -/

/-- **The witness of Lemma 15.23 for `Σ_0` by the local steps of the tree** (Lemmas 12.7 and 12.8):
from the squared norms
and
kernels of the tree steps in the family of the code legs and the programs of the tree steps, a program printing a frame
of the first support of the cap order of every compiled record. -/
theorem treeStart_of_steps {q : ℕ} (hq : 0 < q) (CL : RecordCodeLegs I.datum I.laws q)
    (finite : (projectiveRay (I.L.toMatrixValuePresentation q).K ''
      (planarFamily I.datum I.laws CL).functions (q * q)).Finite)
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    {A : I.datum.TermAdjoints I.laws} (S : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hgood : ∀ x, A.Good (C.expr x)) (hfam : TreeStepsInFamily I C CL) (progs : TreeStepPrograms I C CL) :
    ∃ start : Program (OddContext D period I.ι) (RecordFrameCode q) (oddContextBits D period I.ι)
        (recordFrameCodeBits q),
      ∀ x, RecordFrameFor
        (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree (start.run x) := by
  classical
  obtain ⟨count, legs, labelled, keep, same, hlegs, hlab, hsteps⟩ := progs
  let fallback : Fin q := ⟨0, hq⟩
  let finite' := ClosedRecordFamily.finite_withZero _ finite
  let ebits := prodBitEncoding natBitEncoding (oddContextBits D period I.ι)
  let op := capOp (planarFamily I.datum I.laws CL).withZero finite'
  let r := I.datum.treeBound CL + 1
  refine ⟨capWitness ebits same keep r (Nat.succ_pos _) fallback op (oddContextBits D period I.ι)
      (treeFirstFrame I legs (treeLive I labelled) fallback) (treeStepList I count), fun x => ?_⟩
  refine I.datum.frameFor_capRuleL_tree I.code I.hr CL hRS hself (C.readShape x) _ _ ?_
  intro w t c heq ht hc
  obtain ⟨hcount, hkeep, hsame⟩ := hsteps x t c heq ht hc
  set Dt := I.datum.treeRule I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht) with hDt
  have hDsteps : Dt.steps = I.datum.treeStepCount (Bend.readAll t) + 1 := rfl
  have hrun := treeStepList_run I count x
  have hlen : ((treeStepList I count).run x).length = Dt.steps := by
    rw [hrun, List.length_map, List.length_range, hcount, hDsteps]
  have hget : ∀ j (h : j < ((treeStepList I count).run x).length), ((treeStepList I count).run x)[j] = (j, x) := by
    intro j h
    simp only [hrun, List.getElem_map, List.getElem_range]
  -- every tree step is a positive cap step
  have hpos : ∀ j (h : j < ((treeStepList I count).run x).length),
      PositiveCapStep ebits same keep r op ((treeStepList I count).run x)[j] (capSupport Dt.tree Dt.pass j)
        (Dt.pass j) := by
    intro j h
    have hj : j < Dt.steps := hlen ▸ h
    rw [hget j h]
    have hsurv : PreservesRelation op (capSupport Dt.tree Dt.pass (j + 1)) := by
      by_cases hj1 : j + 1 < Dt.steps
      · exact Dt.preserves_of_FK _ finite' hj1 (hfam x t c heq ht hc (j + 1) hj1)
      · have he : j + 1 = I.datum.treeStepCount (Bend.readAll t) + 1 := by omega
        rw [he]
        exact I.datum.preserves_treeLast I.code I.hr CL S hRS hself finite t c ht hc (heq ▸ hgood x)
    exact Dt.positive_cap_step_fk _ finite' ebits same keep r (Nat.le_succ _) (j, x) hj (hfam x t c heq ht hc j hj)
      hsurv (fun a b ha hb => hsame j hj a b ((Dt.supported j hj a).mp ha) ((Dt.supported j hj b).mp hb))
      (fun a ha => hkeep j hj a ((Dt.supported j hj a).mp ha))
  -- the classes of the steps
  have exists_cls : ∀ j, ∃ cls : (Fin (I.datum.legArity I.laws CL (Expr.comp (Bend.readAll t) c)) → Fin q) → Fin r,
      ∀ h : j < ((treeStepList I count).run x).length,
        ClassUnionHypotheses ebits same keep r op ((treeStepList I count).run x)[j] (capSupport Dt.tree Dt.pass j) cls
          (Dt.pass j) := by
    intro j
    by_cases h : j < ((treeStepList I count).run x).length
    · obtain ⟨cls, hyp⟩ := classUnionHypotheses_of_positive ebits same keep r op _ (hpos j h) (Nat.succ_pos _)
      exact ⟨cls, fun _ => hyp⟩
    · exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun h' => absurd h' h⟩
  choose cls hcls using exists_cls
  -- the first frame
  have hlegs' : (legs.run x).length = I.datum.legArity I.laws CL (Expr.comp (Bend.readAll t) c) := by
    rw [hlegs x, heq]
  have htree := I.datum.treeRule_tree_iff I.code I.hr CL (Bend.readAll t) c (Bend.readAll_flat ht)
  have hfirst : RecordFrameFor (capSupport Dt.tree Dt.pass 0)
      ((treeFirstFrame I legs (treeLive I labelled) fallback).run x) := by
    change RecordFrameFor Dt.tree _
    rw [treeFirstFrame_run]
    by_cases hlive : (treeLive I labelled).run x = true
    · rw [ite_eq_left hlive]
      have hall : Dt.tree = fun _ => True := by
        funext z
        apply propext
        rw [htree z]
        refine iff_of_true ?_ trivial
        unfold treeLive at hlive
        split_ifs at hlive with hs
        · exact ⟨heq ▸ (hlab x).mp hlive, hs⟩
        · simp at hlive
      rw [hall, (List.eq_replicate_iff (a := ())).mpr ⟨hlegs', fun b _ => Subsingleton.elim b ()⟩]
      exact freeRecordFrameProgram_for fallback _
    · rw [ite_eq_right hlive]
      have hnone : Dt.tree = fun _ => False := by
        funext z
        apply propext
        rw [htree z]
        refine iff_of_false ?_ id
        rintro ⟨hn, hs⟩
        apply hlive
        unfold treeLive
        rw [ite_eq_left hs]
        exact (hlab x).mpr (heq ▸ hn)
      rw [hnone]
      exact emptyFrame_for _ hlegs'
  have key := capFold_for ebits same keep r (Nat.succ_pos _) fallback op ((treeStepList I count).run x)
    (capSupport Dt.tree Dt.pass) cls Dt.pass (fun j => capSupport_succ _ _ j) (fun j h => hcls j h) _ hfirst
  rw [hlen] at key
  exact key

/-- **The programs of the cap order from the local steps of the tree** (Section 15): the cap count
of the compilation and the frame of the first support. -/
theorem capOrderPrograms_of_treeSteps {q : ℕ} (hq : 0 < q) (CL : RecordCodeLegs I.datum I.laws q)
    (finite : (projectiveRay (I.L.toMatrixValuePresentation q).K ''
      (planarFamily I.datum I.laws CL).functions (q * q)).Finite)
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    {A : I.datum.TermAdjoints I.laws} (S : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hgood : ∀ x, A.Good (C.expr x)) (hfam : TreeStepsInFamily I C CL) (progs : TreeStepPrograms I C CL) :
    CapOrderPrograms I C hcaps CL := by
  obtain ⟨start, hstart⟩ := treeStart_of_steps I hq CL finite hRS hself S C hcaps hgood hfam progs
  exact capOrderPrograms_of_start I C hcaps CL start hstart

end SymPlGH.Evaluation.Odd.Record
