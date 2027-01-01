module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms
public import SymPlGH.Evaluation.Odd.Record.EntryPartsFamily
public import SymPlGH.Evaluation.Odd.Record.Obligations
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadPrinter
public import SymPlGH.Geometry.PlaneTreeTwoProgram
public import SymPlGH.Geometry.ContourPrograms
public import SymPlGH.Evaluation.Odd.DoubledPeriod
public import SymPlGH.Evaluation.EntryPeriodOne
public import SymPlGH.Evaluation.Odd.Record.LetterCapInput

/-!
# The odd record evaluation from one compilation with its support data (Section 15)

Lemma 15.19 the numerical family, (iii) the support witness, (iv) the complete entries;
Lemma 15.23 (the cap order and the cap tests); Lemma 17.24 and Theorem 15.1.

The support witness of Lemma 15.23 is needed only for the compilation that the evaluator runs. The support data of
one read record compilation (`OddRecordInputs.CompiledSupport`) are: code legs with a physical frame of the record
datum, its closure, its top wiring and finitely many rays of its readings Lemma 17.24; the scalar at the root, the
star of the root, standard and pivotal bends; adjoint expressions of the coupons with their sources; the compilation,
its caps natural letter caps, every coupon of it with an adjoint expression; the programs of the cap test and of the
kernel test on the record legs (`CapTestPhysPrograms`); and the programs of the steps and of the first frame of the cap
order.

* `EntryLabelParts`: **the parts of Lemma 15.24 for every top label**: phase data with a tree encoding whose trees
  are correct, valid and gated on the read inputs with natural letter caps (`RecordDatum.LetterCapInput`), and the
  physical phase program of Lemma 15.24 of the label on them; the parts at the verification data of
  every label give them
  (`entryLabelParts_of_entryParts`).
* `oddRecordEvaluation_of_compiledSupport`: **the odd record evaluation from the support data of one compilation**,
  with the snake identities of the letters and the parts of Lemma 15.24 for every top label: the block support
  witness of the compilation (`blockSupport_of_capTestPhys`), the planar family of the code legs with finitely many
  rays and its block records (Lemma 15.19), and the entry program on the records with natural letter caps, which
  contain the records of the compilation (Lemma 15.24, `recordReadEntryProgramOn_of_labelParts`).
* `AtCompiledChoicePos`, `oddCyclicEvaluatorsAtRoots_of_compiledChoicePos`: **the odd cyclic evaluators at roots from
  one compilation with its support data at every support pair** of entry period at least four; at entry period
  `m = 2^s ≥ 2` through the presentation read at entry period `2m` (`valueInFP_of_doubled`); at entry
  period one the value of the single colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Evaluation.Odd.Phase (PhysPhaseProgram)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The support data of one compilation** (for Theorem 15.1): code legs with a physical frame of
the record datum, its closure, its top wiring and finitely many rays of its readings Lemma 17.24; the scalar at the
root, the star of the root, standard and pivotal bends; adjoint expressions of the coupons with their sources; one read
record compilation whose caps are natural letter caps, every coupon of it with an adjoint expression; the programs of
the cap test and of the kernel test on the record legs; and the programs of the steps and of the first frame of the cap
order. -/
def OddRecordInputs.CompiledSupport (I : OddRecordInputs D period) : Prop :=
  ∃ (q : ℕ) (_ : 0 < q) (CL : RecordCodeLegs I.datum I.laws q) (PF : PhysicalFrame I.datum q)
    (_ : PhysicalClosure PF I.laws CL) (_ : TopWiring PF)
    (_ : ∀ (s t : Shape I.datum.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range
        (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (_ : I.datum.RootScalarAt I.laws) (_ : I.datum.star I.datum.root = I.datum.root)
    (_ : I.datum.StandardBends) (_ : I.datum.PivotalBends')
    (A : I.datum.TermAdjoints I.laws) (_ : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (_ : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse I.datum.IsLetterCap c),
    (∀ x, A.Good (C.expr x)) ∧ CapTestPhysPrograms I C CL ∧ CapOrderPrograms I C hcaps CL

/-- **The parts of Lemma 15.24 for every top label** (Lemma 15.24): for every top label `g`, phase
data with a tree encoding whose trees are correct, valid and gated on the read inputs with natural letter caps, and
the physical phase program of Lemma 15.24 on the read tree inputs of label `g` with natural letter caps. -/
def EntryLabelParts (I : OddRecordInputs D period) : Prop :=
  ∀ g : I.datum.Perms, ∃ (P : PhaseRecipe I.datum I.laws) (E : TreeEncoding P),
    E.CorrectReadOn (I.datum.LetterCapInput I.laws) ∧ PhaseTreesValidReadOn E (I.datum.LetterCapInput I.laws) ∧
      PhaseTreesGatedReadOn P I.code E (I.datum.LetterCapInput I.laws) ∧
        Nonempty (PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading
          (E.AdmissibleReadAtOn (I.datum.LetterCapInput I.laws) g))

/-- **The odd record evaluation from the support data of one compilation** (for Theorem 15.1): the block support
witness of the compilation (`blockSupport_of_capTestPhys`, with the snake identities of the letters), the planar family
of the code legs with finitely many rays containing the block records (Lemma 17.24), and the entry program from the
parts of Lemma 15.24 for every top label (Lemma 15.24, `recordReadEntryProgram_of_labelParts`). -/
theorem oddRecordEvaluation_of_compiledSupport (I : OddRecordInputs D period) (hs : I.datum.Snake)
    (parts : EntryLabelParts I) (h : I.CompiledSupport) : Nonempty (OddRecordEvaluation D period) := by
  obtain ⟨q, hq, CL, PF, closure, top, finite, hRS, hself, hb, hpiv, A, S, C, hcaps, hletter, hgood, hprog, horder⟩ :=
    h
  have hfin := planarFamily_rays_finite_of_physical closure top finite (q * q)
  obtain ⟨witness, sound⟩ := blockSupport_of_capTestPhys I hq CL hfin hRS hself hs hb hpiv S C hcaps hgood
    hprog horder
  obtain ⟨E⟩ := recordReadEntryProgramOn_of_labelParts I.code parts
  have hC : ∀ x, ∀ y : ShapedInput I.datum, y.expr = C.expr x → I.datum.LetterCapInput I.laws y := fun x y hy => by
    obtain ⟨_, _, _, h₁, hl⟩ := hletter x
    obtain ⟨_, _, _, h₂, hn⟩ := hcaps x
    exact I.datum.letterCapInput_of_expr_eq I.laws (hy.trans h₁) hl (hy.trans h₂) hn
  exact ⟨oddRecordEvaluationOfReadPrograms I.ι I.datum I.laws I.root C I.hd I.code I.hr E hC
    (CL.legKinds I.code I.hr hq) (planarFamily I.datum I.laws CL)
    hfin (fun x => record_mem_planarFamily I.datum I.laws CL I.code I.hr (C.expr x)) witness sound⟩

/-- **One compilation with its support data at every support pair of entry period at least four**
(for Theorem 15.1): at every support pair with flat normalizations of every two-power cyclic
presentation of entry period
`2^s`, `s ≥ 2`, with finite raw type and conjugation roots, record inputs with the snake identities of the letters,
the parts of Lemma 15.24 for every top label, and the support data of one compilation. -/
def AtCompiledChoicePos : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → C.HasFiniteRawType → D.ConjugationRoots →
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)),
        pair.left.FlatSupportResources → pair.right.FlatSupportResources →
          ∃ I : OddRecordInputs D (2 ^ s), I.datum.Snake ∧ EntryLabelParts I ∧ I.CompiledSupport

/-- **The odd cyclic evaluators at roots from one compilation at every support pair** (Lemmas 15.5
and 15.7): at entry period one the value of the single colour (`valueInFP_of_entryPeriod_one`), at entry period
`m = 2^s ≥ 2` the value of the presentation read at entry period `2m` (`valueInFP_of_doubled`), from the odd
record evaluation of the compilation with its support data at every support pair there (Theorem 15.1). -/
theorem oddCyclicEvaluatorsAtRoots_of_compiledChoicePos (make : AtCompiledChoicePos) :
    SymPlGH.Evaluation.Sorted.OddCyclicEvaluatorsAtRoots := by
  intro q P Rp D s C _ finite tagOne _ roots orders
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact C.valueInFP_of_entryPeriod_one (pow_zero 2)
  · have finite₂ := hasFiniteRawType_doubled C orders finite
    refine valueInFP_of_doubled C orders
      (SymPlGH.Evaluation.Odd.valueInFP_of_supportPairCommonEvaluationAt (doubledPresentation C)
        (hasLocalTagOneWord_doubled orders tagOne) finite₂ roots
        (supportPairCommonEvaluationAt_of_records (doubledPresentation C) fun _ _ pair left right => ?_))
    obtain ⟨I, hsnake, parts, h⟩ := make (doubledPresentation C) (by omega) finite₂ roots pair left right
    exact oddRecordEvaluation_of_compiledSupport I hsnake parts h

end SymPlGH.Evaluation.Odd.Record
