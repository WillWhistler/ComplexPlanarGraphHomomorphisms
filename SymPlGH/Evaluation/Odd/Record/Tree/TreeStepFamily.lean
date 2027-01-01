module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKernFamily
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepProgs

/-!
# The tree steps in the family and the programs of the cap order

Lemmas 12.7, 12.8, 15.19, 15.23 and 15.24.

The squared norm and the kernel before every step of the tree of a compiled record lie in the family of the code legs
with zero adjoined (`norms_treeMLoc`, `kernels_treeK0Loc`), so the tree steps lie in the family
(`treeStepsInFamily`). With the programs of the tree steps (`treeStepPrograms`) this gives the programs of the cap
order of a compilation (`capOrderPrograms_of_compilation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.States
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The squared norms and kernels of the tree steps lie in the family** of the code legs with zero adjoined
(Lemmas 12.7, 12.8, 15.19 and 15.23), for every compilation all of whose coupons have adjoint expressions. -/
theorem treeStepsInFamily (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hpiv : I.datum.PivotalBends')
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    {A : I.datum.TermAdjoints I.laws} (S : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q) (hgood : ∀ x, A.Good (C.expr x)) : TreeStepsInFamily I C CL := by
  intro x w t c hx ht _ j hj
  have hg0 : A.Good (Expr.comp (Bend.readAll t) c) := hx ▸ hgood x
  have hg : A.Good (Bend.readAll t) ∧ A.Good c := hg0
  exact ⟨I.datum.norms_treeMLoc I.code I.hr CL S (Bend.readAll t) c hRS hself (Bend.readAll_flat ht) hg.1 hj,
    I.datum.kernels_treeK0Loc I.code I.hr CL S (Bend.readAll t) c hs hb hpiv hRS hself (Bend.readAll_flat ht)
      hg.1 hj⟩

/-- **The programs of the cap order of a compilation** (Section 15): from the tree steps in the family
and the programs of the tree steps. -/
theorem capOrderPrograms_of_compilation {q : ℕ} (hq : 0 < q) (CL : RecordCodeLegs I.datum I.laws q)
    (finite : (projectiveRay (I.L.toMatrixValuePresentation q).K ''
      (planarFamily I.datum I.laws CL).functions (q * q)).Finite)
    (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hpiv : I.datum.PivotalBends')
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    {A : I.datum.TermAdjoints I.laws} (S : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hgood : ∀ x, A.Good (C.expr x)) :
    CapOrderPrograms I C hcaps CL :=
  capOrderPrograms_of_treeSteps I hq CL finite hRS hself S C hcaps hgood
    (treeStepsInFamily I hs hb hpiv hRS hself S C CL hgood) (treeStepPrograms I C CL)

end SymPlGH.Evaluation.Odd.Record
