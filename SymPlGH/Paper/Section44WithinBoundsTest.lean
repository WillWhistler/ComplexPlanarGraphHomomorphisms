module

public import SymPlGH.Paper.Section44WithinBoundsVB1Comp
public import SymPlGH.Paper.Section44WithinBoundsRowsB
public import SymPlGH.Paper.Section44WithinBoundsVB5

/-!
# Theorem 44.4: the shapes within the bounds, as a test

Theorem 44.4 (shapes): "There is a finite list of shapes of certificates of the present case, computed from a code
of a bipartite twinned Hadamard matrix with candidate data whose weighted Hadamard matrix has a nonzero weight at an
odd degree, such that, if the matrix has finite type, some valid shape of the list has, completed, a true sentence.
The list consists of the valid shapes within the bounds of rows 13 to 26 of Table 45.bounds, in the sense of
Section 41.4, *Within the bounds*."

* `PrintedWithin c x`: the shape `x` (uncompleted) is within the bounds: the rows 13 to 26 with (VB2) to (VB4)
  (`PrintedRowsCert`), (VB1) (`WithinVB1`) and (VB5) (`ReductionsVB5`).
* `printedWithinB`: the same as a test (`printedWithinB_iff`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **A shape within the bounds** (Section 41.4, *Within the bounds*, for the case (4) of Table 45.bounds): the
rows 13 to 26 with (VB2) to (VB4), (VB1) and (VB5). -/
def PrintedWithin (c : SheetCode) (x : Shape × GPart × PrimCert) : Prop :=
  PrintedRowsCert x ∧ WithinVB1 (dCarried x.2.2.n) c x ∧ ReductionsVB5 x.2.1

/-- **The test of the bounds.** -/
def printedWithinB (c : SheetCode) (x : Shape × GPart × PrimCert) : Bool :=
  (x.1.layout Cols.ColsLayout).elim false fun lay =>
    rowsB x.2.2.n (printedPeriod x.2.2) x.1 lay x.2.1 && vb1AtB c x.2.2 x.1 x.2.1 lay (dCarried x.2.2.n)

theorem printedWithinB_iff (c : SheetCode) (x : Shape × GPart × PrimCert) :
    printedWithinB c x = true ↔ PrintedWithin c x := by
  unfold printedWithinB PrintedWithin PrintedRowsCert WithinVB1
  cases h : x.1.layout Cols.ColsLayout with
  | none => simp
  | some lay =>
    simp only [Option.elim, Bool.and_eq_true, rowsB_iff, vb1AtB_iff, Option.some.injEq, exists_eq_left']
    exact ⟨fun hh => ⟨hh.1, hh.2, reductionsVB5 _⟩, fun hh => ⟨hh.1, hh.2.1⟩⟩

/-! ### The test is computable -/

open Primrec in
/-- **The test of the bounds is computable**, given computable bounds on the matrices. -/
theorem printedWithinB_computable_of (hN0 : Computable₂ matsN0) (hSz : Computable₂ slotSizeB) :
    Computable₂ printedWithinB := by
  have hs : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1 := Computable.fst.comp Computable.snd
  have hg : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hlay : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.1.layout Cols.ColsLayout :=
    ((Primrec.decode (α := Cols.ColsLayout)).to_comp.comp (Shape.header_computable.comp hs) :)
  have hn : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => p.2.2.2.n :=
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).of_eq fun _ => rfl :
      Primrec fun w : PrimCert => w.n).to_comp.comp hw
  have hper : Computable fun p : SheetCode × (Shape × GPart × PrimCert) => printedPeriod p.2.2.2 :=
    printedPeriod_primrec.to_comp.comp hw
  have hr : Computable₂ fun (p : SheetCode × (Shape × GPart × PrimCert)) (lay : Cols.ColsLayout) =>
      rowsB p.2.2.2.n (printedPeriod p.2.2.2) p.2.1 lay p.2.2.1 :=
    (rowsB_computable.comp (Computable.pair (Computable.pair (hn.comp Computable.fst) (hper.comp Computable.fst))
      (Computable.pair (Computable.pair (hs.comp Computable.fst) (hg.comp Computable.fst)) Computable.snd)) :).to₂
  have hv : Computable₂ fun (p : SheetCode × (Shape × GPart × PrimCert)) (lay : Cols.ColsLayout) =>
      vb1AtB p.1 p.2.2.2 p.2.1 p.2.2.1 lay (dCarried p.2.2.2.n) :=
    ((vb1AtB_computable_of hN0 hSz).comp (Computable.pair (Computable.pair (Computable.pair
      (Computable.fst.comp Computable.fst) (hw.comp Computable.fst))
      (dCarried_primrec.to_comp.comp (hn.comp Computable.fst)))
      (Computable.pair (Computable.pair (hs.comp Computable.fst) (hg.comp Computable.fst)) Computable.snd)) :).to₂
  show Computable fun p : SheetCode × (Shape × GPart × PrimCert) => printedWithinB p.1 p.2
  exact (Computable.option_casesOn hlay (Computable.const false)
    (Primrec.and.to_comp.comp hr hv).to₂).of_eq fun p => by
      unfold printedWithinB
      cases p.2.1.layout Cols.ColsLayout <;> rfl

end SymPlGH.Paper.PrintedRows
