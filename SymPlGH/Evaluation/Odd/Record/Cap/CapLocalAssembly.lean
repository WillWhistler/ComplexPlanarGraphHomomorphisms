module

public import SymPlGH.Evaluation.Odd.Record.OddAssembly
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalTop
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNatural
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalLast

/-!
# Lemma 15.23 on blocks of code legs from the local cap order, at the inputs

See Section 15. At the inputs of the odd evaluators,
the block record of every compiled record whose cap coupons are natural has a support witness
(`blockSupport_of_capRuleL`), given the finitely many rays of the planar family of the code legs, the scalar
assertion at the root for record terms with inserted roots, the snake identities, the standard bends and the pivotal
relation of the bends, adjoint expressions of the coupons of the compiled expressions with their sources, and the
kernel and cap test programs with the frame of the first support, the steps running over every cap. The squared norm
before every cap is the doubled record of the prefix with the root read (`norms_capMLoc`), the kernel is a doubled
record on the two halves (`kernels_capK0Loc`), and the support after the last arc is the support of the block record
(`capSupport_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The cap coupons of every compiled expression are natural** when its cap system uses natural coupons. -/
theorem capsNaturalE_of_capsUse {e : Expr I.datum.signature [] []}
    (h : ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w []),
      e = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c) :
    I.datum.CapsNaturalE I.laws e := by
  obtain ⟨w, t, c, rfl, hc⟩ := h
  exact I.datum.capsNatural_of_capsUse I.laws hc

/-- **(Lemma 15.23) on blocks from the local cap order** (for Lemma 15.23): for a compilation whose
cap systems use natural coupons, the planar family of the code legs with finitely many rays, the scalar assertion at
the root, the snake identities, the standard bends and the pivotal relation of the bends, adjoint expressions with
sources for the coupons of the compiled expressions, the kernel and cap test programs over every cap and a frame of the
first support. -/
theorem blockSupport_of_capRuleL {q : ℕ} (CL : RecordCodeLegs I.datum I.laws q)
    (finite : (projectiveRay (I.L.toMatrixValuePresentation q).K ''
      (planarFamily I.datum I.laws CL).functions (q * q)).Finite)
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    (hs : I.datum.Snake) (hb : I.datum.StandardBends) (hpiv : I.datum.PivotalBends')
    {A : I.datum.TermAdjoints I.laws} (S : AdjSources A I.code I.hr)
    (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hgood : ∀ x, A.Good (C.expr x))
    (caps : ∃ (E : Type) (ebits : BitEncoding E)
        (start : Program (OddContext D period I.ι) (RecordFrameCode q) (oddContextBits D period I.ι)
          (recordFrameCodeBits q))
        (stepList : Program (OddContext D period I.ι) (List E) (oddContextBits D period I.ι)
          (listBitEncoding ebits))
        (same : Program (E × (List (Fin q) × List (Fin q))) Bool
          (prodBitEncoding ebits (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding)
        (keep : Program (E × List (Fin q)) Bool (prodBitEncoding ebits (wordBits q)) boolBitEncoding)
        (_ : Fin q),
        (∀ x, (stepList.run x).length = I.datum.capSteps (C.expr x)) ∧
        (∀ x j (h : j < (stepList.run x).length) a b,
          capSupport (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
            (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).pass j a →
          capSupport (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
            (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).pass j b →
            (same.run ((stepList.run x)[j], (List.ofFn a, List.ofFn b)) = true ↔
              (I.datum.capMLoc I.code I.hr CL (C.expr x) j a *
                I.datum.capMLoc I.code I.hr CL (C.expr x) j b).trace ≠ 0)) ∧
        (∀ x j (h : j < (stepList.run x).length) a,
          capSupport (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
            (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).pass j a →
            (keep.run ((stepList.run x)[j], List.ofFn a) = true ↔
              (I.datum.capMLoc I.code I.hr CL (C.expr x) j a *
                I.datum.capGLoc I.code I.hr CL (C.expr x) j).trace ≠ 0)) ∧
        (∀ x, RecordFrameFor
          (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree
          (start.run x))) :
    ∃ witness : Program (OddContext D period I.ι) (List Unit × List (List (Fin q)))
      (oddContextBits D period I.ι) (physicalTypeSearchSourceEncoding q),
      ∀ x, IsSupportWitness I.L (blockRecord (CL.termWidth (C.expr x)) (CL.termBlocks I.code (C.expr x))
        (compiledRecord C.toRecordCompilation I.laws I.code x)) (witness.run x) := by
  obtain ⟨E, ebits, start, stepList, same, keep, fallback, steps, compare, test, first⟩ := caps
  exact supportWitness_blockRecord_of_capRuleL I.laws I.code I.hr CL C (fun x => capsNaturalE_of_capsUse I (hcaps x))
    finite ebits start stepList same keep fallback (fun x => le_of_eq (steps x))
    (fun x j hj => norms_capMLoc A hRS hself S (C.readShape x) (hgood x) (by rw [← steps x]; exact hj))
    (fun x j hj => kernels_capK0Loc I.code I.hr CL hs hb hpiv hRS hself S (C.readShape x) (hgood x)
      (by rw [← steps x]; exact hj))
    compare test first
    (fun x => by
      rw [steps x]
      exact I.datum.capSupport_last I.code I.hr CL hRS hself (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x)))

end SymPlGH.Evaluation.Odd.Record
