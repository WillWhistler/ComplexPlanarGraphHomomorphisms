module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalRule
public import SymPlGH.Evaluation.Odd.Record.Cap.CapRuleSurvive
public import SymPlGH.Evaluation.Odd.Record.MaskedRoot
public import SymPlGH.Evaluation.Odd.Record.Assembly
public import SymPlGH.Evaluation.Odd.Record.ReadShape

/-!
# The support witness of the block record from the local cap order

See Lemmas 15.23 and 12.1. The local
cap order (`capRuleL`) satisfies the cap rule in the family of the code legs when at every arc the squared norm
before the cap and the kernel are members of the family with zero adjoined. The survivors of an arc are the
support before the next arc, and after the last arc the support of the block record, which is the masked record
of the record expression with the empty mask (`blockRecord_mem_withZero`), a member by `MaskedRoot`
(`supportWitness_blockRecord_of_capRuleL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) {CL : RecordCodeLegs R laws q}

/-- **The masked record with the empty mask is the block record of the record.** -/
theorem maskedLegRecord_false (D : Expr R.signature [] []) :
    R.maskedLegRecord laws code CL D (fun _ => false) =
      blockRecord (CL.termWidth D) (CL.termBlocks code D) (Expr.tupleRecord code (R.recordOf laws D)) := by
  unfold maskedLegRecord
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- **The block record of a closed expression lies in the scaled family with zero adjoined** when the masked
records do. -/
theorem blockRecord_mem_withZero {family : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    (masked : R.MaskedRecordsInFamily laws code CL family) (D : Expr R.signature [] []) :
    blockRecord (CL.termWidth D) (CL.termBlocks code D) (Expr.tupleRecord code (R.recordOf laws D)) ∈
      family.withZero.scaled.functions (R.legArity laws CL D) := by
  rw [← maskedLegRecord_false code D]
  exact ClosedRecordFamily.mem_withZero_scaled family
    (masked D (fun _ => false) (fun i h => absurd h Bool.false_ne_true))

end RecordDatum

open RecordDatum

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- **(Lemma 15.23) on blocks of code legs from the local cap order**: the block record of every compiled record
whose cap coupons are natural has a support witness, given the finitely many rays of the family of the code legs,
at every arc the squared norm before the cap and the kernel as members of that family with zero adjoined, the
kernel and cap test programs on legs, a frame of the tree support, and the support after the last arc. -/
theorem supportWitness_blockRecord_of_capRuleL {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L}
    {root : L.K} (laws : R.Laws) {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    (CL : RecordCodeLegs R laws q)
    (C : ReadRecordCompilationProgram (period := period) ι R root)
    (hnat : ∀ x, R.CapsNaturalE laws (C.expr x))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (planarFamily R laws CL).functions (q * q)).Finite)
    {E : Type} (ebits : BitEncoding E)
    (start : Program (OddContext D period ι) (RecordFrameCode q) (oddContextBits D period ι)
      (recordFrameCodeBits q))
    (stepList : Program (OddContext D period ι) (List E) (oddContextBits D period ι)
      (listBitEncoding ebits))
    (same : Program (E × (List (Fin q) × List (Fin q))) Bool
      (prodBitEncoding ebits (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding)
    (keep : Program (E × List (Fin q)) Bool (prodBitEncoding ebits (wordBits q)) boolBitEncoding)
    (fallback : Fin q)
    (steps : ∀ x, (stepList.run x).length ≤ R.capSteps (C.expr x))
    (norms : ∀ x j, j < (stepList.run x).length →
      ∃ f ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL (C.expr x)),
        ∀ t, L.complexEmbedding (f t) = (R.capMLoc code hr CL (C.expr x) j t).trace)
    (kernels : ∀ x j, j < (stepList.run x).length →
      ∃ k ∈ (planarFamily R laws CL).withZero.scaled.functions
          (R.legArity laws CL (C.expr x) + R.legArity laws CL (C.expr x)),
        ∀ u, L.complexEmbedding (k u) = R.capK0Loc code hr CL (C.expr x) j u)
    (compare : ∀ x j (h : j < (stepList.run x).length) a b,
      capSupport (R.capRuleL code hr CL (C.readShape x) (hnat x)).tree
        (R.capRuleL code hr CL (C.readShape x) (hnat x)).pass j a →
      capSupport (R.capRuleL code hr CL (C.readShape x) (hnat x)).tree
        (R.capRuleL code hr CL (C.readShape x) (hnat x)).pass j b →
        (same.run ((stepList.run x)[j], (List.ofFn a, List.ofFn b)) = true ↔
          (R.capMLoc code hr CL (C.expr x) j a * R.capMLoc code hr CL (C.expr x) j b).trace ≠ 0))
    (test : ∀ x j (h : j < (stepList.run x).length) a,
      capSupport (R.capRuleL code hr CL (C.readShape x) (hnat x)).tree
        (R.capRuleL code hr CL (C.readShape x) (hnat x)).pass j a →
        (keep.run ((stepList.run x)[j], List.ofFn a) = true ↔
          (R.capMLoc code hr CL (C.expr x) j a * R.capGLoc code hr CL (C.expr x) j).trace ≠ 0))
    (first : ∀ x, RecordFrameFor (R.capRuleL code hr CL (C.readShape x) (hnat x)).tree (start.run x))
    (last : ∀ x, capSupport (R.capRuleL code hr CL (C.readShape x) (hnat x)).tree
      (R.capRuleL code hr CL (C.readShape x) (hnat x)).pass (stepList.run x).length =
        fun t => blockRecord (CL.termWidth (C.expr x)) (CL.termBlocks code (C.expr x))
          (compiledRecord C.toRecordCompilation laws code x) t ≠ 0) :
    ∃ witness : Program (OddContext D period ι) (List Unit × List (List (Fin q)))
      (oddContextBits D period ι) (physicalTypeSearchSourceEncoding q),
      ∀ x, IsSupportWitness L (blockRecord (CL.termWidth (C.expr x)) (CL.termBlocks code (C.expr x))
        (compiledRecord C.toRecordCompilation laws code x)) (witness.run x) :=
  isSupportWitness_of_capRuleFK (oddContextBits D period ι) (fun x => R.legArity laws CL (C.expr x))
    (fun x => blockRecord (CL.termWidth (C.expr x)) (CL.termBlocks code (C.expr x))
      (compiledRecord C.toRecordCompilation laws code x))
    (fun x => R.capRuleL code hr CL (C.readShape x) (hnat x)) (planarFamily R laws CL).withZero
    (ClosedRecordFamily.finite_withZero _ finite) ebits start stepList same keep fallback steps
    (fun x j hj => ⟨norms x j hj, kernels x j hj⟩)
    (fun x => ⟨_, blockRecord_mem_withZero code (maskedRecordsInFamily_planarFamily R laws CL code hr) (C.expr x),
      fun _ => Iff.rfl⟩)
    compare test first last

end SymPlGH.Evaluation.Odd.Record
