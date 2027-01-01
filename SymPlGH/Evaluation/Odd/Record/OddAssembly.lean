module

public import SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs
public import SymPlGH.Evaluation.Odd.Record.Obligations
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadPrinter
public import SymPlGH.Geometry.PlaneTreeTwoProgram
public import SymPlGH.Geometry.ContourPrograms
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays
public import SymPlGH.Evaluation.Odd.Record.PhaseRecipeP
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyRead
public import SymPlGH.Evaluation.Odd.Record.PhaseLabelEntry
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSupportFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapChi
public import SymPlGH.Evaluation.Odd.Record.LegNumerical
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe

/-!
# The odd cyclic evaluators from Lemmas 15.19, 15.23 and 15.24 on the charged datum

Theorem 15.1 and Lemma 15.19 numerical family, (iii) support, (iv) complete entries, with
Lemma 15.24 for (iv), Lemma 17.24 for (ii), Lemmas 15.18 and 15.23 and Theorem 15.20 for (iii).

The inputs of Theorem 15.1 at every support pair are those of the charged datum (`ChargedSupportInputs`,
`nonempty_chargedSupportInputs`), so the odd cyclic evaluators at roots follow from (ii)–(iv) at those inputs
(`oddCyclicEvaluatorsAtRoots_of_charged`). Each of (ii)–(iv) is reduced to the statements from which it is proved:

* (iv), `entry_of_phaseParts`: for each top label, the verification data of Section 15 read at the member of the
  label; key tables at the tree and cap coupons with the densities of Theorem 15.20; the phase field of Lemma 15.24
  with its actual collection and actual block spinors; a tree encoding with the correctness of Lemma 15.24 (the caps
  give `F(z) = ζ_α(v^*u)`), valid and gated read trees; and the physical phase program of Lemma 15.24 of that label;
  the parts of the top label read from the token input are run
  (`recordReadEntryProgram_of_labelParts`);
* (ii), `numerical_of_frameParts`: a physical frame of the record datum at the palette with its closure, its top
  wiring and finitely many rays of its readings Lemma 17.24;
* (iii), `support_of_capParts`: the cap order of Section 15 with kernels in one family of finitely many rays, the
  kernel and cap tests at complete tuples, a frame of the support of the read tree state and the support after the
  last arc.

`oddCyclicEvaluatorsAtRoots_of_chargedParts` combines the three.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Evaluation.Odd.Phase (PhysPhaseProgram)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

universe u

section Parts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The parts of Lemma 15.24 at given inputs**, for every top label at the verification data, block indices and
phase field of that label. -/
def EntryParts {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {period : ℕ} (I : OddRecordInputs D period) : Prop :=
  ∀ g : I.datum.Perms, ∃ (V : VerificationData I.datum I.laws) (Jx Jcx : V.InputIdxFn)
    (hfit : V.BlocksFitIdx Jx Jcx)
    (L' : ExactFieldPresentation) (ι : I.L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (coeff : Fin V.blockCount → List ℕ → L'.K) (collection : ActualCollection L' V.liveAlphabet conj')
    (spinors : collection.SpinorsActual (V.liveBlockSpinors coeff)),
    ∃ E : TreeEncoding (PhaseRecipe.ofVerificationIdx V Jx Jcx hfit L' ι conj' coeff collection spinors),
      E.CorrectRead ∧ PhaseTreesValidRead E ∧ PhaseTreesGatedRead _ I.code E ∧
        Nonempty (PhysPhaseProgram (F := E.frame) E.T (PhaseRecipe.ofVerificationIdx V Jx Jcx hfit L' ι
          conj' coeff collection spinors).spinors conj' E.reading (E.AdmissibleReadAt g))

end Parts

end SymPlGH.Evaluation.Odd.Record
