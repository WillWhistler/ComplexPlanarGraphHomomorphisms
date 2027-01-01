module

public import SymPlGH.Evaluation.Odd.Record.CompileFinal
public import SymPlGH.Evaluation.Odd.Record.Obligations

/-!
# The record compilation of the odd inputs

Lemma 15.18 (first paragraph of the proof: the expanded diagram of a
connected input has the normalized value `q^{-n_E/2} Z(G)`), Lemma 15.7.

`recordCompilationOfPlaneTree`: from the coupons of the expanded diagram with their laws (on
letters typed by degrees, read by their charges modulo the period) and a plane tree program for the inputs, the record
compilation (`RecordCompilation`) whose expression
of an input is `compiledExpr` along the printed plane tree code; every such expression has the
shape of Lemma 15.23 (`recordShape_compiledExpr`). The colours are nonempty on every input
(`neZero_of_oddContext`: a vertex exists and its mark state is a nonzero function of its colour).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Geometry

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- The colours are nonempty on every input of the record. -/
theorem neZero_of_oddContext {ι : D.presentation.field.K →ₐ[ℚ] L.K}
    (x : OddContext D period ι) : NeZero q := by
  refine ⟨fun hq => ?_⟩
  subst hq
  have hedge : 0 < x.val.val.val.val.graph.val.edges.length := x.val.val.property
  obtain ⟨hvalid, -⟩ := x.val.val.val.val.graph.property
  have hv := (hvalid ⟨0, hedge⟩).1
  apply (residueNonzeroConnectedInput_states _ x).1 ⟨_, hv⟩
  funext y
  exact y.elim0

/-- **The record compilation from the expanded diagram along a plane tree program.** -/
def recordCompilationOfPlaneTree [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    RecordCompilation (period := period) ι R root where
  expr x := T.compiledExpr x.val.val.val.val (C.program.run x)
  value_eq x := by
    have := neZero_of_oddContext x
    rw [T.value_compiledExpr x.val.val.val.val TL x.val.val.val.property (C.program.run x)
      (C.correct x), ← mul_assoc]
    change _ = root ^ edgeCount x * T.invRoot ^ edgeCount x * _
    rw [← mul_pow, mul_comm root, TL.invRoot_mul, one_pow, one_mul]
    rfl

end SymPlGH.Evaluation.Odd.Record
