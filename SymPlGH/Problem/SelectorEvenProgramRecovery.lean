module

public import SymPlGH.Problem.SelectorEvenAlgorithm
public import SymPlGH.Reduction.ExactProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.OfPolytime
public import PlanarHom.LocalProgramBridge

/-!
# One-query reductions between the selector and even-degree GH

On the even-degree promise, the original graph is a valid selector query.
The query compiler writes the same graph word. The recovery program divides
the selector answer by the exact nonzero vertex factor `2 ^ |V|`.

In the reverse direction, a parity test sends an even graph to the even-degree
oracle and routes an odd graph to the empty dummy graph. Recovery multiplies
the oracle answer by `2 ^ |V|` or returns zero, respectively.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The bit encoding of `EvenPlaneInput`. -/
def evenGHBits : PlanarHom.Complexity.BitEncoding EvenPlaneInput :=
  publicInputBits.restrict
    (fun input => GraphCode.EvenDegree input.val
      (Classical.choose input.property))

theorem fp_evenGHIdentity :
    FP evenGHBits publicInputBits
      (Subtype.val : EvenPlaneInput → PlaneGraphInput) := by
  exact FP.transportInput Subtype.val (fun _ => rfl)
    (fp_id publicInputBits)

theorem fp_evenSelectorQuotient {q : ℕ}
    (P : Presentation q) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      evenGHBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun pair : EvenPlaneInput × P.field.K =>
        pair.2 /
          (2 : P.field.K) ^ pair.1.val.val.vertices) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let L := BitEncoding.ofLocal (SymPlGH.prodBitEncoding
    evenGHBits.toFinEncoding F.toFinEncoding)
  have hvertex : FP evenGHBits BitEncoding.unaryNat
      (fun input : EvenPlaneInput => input.val.val.vertices) :=
    (FP.transportInput Subtype.val (fun _ => rfl)
      fp_publicVertexCount).congr (fun _ => rfl)
  have hsource : FP L evenGHBits
      (Prod.fst : EvenPlaneInput × P.field.K → EvenPlaneInput) := by
    exact (FP.ofLocalProgram
      (projectFirst evenGHBits.toFinEncoding F.toFinEncoding)).transportOutput
        (fun _ => rfl)
  have hpower : FP L F
      (fun pair : EvenPlaneInput × P.field.K =>
        (2 : P.field.K) ^ pair.1.val.val.vertices) :=
    (hsource.comp hvertex).comp
      (PlanarHom.FixedPowerMachines.fp_power
        P.field.planarHomBasis 2)
  have hanswer : FP L F
      (Prod.snd : EvenPlaneInput × P.field.K → P.field.K) := by
    exact (FP.ofLocalProgram
      (projectSecond evenGHBits.toFinEncoding F.toFinEncoding)).transportOutput
        (fun _ => rfl)
  exact (hanswer.pair hpower).comp
    (PlanarHom.FixedFieldArithmetic.fp_division
      P.field.planarHomBasis)

/-- Costed single-query reduction from the even-degree promise to the
ordinary selector presentation, under the fixed exact field encoding. -/
def evenToSelectorProgramRecovery {q : ℕ} (P : Presentation q) :
    ProgramRecovery evenGHBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (evenValue P) (value (selectorPresentation P)) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let query := Program.ofPolytime evenGHBits.toFinEncoding
    publicInputBits.toFinEncoding
    (Subtype.val : EvenPlaneInput → PlaneGraphInput)
    fp_evenGHIdentity
  have hrecover : FP
      (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
        evenGHBits.toFinEncoding F.toFinEncoding)) F
      (fun pair : EvenPlaneInput × P.field.K =>
        pair.2 / (2 : P.field.K) ^ pair.1.val.val.vertices) :=
    fp_evenSelectorQuotient P
  let recover := Program.ofPolytime
    (SymPlGH.prodBitEncoding
      evenGHBits.toFinEncoding F.toFinEncoding) F.toFinEncoding
    (fun pair : EvenPlaneInput × P.field.K =>
      pair.2 / (2 : P.field.K) ^ pair.1.val.val.vertices)
    hrecover
  refine {
    transformProgram := query
    recoverProgram := recover
    correct := ?_
  }
  intro input
  letI : CharZero P.field.K :=
    Algebra.charZero_of_charZero ℚ P.field.K
  have hnonzero : (2 : P.field.K) ^ input.val.val.vertices ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  let selected : P.field.K := value (selectorPresentation P) input.val
  have hselected : selected =
      (2 : P.field.K) ^ input.val.val.vertices * evenValue P input :=
    selectorPresentation_value_on_even P input
  have hquotient : selected /
      (2 : P.field.K) ^ input.val.val.vertices = evenValue P input := by
    rw [hselected]
    exact mul_div_cancel_left₀ (evenValue P input) hnonzero
  exact hquotient

theorem fp_selectorEvenRecovery {q : ℕ}
    (P : Presentation q) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding))
      (numberFieldEncoding P.field.planarHomBasis)
      (fun pair : PlaneGraphInput × P.field.K =>
        if GraphCode.evenDegreeTest pair.1.val = true then
          (2 : P.field.K) ^ pair.1.val.vertices * pair.2
        else 0) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let L := BitEncoding.ofLocal (SymPlGH.prodBitEncoding
    publicInputBits.toFinEncoding F.toFinEncoding)
  have hsource : FP L publicInputBits
      (Prod.fst : PlaneGraphInput × P.field.K → PlaneGraphInput) := by
    exact (FP.ofLocalProgram
      (projectFirst publicInputBits.toFinEncoding F.toFinEncoding)).transportOutput
        (fun _ => rfl)
  have hanswer : FP L F
      (Prod.snd : PlaneGraphInput × P.field.K → P.field.K) := by
    exact (FP.ofLocalProgram
      (projectSecond publicInputBits.toFinEncoding F.toFinEncoding)).transportOutput
        (fun _ => rfl)
  have htest : FP L BitEncoding.bool
      (fun pair : PlaneGraphInput × P.field.K =>
        decide (GraphCode.evenDegreeTest pair.1.val = true)) :=
    (hsource.comp fp_evenDegreeTest).congr (fun pair => by
      cases h : GraphCode.evenDegreeTest pair.1.val <;> simp [h])
  have hpower : FP L F
      (fun pair : PlaneGraphInput × P.field.K =>
        (2 : P.field.K) ^ pair.1.val.vertices) :=
    ((hsource.comp fp_publicVertexCount).comp
      (PlanarHom.FixedPowerMachines.fp_power
        P.field.planarHomBasis 2)).congr (fun _ => rfl)
  have hscaled : FP L F
      (fun pair : PlaneGraphInput × P.field.K =>
        (2 : P.field.K) ^ pair.1.val.vertices * pair.2) :=
    (hpower.pair hanswer).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication
        P.field.planarHomBasis)
  have hzero : FP L F
      (fun _ : PlaneGraphInput × P.field.K => (0 : P.field.K)) :=
    fp_const L F 0
  exact htest.ite hscaled hzero

/-- Costed selector-to-even reduction. The odd branch ignores its dummy
answer and returns the selector's exact zero value. -/
def selectorToEvenProgramRecovery {q : ℕ} (P : Presentation q) :
    ProgramRecovery publicInputBits.toFinEncoding
      evenGHBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (selectorPresentation P)) (evenValue P) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let query := Program.ofPolytime publicInputBits.toFinEncoding
    evenGHBits.toFinEncoding routedEvenInput fp_routedEvenInput
  let recover := Program.ofPolytime
    (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding F.toFinEncoding) F.toFinEncoding
    (fun pair : PlaneGraphInput × P.field.K =>
      if GraphCode.evenDegreeTest pair.1.val = true then
        (2 : P.field.K) ^ pair.1.val.vertices * pair.2 else 0)
    (fp_selectorEvenRecovery P)
  refine {
    transformProgram := query
    recoverProgram := recover
    correct := ?_
  }
  intro input
  exact (selector_value_eq_routedEvenInput P input).symm

/-- The two exact one-query reductions with their standard bit programs,
ready for finite-query composition. -/
def evenToSelectorStructuredFiniteQuery {q : ℕ} (P : Presentation q) :
    StructuredFiniteQuery evenGHBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (evenValue P) (value (selectorPresentation P)) :=
  (evenToSelectorProgramRecovery P).toStructuredFiniteQuery 0

/-- The one-query structured finite reduction from the selector problem to even-degree GH. -/
def selectorToEvenStructuredFiniteQuery {q : ℕ} (P : Presentation q) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      evenGHBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (selectorPresentation P)) (evenValue P) :=
  (selectorToEvenProgramRecovery P).toStructuredFiniteQuery 0

end SymPlGH.GHStatement
