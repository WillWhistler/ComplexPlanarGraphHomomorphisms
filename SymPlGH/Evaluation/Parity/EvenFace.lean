module

public import SymPlGH.Evaluation.Parity.EvenTwin
public import SymPlGH.Problem.Projecting.ProjectingMomentFiniteFrame
public import SymPlGH.Problem.Reverse.ReverseFaceAdaptiveQuery
public import SymPlGH.Evaluation.Parity.EvenPad

/-!
# The checkerboard construction on inputs with one moment per vertex

Section 16: the Eulerian
quotient problem with the moment `W(deg v)` at each vertex is evaluated
by one query to the fielded regular block `Λ` with the same moments on
the left shore (the paid face writer `reverse_face_moment_payment`).

The writer keeps the marks of every old vertex and puts none on the new
ones, so when every source vertex carries one moment, every left vertex
of the query carries at most one (`SingleMark`). The conjugate bundle of
the face writer comes from the torsion of the ratios of `Λ`, which
follows from the scalar power of the core (the order test,
`core_pow_scalar_of_frt` with `regular_pow_const`).

* `EvenField.momentBlock`: the fielded block `Λ` with left fields
  `W(2s)`, `s < p`, and no right fields.
* `EvenField.momentBlock_ratios`: the entries of `Λ` have torsion ratios.
* `EvenField.evenMoments_fp_of_singleMark`: an evaluator of the fielded
  block on inputs with at most one left mark per vertex evaluates the
  Eulerian moment problem on the inputs printed by the degree writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.ConjugateInterpolation SymPlGH.TwoSorted
open PlanarHom.Complexity SymPlGH.FiniteType
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact SymPlGH.Bridge
open scoped Matrix BigOperators

/-- A list with first coordinates `0, …, n-1` has at most one entry
with a given first coordinate. -/
theorem ofFn_filter_fst_length_le_one {n : ℕ} (f : Fin n → ℕ) (v : ℕ) :
    ((List.ofFn fun i : Fin n => ((i : ℕ), f i)).filter (fun e => decide (e.1 = v))).length ≤ 1 := by
  set l := List.ofFn fun i : Fin n => ((i : ℕ), f i)
  have hnd : (l.map Prod.fst).Nodup := by
    simp only [l, List.map_ofFn]
    exact List.nodup_ofFn_ofInjective Fin.val_injective
  have hsub : ((l.filter fun e => decide (e.1 = v)).map Prod.fst).Sublist (l.map Prod.fst) :=
    (List.filter_sublist).map _
  have hnd2 := hnd.sublist hsub
  have hall : ∀ a ∈ (l.filter fun e => decide (e.1 = v)).map Prod.fst, a = v := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    simpa using (List.mem_filter.mp he).2
  rw [← List.length_map (f := Prod.fst), ← List.count_eq_length.mpr (fun b hb => (hall b hb).symm)]
  exact List.nodup_iff_count_le_one.mp hnd2 v

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {F : ExactFieldPresentation}
  {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}

namespace EvenField

variable (X : EvenField P L F Λ) (hdiag : ∀ a, L.core a a = 1)

/-- The fielded regular block of Section 16 with the even moments `W(2s)`,
`s < p`, as left fields (`projectingTwinMomentBlock`). -/
abbrev momentBlock : SymPlGH.TwoSorted.Presentation L.order L.order :=
  projectingTwinMomentBlock (X.twinDatum hdiag) X.block (momentPeriod L)

/-- The degree writer: the moment `W(deg v)` at every vertex. -/
abbrev degreeWriter (x : SymPlGH.GHStatement.EvenPlaneInput) :
    SymPlGH.ConjugateInterpolation.EvenPlaneInput (X.momentBlock hdiag).leftFields.length :=
  projectingTwinEvenMomentInput (X.twinDatum hdiag) X.block (momentPeriod_pos L) x

/-- The degree writer produces unary fields. -/
theorem degreeWriter_unaries (x : SymPlGH.GHStatement.EvenPlaneInput) :
    ∃ f : Fin (X.degreeWriter hdiag x).val.vertices → ℕ,
      (X.degreeWriter hdiag x).val.unaries = List.ofFn fun i => ((i : ℕ), f i) :=
  ⟨_, rfl⟩

variable (h2 : 2 ≤ L.order) (frt : OrdinaryFRT (Matrix.of P.interaction.table))
  (G : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G)

include h2 frt hΛ hGu tri in
/-- **The ratios of `Λ` are roots of unity** (the order test of Section 16). -/
theorem momentBlock_ratios :
    SymPlGH.HasTorsionRatios (fun a : Fin L.order × Fin L.order => (X.momentBlock hdiag).block a.1 a.2) := by
  obtain ⟨p, hp, μ, hμ⟩ := core_pow_scalar_of_frt hdiag frt
  set PH := projectingHalfOfLift L hdiag h2 frt
  have hconst (c r : Fin L.order) : star (Λ c r) ^ p = (PH.scale⁻¹) ^ p * star μ := by
    rw [hΛ, Matrix.smul_apply, smul_eq_mul]
    exact regular_pow_const PH G hGu tri hμ c r
  intro i j hi hj
  have hj' : Λ j.1 j.2 ≠ 0 := by
    rw [← X.readBlock j.1 j.2]; exact (map_ne_zero _).mpr hj
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, ?_⟩
  change (X.block i.1 i.2 / X.block j.1 j.2) ^ p = (1 : X.E.K)
  apply X.E.complexEmbedding.injective
  rw [map_pow, map_div₀, X.readBlock, X.readBlock, map_one]
  have hs : star (Λ j.1 j.2) ^ p ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr hj')
  have e : star ((Λ i.1 i.2 / Λ j.1 j.2) ^ p) = 1 := by
    rw [star_pow, star_div₀, div_pow, hconst, ← hconst j.1 j.2, div_self hs]
  simpa using congrArg star e

/-- The complex image of the quotient table of the twin datum is the projecting half. -/
theorem read_half :
    Matrix.map ((X.twinDatum hdiag).quotient.table : Matrix (Fin L.order) (Fin L.order) X.unscaled.field.K)
      X.unscaled.field.complexEmbedding = (projectingHalfOfLift L hdiag h2 frt).H := by
  ext a b
  exact X.readCore a b

include hΛ in
/-- The complex image of the moment block is the scaled projecting half. -/
theorem read_block_scale :
    Matrix.map (X.momentBlock hdiag).block (X.momentBlock hdiag).field.complexEmbedding =
      (projectingHalfOfLift L hdiag h2 frt).scale • G := by
  ext a b
  change X.E.complexEmbedding (X.block a b) = ((Real.sqrt L.order : ℂ) • G) a b
  rw [← hΛ]
  exact X.readBlock a b

/-- The degree writer as a program. -/
def degreeWriterProgram :
    Program SymPlGH.GHStatement.EvenPlaneInput
      (SymPlGH.ConjugateInterpolation.EvenPlaneInput (X.momentBlock hdiag).leftFields.length)
      evenGHBits.toFinEncoding (evenPlaneBits (X.momentBlock hdiag).leftFields.length) :=
  (projectingTwinEvenMomentInput_fp (X.twinDatum hdiag) X.block (momentPeriod_pos L)).toLocalProgram
    _ (fun _ => rfl)

/-- The degree writer program computes the degree-written input. -/
theorem degreeWriterProgram_run (x : SymPlGH.GHStatement.EvenPlaneInput) :
    (X.degreeWriterProgram hdiag).run x = X.degreeWriter hdiag x := rfl

/-- The query of the moment block has a single mark at every vertex. -/
theorem query_singleMark (period : ℕ) (x : SymPlGH.GHStatement.EvenPlaneInput) :
    SingleMark (X.momentBlock hdiag)
      ((reverseFaceMomentQueryProgram (X.momentBlock hdiag) period false).run (X.degreeWriter hdiag x)) := by
  intro v
  have rows := (reverseFaceMomentQueryProgram_rows (X.momentBlock hdiag) period false
    (X.degreeWriter hdiag x)).1 v
  rw [← List.length_map (f := Fin.val), rows, reverseFaceMomentLabels, List.length_map]
  obtain ⟨f, hf⟩ := X.degreeWriter_unaries hdiag x
  rw [hf]
  exact ofFn_filter_fst_length_le_one f v.val

variable (period : ℕ) (factor : (X.momentBlock hdiag).field.Kˣ)
  (bundle : Matrix.map (X.momentBlock hdiag).block X.conj = (factor : (X.momentBlock hdiag).field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature (X.momentBlock hdiag).block (fun _ => 1))

/-- The face query on the degree writer's inputs, into single-mark inputs. -/
def faceQueryProgram :
    Program SymPlGH.GHStatement.EvenPlaneInput (SingleMarkInput (X.momentBlock hdiag))
      evenGHBits.toFinEncoding (singleMarkBits (X.momentBlock hdiag)) :=
  ((reverseFaceMomentQueryProgram (X.momentBlock hdiag) period false).comp
    (X.degreeWriterProgram hdiag)).certifyOutput (fun x => by
      change SingleMark _ ((reverseFaceMomentQueryProgram (X.momentBlock hdiag) period false).run
        ((X.degreeWriterProgram hdiag).run x))
      rw [X.degreeWriterProgram_run]
      exact X.query_singleMark hdiag period x)

include hΛ hGu tri bundle in
/-- **The paid face reduction on single-mark inputs** (Section 16, the
reverse construction), as a one-query program recovery. -/
def faceRecovery :
    ProgramRecovery evenGHBits.toFinEncoding (singleMarkBits (X.momentBlock hdiag))
      (valueBitEncoding X.unscaled.field.toValueCodecPresentation)
      (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding
      (fun x => evenPlainValue (X.twinDatum hdiag).quotient.table
        (X.momentBlock hdiag).leftFields.get (fun _ => 1) (X.degreeWriter hdiag x))
      (fun y => fieldedValue (X.momentBlock hdiag) y.val) :=
  reverseFaceRecoveryOfPayment (X.momentBlock hdiag) (projectingHalfOfLift L hdiag h2 frt) X.conj
    (X.momentBlock hdiag).field.complexEmbedding factor
    ((reverseFaceMomentEmitter false).comp (X.degreeWriterProgram hdiag))
    (X.faceQueryProgram hdiag period) (fun x =>
      reverse_face_moment_payment (X.momentBlock hdiag) (X.twinDatum hdiag).quotient.table
        X.conj (projectingHalfOfLift L hdiag h2 frt) G (X.momentBlock hdiag).field.complexEmbedding
        X.readConj (read_half X hdiag h2 frt) tri hGu (read_block_scale X hdiag h2 frt G hΛ) period factor
        bundle false ((X.degreeWriterProgram hdiag).run x) ⟨0, by omega⟩)

include h2 frt hΛ hGu tri bundle in
/-- **Evaluation of the moment problem from the single-mark block.** -/
theorem evenMoments_fp_of_singleMark
    (target : FP (BitEncoding.ofLocal (singleMarkBits (X.momentBlock hdiag)))
      (BitEncoding.ofLocal (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding)
      (fun y : SingleMarkInput (X.momentBlock hdiag) => fieldedValue (X.momentBlock hdiag) y.val)) :
    FP evenGHBits (numberFieldEncoding X.unscaled.field.planarHomBasis)
      (fun x => evenPlainValue (X.twinDatum hdiag).quotient.table
        (X.momentBlock hdiag).leftFields.get (fun _ => 1) (X.degreeWriter hdiag x)) := by
  let R := ((X.faceRecovery hdiag h2 frt G hΛ hGu tri period factor bundle).toStructuredFiniteQuery 0).recodeValues
    (SymPlGH.GHStatement.ghPublicAnswerReader X.unscaled.field) (Program.identity _)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run X.unscaled.field) (fun _ => rfl)
  exact R.fp_of_targetFP target

end EvenField

end SymPlGH.Evaluation.Parity
