module

public import SymPlGH.Problem.GHPottsRationalPresentation
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import PlanarHom.PositivePottsFoundationClosed

/-!
# Planar Potts source queries in the public GH type

The canvas proof supplies planarity for each coefficient query emitted from
a valid numeric source formula. Parallel replication of such a query is
again a public plane multigraph, and its public rational GH value is the
sample consumed by the coefficient interpolation program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PottsCanvasSourceReduction
open PlanarHom.PottsSourceCoefficientQueries
open PlanarHom.PottsCoefficientPrograms

private theorem source_canvas_compatible : SourceCanvasCompatible :=
  PlanarHom.PottsCanvasEulerJoin.compatible_of_euler
    (fun f hf hne =>
      PlanarHom.ColoringEmitter.Canvas.computedGeometricRows_euler f hf hne)

/-- Every emitted coefficient query has a public plane-multigraph input.
The proof uses the concrete canvas and does not assume planarity of an
arbitrary numeric formula. -/
theorem pottsCanvas_query_planar
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f)
    (p : ℕ × MixedCode)
    (hp : p ∈ queries (data f)) :
    p.2.PlanarValid 1 0 := by
  obtain ⟨k, hk, l, _, rfl⟩ := queries_members (data f) p hp
  exact sample_planar source_canvas_compatible f hf k l hk

/-- The one-label mixed query has exactly the public positive Potts value. -/
theorem rationalPositivePotts_public_value_eq_sampleAnswer
    (q : ℕ) (g : MixedCode) (hg : g.PlanarValid 1 0) :
    value (rationalPositivePottsPresentation q)
        (PlaneGraphInput.ofPlanarHomMixedInput ⟨g, hg⟩) =
      sampleAnswer q g := by
  have hvalid : g.Valid 1 0 := hg.1
  have hv := planarHomMixed_value_eq_public
    (rationalPositivePottsPresentation q) (⟨g, hg⟩)
  rw [sampleAnswer,
    PlanarHom.Complexity.MixedCode.totalEvaluation_valid _ _ _ _ hvalid]
  convert hv.symm using 1 <;> rfl

/-- A parallel sample for the coefficient machine is a public plane
multigraph; no drawing is supplied as an extra oracle resource. -/
noncomputable def pottsPublicParallelQuery
    (g : MixedCode) (hg : g.PlanarValid 1 0) (copies : ℕ) :
    PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomMixedInput
    ⟨g.parallelLabel 0 copies, hg.parallelLabel 0 copies⟩

/-- The value of a public parallel query is the sample answer of the parallel code. -/
theorem pottsPublicParallelQuery_value
    (q : ℕ) (g : MixedCode) (hg : g.PlanarValid 1 0)
    (copies : ℕ) :
    value (rationalPositivePottsPresentation q)
        (pottsPublicParallelQuery g hg copies) =
      sampleAnswer q (g.parallelLabel 0 copies) :=
  rationalPositivePotts_public_value_eq_sampleAnswer
    q _ (hg.parallelLabel 0 copies)

/-- The complete inner interpolation row, obtained only from public
positive Potts GH values on explicitly typed plane multigraphs. -/
noncomputable def pottsPublicCoefficientAnswers
    (q : ℕ) (g : MixedCode) (hg : g.PlanarValid 1 0) : List ℚ :=
  (List.range (g.edges.length + 1)).map fun i =>
    value (rationalPositivePottsPresentation q)
      (pottsPublicParallelQuery g hg (i + 1))

/-- The public coefficient answers are the sample answers of the source queries. -/
theorem pottsPublicCoefficientAnswers_eq_source
    (q : ℕ) (g : MixedCode) (hg : g.PlanarValid 1 0) :
    pottsPublicCoefficientAnswers q g hg =
      (PlanarHom.PottsCoefficientPrograms.queries g).map (sampleAnswer q) := by
  simp only [pottsPublicCoefficientAnswers,
    PlanarHom.PottsCoefficientPrograms.queries,
    PlanarHom.GraphInterpolationQueries.queries,
    List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  exact pottsPublicParallelQuery_value q g hg (i + 1)

/-- The source centered coefficient can be recovered from one finite
batch of public GH values. The batch uses only parallel replications of
the supplied planar graph. -/
theorem pottsCoefficient_recovery_from_publicGH
    (q : ℕ) (hq : 0 < q) (d : ℕ)
    (g : MixedCode) (hg : g.PlanarValid 1 0) :
    recover q ((prepare (d, g)).1,
      pottsPublicCoefficientAnswers q g hg) =
      coefficientValue q (d, g) := by
  rw [pottsPublicCoefficientAnswers_eq_source]
  exact coefficient_recovery q hq d g hg.1

/-- Coefficients requested by the outer canvas interpolation, each
recovered from its own list of public positive Potts GH values. -/
noncomputable def pottsCanvasPublicAnswers
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    List ℚ :=
  ((queries (data f)).attach).map fun p =>
    recover q ((prepare p.val).1,
      pottsPublicCoefficientAnswers q p.val.2
        (pottsCanvas_query_planar f hf p.val p.property))

/-- The canvas answers are the coefficient values of the source queries. -/
theorem pottsCanvasPublicAnswers_eq_source
    (q : ℕ) (hq : 0 < q)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    pottsCanvasPublicAnswers q f hf =
      (queries (data f)).map (coefficientValue q) := by
  unfold pottsCanvasPublicAnswers
  calc
    _ = ((queries (data f)).attach).map
        (fun p => coefficientValue q p.val) := by
          apply List.map_congr_left
          intro p _
          exact pottsCoefficient_recovery_from_publicGH
            q hq p.val.1 p.val.2 _
    _ = (queries (data f)).map (coefficientValue q) := by
      change List.map (coefficientValue q ∘ Subtype.val)
          (queries (data f)).attach = _
      rw [← List.map_map, List.attach_map_subtype_val]

/-- The published planar Potts source recovery can be read entirely
through public positive Potts GH values, with planarity certified by the
concrete canvas. -/
theorem pottsCanvas_public_recover_correct
    (q : ℕ) (hq : 3 ≤ q)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    PlanarHom.PottsCanvasRecovery.recover q
      (f, pottsCanvasPublicAnswers q f hf) =
      PlanarHom.CountingPositiveOneInThree.count f := by
  rw [pottsCanvasPublicAnswers_eq_source q (by omega) f hf]
  exact recover_correct source_canvas_compatible q hq f hf

end SymPlGH.GHStatement
