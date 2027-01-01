module

public import SymPlGH.Problem.Potts.PottsCanvasPublicQueries
public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import SymPlGH.Problem.Planar.PlanarHomUnderlyingMachine
public import SymPlGH.Problem.Public.PublicBitPromise
public import PlanarHom.ListMapMachines
public import PlanarHom.ListFlattenMachines

/-!
# Costed Potts canvas query list

The two interpolation stages materialize a finite list of ordinary graph
codes. The machine in this file prints the corresponding public graph
words. The raw operation is total on formula codes; the canvas theorem
supplies the planar subtype for valid formulas.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PottsCanvasSourceReduction
open PlanarHom.PottsSourceCoefficientQueries

def rawInnerQueries (p : ℕ × MixedCode) :
    List PlanarCounting.Statement.GraphCode :=
  (PlanarHom.PottsCoefficientPrograms.queries p.2).map
    (fun g => GraphCode.ofPlanarHomCode g.underlying)

/-- Printing every parallel graph of one coefficient interpolation row
is polynomial time on every raw coefficient input. -/
private theorem fp_rawInnerQueries :
    FP PlanarHom.PottsCoefficientPrograms.inputEncoding
      (BitEncoding.ofLocal publicGraphBits).list rawInnerQueries := by
  have hqueries :
      FP PlanarHom.PottsCoefficientPrograms.inputEncoding
        MixedCode.encoding.list
        (fun p => PlanarHom.PottsCoefficientPrograms.queries p.2) := by
    have h := PlanarHom.PottsCoefficientPrograms.fp_prepare
    exact h.comp (fp_snd _ _)
  have hgraph : FP MixedCode.encoding
      (BitEncoding.ofLocal publicGraphBits)
      (fun g => GraphCode.ofPlanarHomCode g.underlying) :=
    (MixedCode.fp_underlying).comp
      planarHomGraph_to_publicBitized_polytime
  exact hqueries.comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ hgraph)

/-- All graph words requested by the outer canvas and inner coefficient
interpolations, in row-major order. -/
def rawCanvasQueries
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula) :
    List PlanarCounting.Statement.GraphCode :=
  ((queries (data f)).map rawInnerQueries).flatten

/-- The raw canvas queries are polynomial-time computable. -/
theorem fp_rawCanvasQueries :
    FP PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
      (BitEncoding.ofLocal publicGraphBits).list
      rawCanvasQueries := by
  have houter : FP
      PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
      PlanarHom.PottsCoefficientPrograms.inputEncoding.list
      (fun f => queries (data f)) := by
    have h := PlanarHom.PottsCanvasSourceReduction.fp_prepare
    exact h.comp (fp_snd _ _)
  have hrows := houter.comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ fp_rawInnerQueries)
  have hflat := hrows.comp
    (PlanarHom.ListFlattenMachines.fp_flatten
      (BitEncoding.ofLocal publicGraphBits))
  exact hflat.congr (fun _ => rfl)

/-- Each source coefficient query contributes one row of positive Potts
parallel queries, with planarity proved at every entry. -/
noncomputable def publicCanvasRows
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    List (List PlaneGraphInput) :=
  ((queries (data f)).attach).map fun p =>
    (List.range (p.val.2.edges.length + 1)).map fun i =>
      pottsPublicParallelQuery p.val.2
        (pottsCanvas_query_planar f hf p.val p.property) (i + 1)

/-- The same batch, flattened in source row-major order. -/
noncomputable def publicCanvasQueries
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    List PlaneGraphInput :=
  (publicCanvasRows f hf).flatten

/-- The public canvas queries are, as raw codes, the raw canvas queries. -/
theorem publicCanvasQueries_raw
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    (publicCanvasQueries f hf).map Subtype.val = rawCanvasQueries f := by
  unfold publicCanvasQueries publicCanvasRows rawCanvasQueries
  rw [List.map_flatten]
  calc
    _ = (((queries (data f)).attach).map
        (fun p => rawInnerQueries p.val)).flatten := by
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp [rawInnerQueries, PlanarHom.PottsCoefficientPrograms.queries,
        PlanarHom.GraphInterpolationQueries.queries,
        pottsPublicParallelQuery,
        PlaneGraphInput.ofPlanarHomMixedInput,
        PlaneGraphInput.ofPlanarHomPlanarValid,
        List.map_map, Function.comp_def]
    _ = ((queries (data f)).map rawInnerQueries).flatten := by
      congr 1
      change List.map (rawInnerQueries ∘ Subtype.val)
          (queries (data f)).attach = _
      rw [← List.map_map, List.attach_map_subtype_val]

/-- Each public query row has the exact source parallel-answer order. -/
theorem publicCanvasRows_answers
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    (publicCanvasRows f hf).map
        (List.map (value (rationalPositivePottsPresentation q))) =
      ((queries (data f)).attach).map (fun p =>
        pottsPublicCoefficientAnswers q p.val.2
          (pottsCanvas_query_planar f hf p.val p.property)) := by
  unfold publicCanvasRows
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [pottsPublicCoefficientAnswers, List.map_map,
    Function.comp_def]
  apply List.map_congr_left
  intro i _
  apply congrArg (value (rationalPositivePottsPresentation q))
  apply Subtype.ext
  rfl

/-- The complete public query list is printed in polynomial time from a
valid numeric source formula. The machine runs on the ordinary formula
word; the planarity proofs add no symbols and no runtime operation. -/
theorem fp_publicCanvasQueries :
    FP (PlanarHom.ParsimoniousNorOneInThree.formulaEncoding.restrict
          PlanarHom.ParsimoniousNorOneInThree.NumericValid)
      publicInputBits.list
      (fun f => publicCanvasQueries f.val f.property) := by
  have hraw : FP
      (PlanarHom.ParsimoniousNorOneInThree.formulaEncoding.restrict
        PlanarHom.ParsimoniousNorOneInThree.NumericValid)
      (BitEncoding.ofLocal publicGraphBits).list
      (fun f => rawCanvasQueries f.val) :=
    (fp_rawCanvasQueries).transportInput Subtype.val (fun _ => rfl)
  apply hraw.transportOutput
  intro f
  rw [← publicCanvasQueries_raw f.val f.property]
  simp only [BitEncoding.list, List.length_map, List.map_map,
    Function.comp_def]
  congr 1

end SymPlGH.GHStatement
