module

public import SymPlGH.Problem.Degree.DegreeWeightFinitePalette
public import PlanarHom.ListIndexMachines
public import PlanarHom.ListReverseMachines

/-!
# A public writer for a finite degree-weight palette

The degree-to-label map is an explicit polynomial-time resource. The
writer counts both incidences of every loop, restores public vertex
order, and prints one unary label at each vertex. It retains the
original edge word and its planar embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open scoped Classical

variable {q labels : ℕ} {P : Presentation q}
  {weight : Fin q → ℕ → P.field.K}
  (D : FiniteDegreeWeightPalette P weight labels)

/-- The vertex occurrences with their degrees. -/
def FiniteDegreeWeightPalette.vertexOccurrences
    (input : PlaneGraphInput) : List (ℕ × ℕ) :=
  (((PlanarHom.GraphDegreeMachines.degrees
      input.val.toPlanarHomMixedCode).reverse.map
        (fun degree => (D.label degree).val)).zipIdx).map
    (fun entry => (entry.2, entry.1))

/-- The computed occurrence list uses the original public vertex
numbers, including vertices with no incident edges. -/
theorem FiniteDegreeWeightPalette.vertexOccurrences_eq
    (input : PlaneGraphInput) :
    D.vertexOccurrences input = (D.mixedCode input).unaries := by
  classical
  have hdegrees :
      (PlanarHom.GraphDegreeMachines.degrees
        input.val.toPlanarHomMixedCode).reverse =
      List.ofFn (fun vertex : Fin input.val.vertices =>
        (input.val.toGraph
          (Classical.choose input.property)).degree vertex) := by
    simp only [PlanarHom.GraphDegreeMachines.degrees,
      List.map_reverse, List.reverse_reverse]
    apply List.ext_getElem
    · simp [GraphCode.toPlanarHomMixedCode]
    · intro index hleft hright
      simp only [List.getElem_map, List.getElem_range,
        List.getElem_ofFn]
      exact (publicDegree_eq_mixedDegree input.val
        (Classical.choose input.property)
        ⟨index, by simpa using hright⟩).symm
  simp only [FiniteDegreeWeightPalette.vertexOccurrences, hdegrees,
    List.map_ofFn]
  have hzip {A : Type} {n : ℕ} (f : Fin n → A) :
      (List.ofFn f).zipIdx = List.ofFn (fun i => (f i, i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [hzip]
  simp [FiniteDegreeWeightPalette.mixedCode, List.map_ofFn,
    Function.comp_def]

/-- A physical standard-TM2 program writes the fixed mixed-language
instance once degree labels can be selected in polynomial time. -/
theorem FiniteDegreeWeightPalette.mixedCode_publicFP
    (hlabel : FP BitEncoding.unaryNat BitEncoding.nat
      (fun degree => (D.label degree).val)) :
    FP publicInputBits MixedCode.encoding D.mixedCode := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hinput : FP publicInputBits
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      PlaneGraphInput.toPlanarHomMixedInput :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  have hview : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      MixedCode.encoding Subtype.val :=
    fp_code_view _ _ _ (fun _ => rfl)
  let graph := hinput.comp hview
  let degrees := graph.comp PlanarHom.GraphDegreeMachines.fp_degrees
  let ascending := degrees.comp
    (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.unaryNat)
  let labelsFP := ascending.comp
    (PlanarHom.ListMapMachines.fp_map
      BitEncoding.unaryNat BitEncoding.nat _ hlabel)
  let indexed := labelsFP.comp
    (PlanarHom.ListIndexMachines.fp_zipIdx BitEncoding.nat)
  let swapped : FP (BitEncoding.nat.prod BitEncoding.nat)
      (BitEncoding.nat.prod BitEncoding.nat)
      (fun p : ℕ × ℕ => (p.2, p.1)) :=
    (fp_snd BitEncoding.nat BitEncoding.nat).pair
      (fp_fst BitEncoding.nat BitEncoding.nat)
  let unaries := indexed.comp
    (PlanarHom.ListMapMachines.fp_map
      (BitEncoding.nat.prod BitEncoding.nat)
      (BitEncoding.nat.prod BitEncoding.nat) _ swapped)
  let vertices := graph.comp MixedCode.fp_vertices
  let edges := graph.comp MixedCode.fp_edges
  have hcode : FP publicInputBits MixedCode.encoding
      (fun input : PlaneGraphInput =>
        { input.val.toPlanarHomMixedCode with
          unaries := D.vertexOccurrences input }) := by
    exact (vertices.pair (edges.pair unaries)).transportOutput
      (by intro input; rfl)
  exact hcode.congr (fun input => by
    simp only [D.vertexOccurrences_eq input]
    rfl)

end SymPlGH.GHStatement
