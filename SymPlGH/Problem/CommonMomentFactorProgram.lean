module

public import SymPlGH.Problem.CommonMomentFactor
public import SymPlGH.Problem.Degree.DegreeWeightedMomentProgram
public import SymPlGH.Problem.EdgeScaleAlgorithm

/-!
# Exact program for a common GH moment factor

The local scalar profile is supplied as a unary-degree polynomial-time
exact-field program. The checked degree-list and field-product machines
then compute its product over every vertex of a public plane graph.
This is the scalar computation needed by zero-aware moment recovery;
it does not construct the profile from torsion data.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open scoped BigOperators Classical

variable {q : ℕ} (P : Presentation q)

/-- The degree scalar product is the product of the scalar profile over the degree list of the
    mixed code. -/
theorem degreeScalarProduct_eq_mixedDegreeList
    (s : ℕ → P.field.K) (input : PlaneGraphInput) :
    degreeScalarProduct P s input =
      ((PlanarHom.GraphDegreeMachines.degrees
        input.val.toPlanarHomMixedCode).map s).prod := by
  rw [degreeScalarProduct,
    PlanarHom.GraphDegreeMachines.prod_map_degrees]
  apply Finset.prod_congr rfl
  intro v _
  rw [← publicDegree_eq_mixedDegree input.val
    (Classical.choose input.property) v]

/-- A physical exact-field local scalar program yields a physical
program for its product over the official plane-multigraph input. -/
theorem degreeScalarProduct_polytime_of_local
    (s : ℕ → P.field.K)
    (hlocal : FP BitEncoding.unaryNat
      (numberFieldEncoding P.field.planarHomBasis) s) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput (encodeValue P.field)
      (degreeScalarProduct P s)) := by
  let e := numberFieldEncoding P.field.planarHomBasis
  have hsource : FP MixedCode.encoding e
      (fun g => ((PlanarHom.GraphDegreeMachines.degrees g).map s).prod) :=
    (PlanarHom.GraphDegreeMachines.fp_degrees.comp
      (PlanarHom.ListMapMachines.fp_map
        BitEncoding.unaryNat e _ hlocal)).comp
      (PlanarHom.MaterializedFieldListMachines.fp_product
        P.field.planarHomBasis)
  have hview : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      MixedCode.encoding Subtype.val :=
    fp_code_view _ _ _ (fun _ => rfl)
  have hrestricted := hview.comp hsource
  have hinput := PlaneGraphInput.toPlanarHomMixedInput_polytime
  have hfirst :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hinput hrestricted
  have hfinal :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hfirst P.field.planar_hom_answer_writer
  obtain ⟨machine⟩ := hfinal
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  rw [degreeScalarProduct_eq_mixedDegreeList P s input]
  exact machine.outputsFun input

/-- The same physical scalar-product machine, with the public bitized
graph word and the source fixed-basis field word used by reductions. -/
theorem degreeScalarProduct_publicFP_of_local
    (s : ℕ → P.field.K)
    (hlocal : FP BitEncoding.unaryNat
      (numberFieldEncoding P.field.planarHomBasis) s) :
    FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis)
      (degreeScalarProduct P s) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hdecode (degreeScalarProduct_polytime_of_local P s hlocal)
  have hsecond :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hfirst P.field.planar_hom_answer_reader
  obtain ⟨machine⟩ := hsecond
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  have h := machine.outputsFun input
  dsimp only [Function.comp, id] at h
  simpa only [BitEncoding.toFinEncoding] using h

end SymPlGH.GHStatement
