module

public import SymPlGH.Problem.EvenInput
public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import PlanarHom.GraphDegreeSemantics
public import PlanarHom.UnaryNatConversionMachine
public import PlanarHom.OccurrenceKasteleynPivotMachines

/-!
# A polynomial-time test for the even-degree GH promise

The degree-list machine counts both ends of a loop. Its Boolean parity test
decides the promise on the public bitized plane-graph input, without an
additional parity certificate in the graph word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The public graph degree equals the degree of its one-label mixed code,
including both ends of each loop. -/
theorem GraphCode.degree_eq_mixedDegree
    (g : PlanarCounting.Statement.GraphCode) (h : g.Valid)
    (v : Fin g.vertices) :
    (g.toGraph h).degree v =
      PlanarHom.GraphDegreeMachines.degree g.toPlanarHomMixedCode v.val := by
  have hdegree : (g.toGraph h).degree v =
      (g.edges.map (fun e =>
        (if e.1 = v.val then 1 else 0) +
        (if e.2 = v.val then 1 else 0))).sum := by
    simp only [PlanarCounting.Statement.MultiGraph.degree, Finset.card_filter,
      ← Finset.sum_add_distrib]
    rw [← Fin.sum_univ_fun_getElem]
    simp [GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem]
  rw [hdegree, PlanarHom.GraphDegreeMachines.degree_sum]
  simp [GraphCode.toPlanarHomMixedCode, List.map_map, Function.comp_def]

private theorem even_iff_not_bodd (n : ℕ) :
    Even n ↔ (! n.bodd) = true := by
  rw [Nat.even_iff, Nat.mod_two_of_bodd]
  cases n.bodd <;> simp

/-- The executable parity test on the mixed-code degree list. -/
def GraphCode.evenDegreeTest
    (g : PlanarCounting.Statement.GraphCode) : Bool :=
  (PlanarHom.GraphDegreeMachines.degrees g.toPlanarHomMixedCode).all
    (fun n => ! n.bodd)

/-- The even-degree test accepts exactly the graph codes all of whose degrees are even. -/
theorem GraphCode.evenDegreeTest_spec
    (g : PlanarCounting.Statement.GraphCode) (h : g.Valid) :
    GraphCode.evenDegreeTest g = true ↔ GraphCode.EvenDegree g h := by
  rw [GraphCode.evenDegreeTest, List.all_eq_true]
  constructor
  · intro hall v
    apply (even_iff_not_bodd _).mpr
    have hp : (!(PlanarHom.GraphDegreeMachines.degree
        g.toPlanarHomMixedCode v.val).bodd) = true := by
      apply hall
      simp only [PlanarHom.GraphDegreeMachines.degrees, List.mem_map]
      exact ⟨v.val, by
        simp [GraphCode.toPlanarHomMixedCode, v.isLt], rfl⟩
    simpa only [GraphCode.degree_eq_mixedDegree] using hp
  · intro heven n hn
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    have hvlt : v < g.vertices := by
      exact List.mem_range.mp (List.mem_reverse.mp hv)
    have h := heven ⟨v, hvlt⟩
    have hp := (even_iff_not_bodd _).mp h
    simpa only [GraphCode.degree_eq_mixedDegree] using hp

private theorem fp_evenDegreeTest_mixed :
    FP MixedCode.encoding BitEncoding.bool
      (fun g : MixedCode =>
        (PlanarHom.GraphDegreeMachines.degrees g).all
          (fun n => ! n.bodd)) := by
  have hparity : FP BitEncoding.unaryNat BitEncoding.bool
      (fun n : ℕ => ! n.bodd) :=
    (PlanarHom.UnaryNatConversionMachine.fp_conversion.comp
      PlanarHom.MultiGraph.Kasteleyn.fp_bodd).comp
        (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary
          BitEncoding.bool Bool.not)
  have hmap : FP BitEncoding.unaryNat.list BitEncoding.bool.list
      (fun ds : List ℕ => ds.map (fun n => ! n.bodd)) :=
    PlanarHom.ListMapMachines.fp_map
      BitEncoding.unaryNat BitEncoding.bool _ hparity
  exact ((PlanarHom.GraphDegreeMachines.fp_degrees.comp hmap).comp
    PlanarHom.MultiGraph.Kasteleyn.fp_allBool).congr
      (fun g => by simp [Function.comp_def, List.all_map])

/-- The public graph code has a standard polynomial-time parity test. -/
theorem fp_evenDegreeTest :
    FP publicInputBits BitEncoding.bool
      (fun input : PlaneGraphInput => GraphCode.evenDegreeTest input.val) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hinput := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  have htyped : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      BitEncoding.bool
      (fun g =>
        (PlanarHom.GraphDegreeMachines.degrees g.val).all
          (fun n => ! n.bodd)) :=
    FP.transportInput Subtype.val (fun _ => rfl) fp_evenDegreeTest_mixed
  have h : FP publicInputBits BitEncoding.bool
      (fun input : PlaneGraphInput =>
        (PlanarHom.GraphDegreeMachines.degrees
          (PlaneGraphInput.toPlanarHomMixedInput input).val).all
          (fun n => ! n.bodd)) := by
    have hh : FP publicInputBits
        (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
        PlaneGraphInput.toPlanarHomMixedInput := by
      simpa only [FP, BitEncoding.toFinEncoding, Function.comp_def, id_eq]
        using hinput
    exact hh.comp htyped
  exact h.congr (fun _ => rfl)

end SymPlGH.GHStatement
