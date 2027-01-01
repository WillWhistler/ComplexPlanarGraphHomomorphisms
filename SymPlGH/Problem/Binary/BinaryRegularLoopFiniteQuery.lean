module

public import SymPlGH.Problem.Binary.BinaryRegularLoopTrace
public import SymPlGH.Problem.Binary.BinaryMixedHolantHardTransport
public import SymPlGH.Problem.ParallelWordProgram
public import SymPlGH.Problem.Planar.PlanarHomReverseInputWriter
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.ColoringIncidenceTransport
public import PlanarHom.LoopAdditionMachines
public import PlanarHom.PlanarStretchDegree

/-!
# Paid self-loop queries on regular planar Holant words

The loop printer appends one edge per declared vertex, with
the accepted planar promise. An incidence equivalence reads the old
edges and new loop edges in the exact printed order. Symmetry removes
the dependence on local port numbering.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.Complexity (BitEncoding FP MixedCode numberFieldEncoding)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators Classical

def appendRegularLoopCode (code : GraphCode) : GraphCode :=
  ⟨code.vertices, code.edges ++ (List.range code.vertices).reverse.map (fun v => (v, v))⟩

def appendedMixedLoops (input : PlaneGraphInput) :
    {g : MixedCode // g.PlanarValid 1 0} :=
  ⟨MixedCode.addLoops 0 input.toPlanarHomMixedInput.val,
    MixedCode.addLoops_planar 0 (by decide) _ input.toPlanarHomMixedInput.property⟩

theorem appendedMixedLoops_public_eq (input : PlaneGraphInput) :
    (PlaneGraphInput.ofPlanarHomMixedInput (appendedMixedLoops input)).val =
      appendRegularLoopCode input.val := by
  simp [PlaneGraphInput.ofPlanarHomMixedInput, PlaneGraphInput.ofPlanarHomPlanarValid,
    GraphCode.ofPlanarHomCode, MixedCode.underlying, MixedCode.addLoops, MixedCode.addLoopsAt,
    appendedMixedLoops, PlaneGraphInput.toPlanarHomMixedInput, GraphCode.toPlanarHomMixedCode,
    appendRegularLoopCode, List.map_map, Function.comp_def]

/-- Append one private loop at every vertex of the public plane graph. -/
def appendPublicRegularLoops (input : PlaneGraphInput) : PlaneGraphInput :=
  ⟨appendRegularLoopCode input.val,
    appendedMixedLoops_public_eq input ▸
      (PlaneGraphInput.ofPlanarHomMixedInput (appendedMixedLoops input)).property⟩

private def appendRegularLoopIncidence (code : GraphCode) (valid : code.Valid)
    (targetValid : (appendRegularLoopCode code).Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (toPlanarHomGraph (addRegularLoops (code.toGraph valid)))
      (toPlanarHomGraph ((appendRegularLoopCode code).toGraph targetValid)) := by
  have length : code.edges.length + code.vertices = (appendRegularLoopCode code).edges.length := by
    simp [appendRegularLoopCode]
  let edge : Fin code.edges.length ⊕ Fin code.vertices ≃
      Fin (appendRegularLoopCode code).edges.length :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans (finSumFinEquiv.trans (finCongr length))
  have read (e : Fin code.edges.length ⊕ Fin code.vertices) :
      (appendRegularLoopCode code).edges.get (edge e) =
        ((addRegularLoops (code.toGraph valid)).src e |>.val,
          (addRegularLoops (code.toGraph valid)).dst e |>.val) := by
    rcases e with old | new
    · let loops := (List.range code.vertices).reverse.map (fun v => (v, v))
      have inside : old.val < (code.edges ++ loops).length := by
        rw [List.length_append]
        exact lt_of_lt_of_le old.isLt (Nat.le_add_right _ _)
      change (code.edges ++ loops)[old.val]'inside =
        (code.edges[old.val].1, code.edges[old.val].2)
      rw [List.getElem_append_left old.isLt]
    · let loops := (List.range code.vertices).reverse.map (fun v => (v, v))
      have within : new.rev.val < loops.length := by
        simpa only [loops, List.length_map, List.length_reverse, List.length_range] using new.rev.isLt
      have inside : code.edges.length + new.rev.val < (code.edges ++ loops).length := by
        rw [List.length_append]
        exact Nat.add_lt_add_left within _
      change (code.edges ++ loops)[code.edges.length + new.rev.val]'inside = (new.val, new.val)
      calc
        _ = loops[new.rev.val]'within := by
          rw [List.getElem_append_right (Nat.le_add_right code.edges.length new.rev.val)]
          simp only [Nat.add_sub_cancel_left]
        _ = (new.val, new.val) := by
          dsimp only [loops]
          simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
            Fin.val_rev]
          have bound := new.isLt
          congr 1 <;> omega
  exact {
    vertex := Equiv.refl _
    edge := edge
    src_eq e := Fin.ext (congrArg Prod.fst (read e))
    dst_eq e := Fin.ext (congrArg Prod.snd (read e))
  }

/-- Each appended loop increases the degree by two. -/
theorem regularLoop_printed_regular (n : ℕ) (input : RegularPlaneGraphInput n) :
    PublicRegular (n + 2) (appendPublicRegularLoops input.val) := by
  let incidence := appendRegularLoopIncidence input.val.val
    (Classical.choose input.val.property) (Classical.choose (appendPublicRegularLoops input.val).property)
  intro v
  have same := incidence.degree_eq v
  change ((appendPublicRegularLoops input.val).val.toGraph
    (Classical.choose (appendPublicRegularLoops input.val).property)).degree v =
    (addRegularLoops (input.val.val.toGraph (Classical.choose input.val.property))).degree v at same
  rw [same, addRegularLoops_degree, input.property v]

/-- The standard-TM2 writer between the public regularity promises. -/
def appendPublicRegularLoopProgram (n : ℕ) :
    Program (RegularPlaneGraphInput n) (RegularPlaneGraphInput (n + 2))
      (regularPublicBits n) (regularPublicBits (n + 2)) := by
  have forward : FP publicInputBits
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)) appendedMixedLoops :=
    (fp_publicToMixedCode.comp (MixedCode.fp_addLoops 0)).transportOutput (fun _ => rfl)
  have backwards : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)) publicInputBits
      PlaneGraphInput.ofPlanarHomMixedInput := by
    have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      PlaneGraphInput.ofPlanarHomMixedInput_polytime
      ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
        encodePlaneGraphInput encodePlaneGraphInput_injective⟩
    simpa only [FP, BitEncoding.toFinEncoding, publicInputBits, BitEncoding.ofLocal,
      Function.comp_def, id_eq] using h
  have printer : FP publicInputBits publicInputBits appendPublicRegularLoops :=
    (forward.comp backwards).congr (fun input => Subtype.ext (appendedMixedLoops_public_eq input))
  let program := printer.toLocalProgram publicInputBits.toFinEncoding (fun _ => rfl)
  exact (program.restrictInput (predicate := PublicRegular n)).certifyOutput
    (regularLoop_printed_regular n)

/-- The regular loop program appends the public regular loops to the input graph. -/
@[simp]
theorem appendPublicRegularLoopProgram_run_val (n : ℕ) (input : RegularPlaneGraphInput n) :
    ((appendPublicRegularLoopProgram n).run input).val = appendPublicRegularLoops input.val := rfl

end SymPlGH.GHStatement
