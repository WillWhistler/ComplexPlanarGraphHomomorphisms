module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageEval
public import SymPlGH.Paper.RealHadamard.PrefixSumsReadingProgram

/-!
# The reading orders as programs

Both reading orders of a plane two-sorted input are computed in polynomial time from its input
word. The flat graph is the public one-sorted graph of the input (`flatPlane_eq`), written by the
public graph writer (`fp_flatPlane`). The order of the word stage is the dual-tree order of the
flat graph (`orderWProgram`); the order of the label stage reverses the elimination order of the
greedy run of the flat graph and appends the vertices it does not remove (`orderCProgram`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example

noncomputable section

abbrev N_prefixSumsIndexOrders := natBitEncoding
abbrev U_prefixSumsIndexOrders := unaryNatBitEncoding
abbrev L_prefixSumsIndexOrders {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev P_prefixSumsIndexOrders {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev PrefixSumsIndexOrders.EL := L_prefixSumsIndexOrders (P_prefixSumsIndexOrders N_prefixSumsIndexOrders N_prefixSumsIndexOrders)
open PrefixSumsIndexOrders

/-! ### The flat graph from the input word -/

/-- The flat graph of a two-sorted input is its public one-sorted graph. -/
theorem flatPlane_eq (g : PlaneInput) : flatPlane g = g.toOrdinaryInput := Subtype.ext rfl

/-- **The flat graph is written in polynomial time** from the input word. -/
theorem fp_flatPlane :
    PlanarHom.Complexity.FP (PlanarHom.Complexity.BitEncoding.ofLocal publicInputBits)
      SymPlGH.GHStatement.publicInputBits flatPlane := by
  have h := PlaneInput.toOrdinaryBitized_polytime
  change PlanarHom.Complexity.FP (PlanarHom.Complexity.BitEncoding.ofLocal publicInputBits)
    SymPlGH.GHStatement.publicInputBits PlaneInput.toOrdinaryInput at h
  exact h.congr fun g => (flatPlane_eq g).symm

/-- The flat graph as a structured program. -/
def flatPlaneProgram : Program PlaneInput PlaneGraphInput publicInputBits graphBits :=
  Program.ofPolytime _ _ flatPlane fp_flatPlane

@[simp] theorem flatPlaneProgram_run (g : PlaneInput) : flatPlaneProgram.run g = flatPlane g := rfl

/-- The vertex count (in unary) and the edge list of a plane graph, from its input word. -/
theorem graphNumeric_polytime :
    PolytimeComputable graphBits (P_prefixSumsIndexOrders U_prefixSumsIndexOrders EL)
      (fun G : PlaneGraphInput => (G.val.vertices, G.val.edges)) := by
  obtain ⟨machine⟩ := SymPlGH.GHStatement.publicGraph_to_numericTuple
  have h : Nonempty (Turing.TM2ComputableInPolyTime encodePlaneGraphInput (P_prefixSumsIndexOrders U_prefixSumsIndexOrders EL).encode
      (fun G : PlaneGraphInput => (G.val.vertices, G.val.edges))) :=
    ⟨{ machine with outputsFun := fun G => machine.outputsFun G.val }⟩
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime graphBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses hunbit h

/-- The vertex count (in unary) and the edge list of a plane graph. -/
def graphNumericProgram : Program PlaneGraphInput (ℕ × List (ℕ × ℕ)) graphBits (P_prefixSumsIndexOrders U_prefixSumsIndexOrders EL) :=
  Program.ofPolytime _ _ _ graphNumeric_polytime

@[simp] theorem graphNumericProgram_run (G : PlaneGraphInput) :
    graphNumericProgram.run G = (G.val.vertices, G.val.edges) := rfl

/-! ### Completing an order -/

/-- `completeOrder` as a program, on the bound in unary and the list. -/
def completeOrderProgram : Program (ℕ × List ℕ) (List ℕ) (P_prefixSumsIndexOrders U_prefixSumsIndexOrders (L_prefixSumsIndexOrders N_prefixSumsIndexOrders)) (L_prefixSumsIndexOrders N_prefixSumsIndexOrders) := by
  let IE := P_prefixSumsIndexOrders U_prefixSumsIndexOrders (L_prefixSumsIndexOrders N_prefixSumsIndexOrders)
  let o : Program (ℕ × List ℕ) (List ℕ) IE (L_prefixSumsIndexOrders N_prefixSumsIndexOrders) := projectSecond U_prefixSumsIndexOrders (L_prefixSumsIndexOrders N_prefixSumsIndexOrders)
  let range := unaryRange.comp (projectFirst U_prefixSumsIndexOrders (L_prefixSumsIndexOrders N_prefixSumsIndexOrders))
  let pred : Program ((ℕ × List ℕ) × ℕ) Bool (P_prefixSumsIndexOrders IE N_prefixSumsIndexOrders) boolBitEncoding :=
    notProgram (memProgram (projectSecond IE N_prefixSumsIndexOrders) (o.comp (projectFirst IE N_prefixSumsIndexOrders)))
  exact ((appendFramedList N_prefixSumsIndexOrders).comp (o.fanout (retainedFramedFilter IE N_prefixSumsIndexOrders range pred))).transport
    (fun p => completeOrder p.1 p.2) (fun p => by
      simp +zetaDelta only [completeOrder, retainedFramedFilter_run, Program.comp_run,
        Program.fanout_run, appendFramedList_run, projectFirst_run, projectSecond_run,
            unaryRange_run,
        notProgram_run, memProgram_run, Program.comp_run]
      exact congrArg _ (List.filter_congr fun v _ => by
        cases h : decide (v ∈ p.2) <;> simp_all))

@[simp] theorem completeOrderProgram_run (n : ℕ) (o : List ℕ) :
    completeOrderProgram.run (n, o) = completeOrder n o := rfl

/-! ### The orders -/

/-- **The order of the word stage as a program**: the dual-tree order of the flat graph. -/
def orderWProgram : Program PlaneInput (List ℕ) publicInputBits (L_prefixSumsIndexOrders N_prefixSumsIndexOrders) :=
  ((globalOrderProgram schedulePrograms).comp flatPlaneProgram).transport orderW (fun _ => rfl)

@[simp] theorem orderWProgram_run (g : PlaneInput) : orderWProgram.run g = orderW g := rfl

/-- **The order of the label stage as a program**: the reverse elimination order of the greedy
run of the flat graph, completed by the vertices the run does not remove. -/
def orderCProgram : Program PlaneInput (List ℕ) publicInputBits (L_prefixSumsIndexOrders N_prefixSumsIndexOrders) := by
  let num := graphNumericProgram.comp flatPlaneProgram
  let n := projectFirst U_prefixSumsIndexOrders EL |>.comp num
  let order := codeOrderProgram.comp (greedyRunProgram.comp num)
  exact (completeOrderProgram.comp (n.fanout order)).transport orderC (fun _ => rfl)

@[simp] theorem orderCProgram_run (g : PlaneInput) : orderCProgram.run g = orderC g := rfl

end

end SymPlGH.Paper.RealHadamard
