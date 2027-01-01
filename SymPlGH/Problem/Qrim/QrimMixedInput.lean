module

public import SymPlGH.Problem.Qrim.QrimNumberedRowWords
public import PlanarHom.PlanarityLRDirectMachines
public import PlanarHom.UnaryRangeMachines
public import SymPlGH.Even.Direct.Core.CoreNesting

/-!
# The mixed input supplies the actual Q-rim return and rotation rows

The rotation is the deterministic LR row program on the original
edge occurrences. The return marker changes no original endpoints
and all unary factors remain in the original mixed code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PlanarityLRRawConstraints PlanarHom.PlanarityLRDirect PlanarHom.PlanarityLRConstraints
open PlanarHom.MultiGraph PlanarHom.PlanarityLRRealization
open SymPlGH (prodBitEncoding)
open SymPlGH.Complexity.Structured (Program)
open scoped Classical

abbrev N_qrimMixedInput := BitEncoding.nat
abbrev B_qrimMixedInput := BitEncoding.bool
private abbrev RawEdge := N_qrimMixedInput.prod (N_qrimMixedInput.prod N_qrimMixedInput)

def numberedQrimDirectRotations (g : MixedCode) : List (List ℕ) :=
  (List.range g.vertices).map (fun v => (directRow g (decideAligned g).2 v).map
    (fun d => bodyDartNumber d.1 d.2))

private theorem fp_bodyDartNumber : FP (N_qrimMixedInput.prod B_qrimMixedInput) N_qrimMixedInput (fun d => bodyDartNumber d.1 d.2) := by
  let edge := fp_fst N_qrimMixedInput B_qrimMixedInput
  let dir := (fp_snd N_qrimMixedInput B_qrimMixedInput).comp (ArithmeticCircuitPrimitives.fp_bool_unary N_qrimMixedInput (fun d => if d then 1 else 0))
  let twice := (edge.pair edge).comp BinaryArithmetic.fp_addition
  exact ((twice.pair dir).comp BinaryArithmetic.fp_addition).congr
    (fun d => by simp [bodyDartNumber,two_mul])

theorem fp_numberedQrimDirectRotations : FP MixedCode.encoding N_qrimMixedInput.list.list numberedQrimDirectRotations := by
  let bits := fp_decideAligned.comp (fp_snd B_qrimMixedInput B_qrimMixedInput.list)
  let context := (fp_id MixedCode.encoding).pair bits
  have range : FP BitEncoding.unaryNat N_qrimMixedInput.list List.range :=
    (UnaryRangeMachines.fp_range.comp (ListReverseMachines.fp_reverse N_qrimMixedInput)).congr (fun n => by simp)
  let vertices := MixedCode.fp_vertices.comp range
  let ports := ListMapMachines.fp_map (N_qrimMixedInput.prod B_qrimMixedInput) N_qrimMixedInput _ fp_bodyDartNumber
  let one := fp_directRow.comp ports
  exact (context.pair vertices).comp (ListContextMachines.fp_mapWithContext graphBitsCode N_qrimMixedInput N_qrimMixedInput.list _ one)

/-- The unchanged raw edge order with the selected return label
as its sole Boolean mark. -/
def qrimMixedReturnMarks (returnLabel : ℕ) (g : MixedCode) : MarkedBodyIncidence :=
  (g.vertices,g.edges.map (fun e => (decide (e.2.2 = returnLabel),e.1,e.2.1)))

theorem fp_qrimMixedReturnMarks (returnLabel : ℕ) :
    FP MixedCode.encoding markedBodyIncidenceCode (qrimMixedReturnMarks returnLabel) := by
  let source := fp_fst N_qrimMixedInput (N_qrimMixedInput.prod N_qrimMixedInput)
  let after := fp_snd N_qrimMixedInput (N_qrimMixedInput.prod N_qrimMixedInput)
  let target := after.comp (fp_fst N_qrimMixedInput N_qrimMixedInput)
  let label := after.comp (fp_snd N_qrimMixedInput N_qrimMixedInput)
  let chosen := (label.pair (fp_const RawEdge N_qrimMixedInput returnLabel)).comp NatListSumMachines.fp_equal
  let mark := ListMapMachines.fp_map RawEdge (B_qrimMixedInput.prod (N_qrimMixedInput.prod N_qrimMixedInput)) _
    (chosen.pair (source.pair target))
  exact MixedCode.fp_vertices.pair (MixedCode.fp_edges.comp mark)

abbrev qrimMixedRowsBits := (MixedCode.encoding.prod B_qrimMixedInput.list).toFinEncoding

/-- Use the same original graph for the return mask and the LR table.
The site marks are the original typed shore row. -/
def numberedQrimMixedInputProgram (returnLabel : ℕ) :
    Program (MixedCode × List Bool) QrimRowsInput qrimMixedRowsBits qrimRowsInputBits := by
  let g := fp_fst MixedCode.encoding B_qrimMixedInput.list
  let entered := (g.comp (fp_qrimMixedReturnMarks returnLabel)).pair (fp_snd MixedCode.encoding B_qrimMixedInput.list)
  let rotations := g.comp fp_numberedQrimDirectRotations
  exact (entered.toLocalProgram qrimNumberedRowInputBits.toFinEncoding (fun _ => rfl)).fanout
    (rotations.toLocalProgram N_qrimMixedInput.list.list.toFinEncoding (fun _ => rfl))

theorem numberedQrimMixedInputProgram_run (returnLabel : ℕ) (g : MixedCode) (sides : List Bool) :
    (numberedQrimMixedInputProgram returnLabel).run (g,sides) =
      ((qrimMixedReturnMarks returnLabel g,sides),numberedQrimDirectRotations g) := rfl

theorem numberedQrimDirectRotations_read (g : MixedCode) {binaryTypes unaryTypes : ℕ}
    (valid : g.Valid binaryTypes unaryTypes) :
    numberedQrimDirectRotations g =
      numberedBodyRotations ((Fin.valEmbedding : Fin g.edges.length ↪ ℕ))
        (directRotationRows g valid (decideAligned g).2) (List.finRange g.vertices) := by
  unfold numberedQrimDirectRotations numberedBodyRotations
  rw [← SymPlGH.Record.Direct.CoreProg.map_val_finRange,List.map_map]
  refine List.map_congr_left fun v _ => ?_
  change ((directRow g (decideAligned g).2 v.val).map (fun d => bodyDartNumber d.1 d.2)) =
    (typedDirectRow g valid (decideAligned g).2 v).map _
  rw [← erase_typedDirectRow g valid (decideAligned g).2 v,List.map_map]
  rfl

/-- The actual table label determines precisely which original
numbered edge is a return, with loops and repeats kept separate. -/
def qrimMixedReturnOccurrences (returnLabel : ℕ) (g : MixedCode) : Finset (Fin g.edges.length) :=
  Finset.univ.filter (fun e => (g.edges.get e).2.2 = returnLabel)

theorem qrimMixedReturnMarks_read (returnLabel : ℕ) (g : MixedCode) {binaryTypes unaryTypes : ℕ}
    (valid : g.Valid binaryTypes unaryTypes) :
    qrimMixedReturnMarks returnLabel g =
      numberedQrimReturnMarks (G := g.toMultiGraph valid) (Equiv.refl _)
        (List.finRange g.edges.length) (qrimMixedReturnOccurrences returnLabel g) := by
  unfold qrimMixedReturnMarks numberedQrimReturnMarks
  congr 1
  apply List.ext_getElem
  · simp
  · intro i left right
    simp only [List.getElem_map,List.getElem_finRange,Equiv.refl_apply]
    have fits : i < g.edges.length := by simpa using left
    let e : Fin g.edges.length := ⟨i,fits⟩
    have label : e ∈ qrimMixedReturnOccurrences returnLabel g ↔ g.edges[i].2.2 = returnLabel := by
      simp [qrimMixedReturnOccurrences,e]
    change (decide (g.edges[i].2.2 = returnLabel),g.edges[i].1,g.edges[i].2.1) =
      (decide (e ∈ qrimMixedReturnOccurrences returnLabel g),_,_)
    refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
    simpa only [decide_eq_true_eq] using label.symm

end SymPlGH.TwoSorted
