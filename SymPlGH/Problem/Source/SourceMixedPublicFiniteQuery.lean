module

public import SymPlGH.Problem.Planar.PlanarHomReverseInputWriter
public import SymPlGH.Problem.Finite.FiniteBatchHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Encoding.Subtype

/-!
# One-label planar mixed codes as costed public GH queries

The physical reverse graph writer prints the challenge's public graph word
from a planar one-label, no-unary mixed code. The exact value comparison and
the proof-erased input encoding turn it into a structured one-query reduction.
The final theorem composes this reduction with any costed source-generated
mixed-code batch for each counting problem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev SourceMixedPublicFiniteQuery.mixedInputBits :=
  SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
    (MixedCode.PlanarValid 1 0)
open SourceMixedPublicFiniteQuery

abbrev SourceMixedPublicFiniteQuery.fieldBits {q : ℕ} (P : Presentation q) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

/-- The source's mixed-to-public writer followed by the checked alphabet
bitizer computes the exact public GH input on the planar subtype. -/
theorem fp_mixedToPublic :
    FP (BitEncoding.ofLocal mixedInputBits) publicInputBits
      PlaneGraphInput.ofPlanarHomMixedInput := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    PlaneGraphInput.ofPlanarHomMixedInput_polytime
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hbase : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      publicInputBits PlaneGraphInput.ofPlanarHomMixedInput := by
    simpa only [FP, BitEncoding.toFinEncoding, publicInputBits,
      BitEncoding.ofLocal, Function.comp_def, id_eq] using h
  exact (FP.transportInput id (by intro _; rfl) hbase).congr
    (by intro _; rfl)

/-- One actual public graph query evaluates a planar one-label mixed code.
The answer is read in the same fixed-field basis, so recovery is projection. -/
def oneLabelMixedToPublicFiniteQuery {q : ℕ} (P : Presentation q) :
    StructuredFiniteQuery mixedInputBits publicInputBits.toFinEncoding
      (fieldBits P) (fieldBits P)
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) input.val)
      (value P) := by
  let transform := (fp_mixedToPublic).toLocalProgram
    publicInputBits.toFinEncoding (by intro _; rfl)
  let reduction : ProgramRecovery mixedInputBits
      publicInputBits.toFinEncoding (fieldBits P) (fieldBits P)
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) input.val)
      (value P) := {
    transformProgram := transform
    recoverProgram := projectSecond mixedInputBits (fieldBits P)
    correct := by
      intro input
      change value P (PlaneGraphInput.ofPlanarHomMixedInput input) =
        totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1) input.val
      simpa only [totalEvaluation, dite_eq_left input.property.1] using
        (planarHomMixed_value_eq_public P input).symm
  }
  exact reduction.toStructuredFiniteQuery 0

/-- The mixed-to-public reduction asks the single public graph of the input. -/
@[simp] theorem oneLabelMixedToPublicFiniteQuery_queries
    {q : ℕ} (P : Presentation q)
    (input : {g : MixedCode // g.PlanarValid 1 0}) :
    (oneLabelMixedToPublicFiniteQuery P).queries input =
      [PlaneGraphInput.ofPlanarHomMixedInput input] :=
  rfl

end SymPlGH.GHStatement
