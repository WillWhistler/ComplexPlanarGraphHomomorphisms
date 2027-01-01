module

public import SymPlGH.Problem.HolantDrawnValue
public import SymPlGH.Problem.HolantNetworkWriter
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.FixedGadgetNetworkCompiler

/-!
# The planar compiler of a palette of drawn signatures

The plane Holant problem of a palette whose signatures are drawn over binary
labels `M` is reduced by one costed query to the graphs printed by the gate
compiler (`holant_compile_on`): the query is the compiled gate network of the
code, the answer is read back through a rational-linear left inverse of the
coefficient map. The target promise `good` is any property of the compiled
graphs of plane codes; Theorem 28.6 and the access of the block
palette in the chart use plane validity with a charge balance.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement
open scoped Classical

variable {d b : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ C}
variable {ι : pal.K →+* F.K} (r : F.K →ₗ[ℚ] pal.K) (left : ∀ x, r (ι x) = x)
variable (drawLeft : ∀ i : Fin pal.palette.left.length, BinaryDrawing ι M colour (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, BinaryDrawing ι M colour (pal.palette.right.get i))
variable (tie : Fin b)

/-- The compiled graph of a code. -/
abbrev compiledGraph (code : RawCode) : MixedCode :=
  compile (templates (drawnFamily pal.palette drawLeft drawRight tie))
    (network pal.palette.left.length 0 [] code)

/-- The compiled graph of a plane input, printed from its numeric form. -/
theorem fp_compiledGraph :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal)) MixedCode.encoding
      (fun input : PlaneInput pal => compiledGraph pal drawLeft drawRight tie input.val) := by
  have numeric : FP (PlanarHom.Complexity.BitEncoding.ofLocal (planeInputBitEncoding pal))
      (PlanarHom.Complexity.BitEncoding.ofLocal numericCodeBitEncoding)
      (fun input : PlaneInput pal => input.val.toNumeric) :=
    FP.ofLocalProgram (Gaussian.rawCodeToNumericProgram.comp
      (Program.ofPolytime (planeInputBitEncoding pal) rawCodeBitEncoding Subtype.val
        (ClosedOfficialEncoding.planeInput_rawCode_polytime pal)))
  have h := (numeric.comp (fp_numericNetwork pal.palette.left.length)).comp
    (fp_compile (templates (drawnFamily pal.palette drawLeft drawRight tie)))
  exact h.congr (fun input => by
    simp only [Function.comp_apply]
    rw [numericNetwork_eq _ _ input.property.1.2.2.1])

variable (good : MixedCode → Prop)
variable (hgood : ∀ code : RawCode, code.WellFormed pal.palette → code.IsPlane →
  good (compiledGraph pal drawLeft drawRight tie code))

/-- The query: the compiled graph of the input. -/
def compileTransform :
    Program (PlaneInput pal) {g // good g} (planeInputBitEncoding pal)
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding good) :=
  ((fp_compiledGraph pal drawLeft drawRight tie).transportOutput
      (ec := PlanarHom.Complexity.BitEncoding.ofLocal
        (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding good))
      (g := fun input => ⟨compiledGraph pal drawLeft drawRight tie input.val,
        hgood input.val input.property.1 input.property.2⟩)
      (fun _ => rfl)).toLocalProgram _ (fun _ => rfl)

/-- The compile transform returns the compiled graph. -/
theorem compileTransform_run (input : PlaneInput pal) :
    ((compileTransform pal drawLeft drawRight tie good hgood).run input).val =
      compiledGraph pal drawLeft drawRight tie input.val := by
  exact congrArg Subtype.val (PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ input)

/-- The recovery: the rational-linear left inverse of the coefficient map. -/
def compileRecover :
    Program (PlaneInput pal × F.K) pal.K
      (SymPlGH.prodBitEncoding (planeInputBitEncoding pal) (numberFieldEncoding F.planarHomBasis).toFinEncoding)
      (valueBitEncoding pal) :=
  (presentation_value_encoding_adapters pal).toStatementProgram.comp
    (((PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis pal r).toLocalProgram
      pal.bitEncoding (fun _ => rfl)).comp
      (projectSecond (planeInputBitEncoding pal) (numberFieldEncoding F.planarHomBasis).toFinEncoding))

/-- The compile recovery program applies `r` to the value and ignores the input. -/
theorem compileRecover_run (input : PlaneInput pal) (value : F.K) :
    (compileRecover pal r).run (input, value) = r value := by
  simp [compileRecover, ValueEncodingAdapters.toStatementProgram]
  exact PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ _

include left drawLeft drawRight hgood in
/-- **The planar compiler of a palette of drawn signatures.** -/
theorem holant_compile_on (tieId : M tie = 1) :
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding pal)
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding good)
      (valueBitEncoding pal) (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (planarHolantTarget pal)
      (fun g : {g // good g} => totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)) := by
  refine ⟨(show ProgramRecovery _ _ _ _ _ _ from
    { transformProgram := compileTransform pal drawLeft drawRight tie good hgood
      recoverProgram := compileRecover pal r
      correct := fun input => ?_ }).toStructuredFiniteQuery 0⟩
  rw [compileRecover_run, compileTransform_run]
  have well := input.property.1
  have valid := network_valid (leftTemplate pal.palette drawLeft tie) (rightTemplate pal.palette drawRight)
    0 [] input.val (fits_of_wellFormed pal.palette input.val well) (by simp)
  rw [fixedTemplateNetworkValue_eq_totalEvaluation _ _ _ valid,
    networkValue_eq_holant input.val well tieId, left]
  rfl

/-- The compiled graph is planar valid. -/
theorem compiledGraph_planarValid (code : RawCode) (well : code.WellFormed pal.palette) (plane : code.IsPlane) :
    (compiledGraph pal drawLeft drawRight tie code).PlanarValid b 0 :=
  network_planarValid code well.2.2.1 well.2.2.2 pal.palette.left.length (leftTemplate pal.palette drawLeft tie)
    (rightTemplate pal.palette drawRight) 0 (fits_of_wellFormed pal.palette code well) plane

include left in
/-- **The planar compiler with plane validity supplied**: the promise `good`
needs to be checked only on compiled graphs of plane codes that are plane. -/
theorem holantCompileOn_of_planar (tieId : M tie = 1)
    (hgood' : ∀ code : RawCode, code.WellFormed pal.palette → code.IsPlane →
      (compiledGraph pal drawLeft drawRight tie code).PlanarValid b 0 →
        good (compiledGraph pal drawLeft drawRight tie code)) :
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding pal)
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding good)
      (valueBitEncoding pal) (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (planarHolantTarget pal)
      (fun g : {g // good g} => totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)) :=
  holant_compile_on pal r left drawLeft drawRight tie good
    (fun code well plane => hgood' code well plane (compiledGraph_planarValid pal drawLeft drawRight tie code well plane))
    tieId

end SymPlGH.HolantNetwork
