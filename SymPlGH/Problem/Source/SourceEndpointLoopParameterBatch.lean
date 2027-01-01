module

public import SymPlGH.Problem.Source.SourceParameterizedSchurBatch
public import SymPlGH.Problem.Source.SourceParameterizedScalarBatch
public import SymPlGH.Problem.Source.SourceEndpointLoopBatch
public import SymPlGH.Problem.Source.SourceDistanceKernelBatch
public import PlanarHom.EndpointLoopParameterAvailability

/-!
# Costed endpoint-loop parameter availability

The runtime rational parameter is realized by a distance kernel. Its
Schur product with a fixed endpoint-loop decoration and a fixed scalar
are then compiled through the original finite planar matrix language.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.EndpointLoopParameterAvailability

open Complexity Complexity.MixedCode FiniteLanguageAliases EndpointLoopMachines
open SymPlGH.Reduction.Exact

variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {dimension q b u : ℕ}

/-- Uniform positive-rational access to the endpoint-decorated distance
family, through actual planar queries of the original matrix palette. -/
def parameterStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (old : Fin b) (k : ℕ) (c : K)
    (hA : (SpectralFieldPresentation.realMatrix (M old)).PosDef)
    (hG : (DistanceKernelAvailability.graph (M old)).Connected)
    (hedge : ∀ i j, (DistanceKernelAvailability.graph (M old)).Adj i j →
      0 < EntropyCompletion.matrixLog
        (SpectralFieldPresentation.realMatrix (M old)) i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (BitEncoding.rat.prod encoding).toFinEncoding
        (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid (b+1) u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℚ × MixedCode // 0 < p.1 ∧ p.2.PlanarValid (b+1) u} =>
        ParameterizedMatrixEvaluation.answer M U (fun _ => 1)
          (family (M old) k c) p.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  let A := decorated (M old) k
  let expanded := appendOne M A
  let ER := DistanceKernelEvaluationMachines.matrix
    (K := K) (DistanceKernelAvailability.graph (M old))
  have he : expanded (Fin.castAdd 1 old) = M old :=
    appendOne_old M A old
  let kernel := DistanceKernelAvailability.uniformDistanceKernelStructuredFiniteQuery
    basis expanded U (Fin.castAdd 1 old)
    (by simpa only [he] using hA)
    (by simpa only [he] using hG)
    (by simpa only [he] using hedge)
  have kernel' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (BitEncoding.rat.prod encoding).toFinEncoding
        (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid ((b+1)+1) u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (b+1) u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℚ × MixedCode // 0 < p.1 ∧ p.2.PlanarValid ((b+1)+1) u} =>
        ParameterizedMatrixEvaluation.answer expanded U (fun _ => 1) ER p.val)
      (fun g : {g : MixedCode // g.PlanarValid (b+1) u} =>
        totalEvaluation expanded U (fun _ => 1) g.val) := by
    simpa only [he, ER] using kernel
  let endpoint := EndpointLoopMachines.endpointLoopStructuredFiniteQuery
    basis M U (fun _ => 1) old k
  let schur := ParameterizedAppendSchurReduction.schurStructuredFiniteQuery
    basis BitEncoding.rat M A U (fun _ => 1) ER (fun x : ℚ => 0 < x)
  let scalar := ParameterizedScalarReduction.scalarStructuredFiniteQuery
    basis BitEncoding.rat M U (fun _ => 1)
    (fun x i j => A i j * ER x i j) (fun x : ℚ => 0 < x) c
  have hf : (fun x : ℚ => c • (fun i j =>
      decorated (M old) k i j *
        DistanceKernelEvaluationMachines.matrix
          (DistanceKernelAvailability.graph (M old)) x i j)) =
      family (M old) k c := by
    funext x i j
    simp only [family, Pi.smul_apply, smul_eq_mul]
  rw [← hf]
  exact endpoint.comp (kernel'.comp (schur.comp scalar))

end PlanarHom.EndpointLoopParameterAvailability
