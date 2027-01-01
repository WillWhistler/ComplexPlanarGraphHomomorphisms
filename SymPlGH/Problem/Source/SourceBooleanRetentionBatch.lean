module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.BooleanRetentionReduction

/-!
# Costed Boolean class retention

The class-retention program evaluates a fixed retained matrix through
finitely many positive rational parameters of the original source
family. Its emitted marked planar graphs and nested interpolation
recovery are compiled into the certified finite-query interface.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.BooleanRetentionReduction

open Complexity Complexity.MixedCode FiniteLanguageAliases
open BooleanRetentionPrograms BooleanRetentionQuerySemantics BooleanSpectralCounts
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {b d q bt ut dimension : ℕ}

/-- Recover the retained class label by planar queries to the actual
parameterized source family, with all companion labels retained. -/
def retentionStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (e : Fin q ≃ (Fin d → Bool))
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K)
    (cls : Fin d → Fin b) (c a w : Fin b → K) (f : K →+* ℝ)
    (hp : BooleanExceptionalSource.SeparatedParameters
      (fun i => f (c i)) (fun i => f (a i)) (fun i => f (w i)))
    (g0 : Fin b) (hg0 : a g0 ≠ 0) (x0 : K)
    (F : ℚ → Matrix (Fin q) (Fin q) K)
    (hF : ∀ x, F x = fun i j =>
      BooleanInnerRecoveryCorrectness.sourceMatrix cls c a w x (e i) (e j)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict queryEncoding.toFinEncoding
        (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid (bt+1) ut} =>
        totalEvaluation (appendOne M (retained e cls c a w g0 x0)) U
          (fun _ => 1) g.val)
      (fun p : {p : ℚ × MixedCode //
          0 < p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        ParameterizedMatrixEvaluation.answer M U (fun _ => 1) F p.val) := by
  apply sourceCertifiedPipelineFiniteQuery encoding queryEncoding metaEncoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid (bt+1) ut)
    (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut)
    (totalEvaluation (appendOne M (retained e cls c a w g0 x0)) U (fun _ => 1))
    (ParameterizedMatrixEvaluation.answer M U (fun _ => 1) F)
    (prepare bt c a w (multiplicity cls) g0)
    (recoverFinal c a w (multiplicity cls) g0 x0)
    (fp_prepare basis bt c a w (multiplicity cls) g0)
    (fp_recoverFinal basis c a w (multiplicity cls) g0 x0)
  · intro g hg z hz
    obtain ⟨hq, hzplan⟩ :=
      prepare_queries_planar cls c a w g0 (Fin.last bt) g hg z hz
    have hb := BooleanEffectiveLengthSamples.samples_bounds c a w (multiplicity cls)
      (multiplicity cls g0) (g.markedCount bt) z.1 hq
    exact ⟨by exact_mod_cast hb.1.1, hzplan⟩
  · intro g hg
    have hr := BooleanRetentionRecovery.recoverFinal_eq g hg.1 (Fin.last bt)
      (chartMatrices e M) (fun l i => U l (e.symm i)) cls c a w f hp g0 hg0 x0
    have hs : sourceAnswer (Fin.last bt) (chartMatrices e M)
        (fun l i => U l (e.symm i)) cls c a w =
        ParameterizedMatrixEvaluation.answer M U (fun _ => 1) F := by
      funext p
      exact sourceAnswer_eq e M U cls c a w F hF p
    rw [hs] at hr
    have hchart := hr.trans (chart_evaluate e g hg.1 M U _)
    have hmatrix :
        (fun i j => BooleanTensorSpectral.tensor
          (fun r => if cls r = g0 then
            BooleanTensorSpectral.block (c (cls r)) (a (cls r))
              (w (cls r) * x0) else 1) (e i) (e j)) =
          retained e cls c a w g0 x0 := rfl
    rw [hmatrix] at hchart
    simpa only [totalEvaluation_valid _ _ _ _ hg.1, Fin.val_last] using hchart

end PlanarHom.BooleanRetentionReduction
