/-
The algebraic parameter separation follows the copied
`PlanarHom/BooleanNormalizedRetention.lean`, adapted from
`planar-homomorphisms-lean` commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import SymPlGH.Problem.Source.SourceEndpointLoopParameterBatch
public import SymPlGH.Problem.Source.SourceBooleanRetentionBatch
public import PlanarHom.BooleanNormalizedRetention

/-!
# Costed retention of a normalized Boolean class

One fixed odd exponent separates the distinct spectral parameters. The
resulting retained class is read by a costed parameterized batch, whose
queries are simulated by the original finite matrix palette.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.BooleanNormalizedRetention

open Complexity Complexity.MixedCode FiniteLanguageAliases BooleanTensorSpectral
open BooleanEigenvalueBranches BooleanPDNormalization
open SymPlGH.Reduction.Exact

variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {b d q bt ut dimension : ℕ}

/-- Actual source access and odd parameter separation give a costed
finite-query reduction for one retained Boolean class. -/
theorem exists_retained_structured
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (old : Fin bt)
    (e : Fin q ≃ (Fin d → Bool)) (γ : K) (hγ : 0 < (γ : ℝ))
    (cls : Fin d → Fin b) (θ w : Fin b → K)
    (hθ : ∀ i, 1 ≤ (θ i : ℝ))
    (hw : ∀ i, 0 < (w i : ℝ))
    (hw1 : ∀ i, (w i : ℝ) < 1)
    (hrep : Function.Injective (fun i => ((θ i : ℝ), (w i : ℝ))))
    (hsource : Matrix.reindex e e
        (SpectralFieldPresentation.realMatrix (M old)) =
      (γ : ℝ) • CubeTensorExponential.tensor
        (fun r => normalForm (θ (cls r) : ℝ) (w (cls r) : ℝ)))
    (g0 : Fin b) (hg0 : 1 < (θ g0 : ℝ)) (x0 : K) :
    ∃ k : ℕ, Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid (bt+1) ut} =>
        totalEvaluation (appendOne M
          (BooleanRetentionReduction.retained e cls
            (fun r => cValue (θ r) (2*k+1))
            (fun r => aValue (θ r) (2*k+1)) w g0 x0))
          U (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val)) := by
  letI : DecidableEq K := Classical.decEq K
  obtain ⟨t, ht, ho, hp⟩ := BooleanExceptionalSource.exists_positive_odd_parameters
    (fun i => (θ i : ℝ)) (fun i => (w i : ℝ)) hθ hw hw1 hrep
  obtain ⟨k, hk⟩ := ho
  have he : t = 2*k+1 := by omega
  subst t
  let c := fun r => cValue (θ r) (2*k+1)
  let a := fun r => aValue (θ r) (2*k+1)
  have hp' : BooleanExceptionalSource.SeparatedParameters
      (fun i => (c i : ℝ)) (fun i => (a i : ℝ))
      (fun i => (w i : ℝ)) := by
    simpa only [c, a, cValue_real, aValue_real] using hp
  have ha : a g0 ≠ 0 := by
    intro hz
    have hp0 := BooleanEigenvalueBranches.aParameter_pos hg0
      (by omega : 0 < 2*k+1)
    have hc := congrArg (fun z : K => (z : ℝ)) hz
    simp only [a, aValue_real, ZeroMemClass.coe_zero] at hc
    exact hp0.ne' hc
  let A := M old
  let th := fun r => (θ (cls r) : ℝ)
  let ww := fun r => (w (cls r) : ℝ)
  have hth : ∀ r, 0 < th r :=
    fun r => lt_of_lt_of_le zero_lt_one (hθ (cls r))
  have hww : ∀ r, 0 < ww r := fun r => hw (cls r)
  have hww1 : ∀ r, ww r < 1 := fun r => hw1 (cls r)
  have hpd := BooleanNormalizedFamilyIdentification.source_posDef
    A e γ hγ th ww hth hww hww1 hsource
  have hconn := (BooleanNormalizedFamilyIdentification.sourceGraphIso
    A e γ hγ th ww hth hww hww1 hsource).connected_iff.mpr
      (Boolean.cubeGraph_connected d)
  have hlog := BooleanNormalizedFamilyIdentification.source_positive_log
    A e γ hγ th ww hth hww hww1 hsource
  let F := EndpointLoopParameterAvailability.family
    (M old) k ((γ^(2*k+1))⁻¹)
  have hF : ∀ x, F x = fun i j =>
      BooleanInnerRecoveryCorrectness.sourceMatrix cls c a w x (e i) (e j) := by
    intro x
    exact family_eq M old e γ hγ cls θ w hθ hw hw1 hsource k x
  let parameter := EndpointLoopParameterAvailability.parameterStructuredFiniteQuery
    basis M U old k ((γ^(2*k+1))⁻¹) hpd hconn hlog
  let retention := BooleanRetentionReduction.retentionStructuredFiniteQuery
    basis e M U cls c a w K.val.toRingHom hp' g0 ha x0 F hF
  exact ⟨k, ⟨parameter.comp retention⟩⟩

end PlanarHom.BooleanNormalizedRetention
