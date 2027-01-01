/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedBipartiteSpectralReduction.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceInterpolationBatch
public import PlanarHom.TypedBipartiteSpectralReduction

/-! A private-domain path compiler and finite interpolation recovery for
typed planar mixed graphs. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open PlanarHom.MatrixFamilyInterpolationMachines
open PlanarHom.PreparedSpectralRecovery
open PlanarHom.PrescribedDomains
open PlanarHom.ProductInterpolationPreparationMachines
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {C : Type} [Fintype C] [DecidableEq C]
variable {bt ut dt t dimension : ℕ}

/-- Interpolate a matrix polynomial from private-domain path queries while
retaining every original typed companion and its exact output field. -/
def supportedSpectralAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (full : Fin dt)
    (hsupport : ∀ c, c ∉ D full → ∀ d, M old c d = 0)
    (hpath : ∀ x y, B old x y → PathDomainTyping B old full x y)
    (P : Fin t → Matrix C C K)
    (a b : Fin t → K)
    (hpowers : ∀ n : ℕ, 0 < n →
      M old ^ n = ∑ i, a i ^ n • P i)
    (hzero : ∀ i, a i = 0 → b i = 0)
    (hcompat : Compatible a b) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (∑ i, b i • P i))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let transform : ℕ → MixedCode → MixedCode :=
    fun h g => g.stretchLabelDomainsLength bt old.val (ut + full.val) h
  have validT : ∀ g, EncodedGraph (appendOne B (B old)) T g →
      g.Valid (bt + 1) (ut + dt) :=
    fun _ h => (h.planarValid _ T).1
  have validS : ∀ g, EncodedGraph B T g →
      g.Valid bt (ut + dt) :=
    fun _ h => (h.planarValid B T).1
  have hquery : ∀ g, EncodedGraph (appendOne B (B old)) T g →
      ∀ n, 1 ≤ n → EncodedGraph B T (transform n g) := by
    intro g hg n _
    exact hg.stretchAppendedAuxiliary old full hpath (n - 1)
  apply certifiedInterpolationFiniteQuery basis a b bt transform
    (fp_stretchLabelDomainsLength bt old.val (ut + full.val))
    (EncodedGraph (appendOne B (B old)) T) (EncodedGraph B T)
    (totalEvaluation (appendOne M (∑ i, b i • P i))
      (extendedUnaries U D) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1)) hquery
  intro g hg
  have hq : ∀ n, 1 ≤ n →
      totalEvaluation M (extendedUnaries U D) (fun _ => (1 : K))
        (transform n g) =
      g.evaluate (validT g hg)
        (fun l => if l = Fin.last bt then M old ^ n
          else appendOne M (M old) l)
        (extendedUnaries U D) (fun _ => 1) := by
    intro n hn
    rw [replace_last_appendOne]
    rw [totalEvaluation_valid M (extendedUnaries U D) (fun _ => 1) _
      (validS _ (hquery g hg n hn))]
    have hs : ∀ c d, M old c d ≠ 0 →
        extendedUnaries U D (Fin.natAdd ut full) c = 1 := by
      intro c d hne
      have hc : c ∈ D full := by
        by_contra h
        exact hne (hsupport c h d)
      simp only [extendedUnaries, Fin.addCases_right, indicator, ite_eq_left hc]
    have hf := g.evaluate_stretchLabel_withFreshDomains_of_support
      (validT g hg) bt (n - 1) old
      (g.appended_companion_bound (validT g hg))
      (Fin.natAdd ut full) M (extendedUnaries U D) (fun _ => 1) hs
    have he := g.evaluate_stretchLabelLength_appendOne
      (validT g hg) old n hn M (extendedUnaries U D)
    exact hf.trans he
  have h := preparation_recovery_of_matrix_power_queries g (validT g hg)
    (Fin.last bt) (appendOne M (M old)) (extendedUnaries U D)
    (fun _ => 1) P (M old) a b hpowers hzero hcompat
    transform (totalEvaluation M (extendedUnaries U D) (fun _ => 1)) hq
  have hlabels :
      spectralLabels (appendOne M (M old)) (Fin.last bt) P b =
        appendOne M (∑ i, b i • P i) :=
    replace_last_appendOne M (M old) _
  rw [hlabels] at h
  rw [totalEvaluation_valid
    (appendOne M (∑ i, b i • P i)) (extendedUnaries U D)
    (fun _ => 1) g (validT g hg)]
  exact h

end PlanarHom.TypedBipartiteSpectral
