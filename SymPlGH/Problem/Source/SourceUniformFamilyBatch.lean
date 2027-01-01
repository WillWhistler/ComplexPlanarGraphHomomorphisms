/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedBipartiteSpectralUniform.lean`
and `PlanarHom/TypedBipartiteSpectralUniformCompiler.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.TypedBipartiteSpectralUniform
public import PlanarHom.FisherExpansionMachines

@[expose] public section

noncomputable section
/-! A dynamic matrix-family answer is realized by a single costed query.
The typed specialization stretches only the selected label and writes its
private-domain metadata into each new internal vertex. -/
namespace PlanarHom.DynamicMatrixFamilySource
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K]
variable {dimension q bt ut : ℕ}

/-- A certified one-query simulator for one dynamic matrix-family answer. -/
def familySingleQueryStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (w : Fin q → K)
    (F : ℕ → Matrix (Fin q) (Fin q) K)
    (sourceGood : ℕ × MixedCode → Prop)
    (targetGood : MixedCode → Prop)
    (transform : ℕ × MixedCode → MixedCode)
    (hfp : FP queryEncoding encoding transform)
    (hquery : ∀ p, sourceGood p → targetGood (transform p))
    (hcorrect : ∀ p, sourceGood p →
      answer M U w F p = totalEvaluation M U w (transform p)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict queryEncoding.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℕ × MixedCode // sourceGood p} => answer M U w F p.val)
      (fun g : {g : MixedCode // targetGood g} => totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    queryEncoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    sourceGood targetGood (answer M U w F) (totalEvaluation M U w)
    (fun p => [transform p]) (fun _ answers => answers.sum)
  · exact hfp.comp (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd queryEncoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro p hp g hg
    have he : g = transform p := List.mem_singleton.mp hg
    subst g
    exact hquery p hp
  · intro p hp
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    exact (hcorrect p hp).symm

end PlanarHom.DynamicMatrixFamilySource

namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q bt ut dt dimension : ℕ}

/-- Simulate the selected matrix power with a typed private-domain path,
preserving all companion signatures and the original field encoding. -/
def supportedUniformStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (privateX : Fin dt)
    (hsupport : ∀ c, c ∉ D privateX → ∀ d, M old c d = 0)
    (hpath : ∀ x y, B old x y → PathDomainTyping B old privateX x y)
    (F : ℕ → Matrix (Fin q) (Fin q) K)
    (hF : ∀ n, 1 ≤ n → ∀ x y, B old x y →
      ∀ i ∈ D x, ∀ j ∈ D y, F n i j = (M old ^ n) i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict
        DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode =>
          1 ≤ p.1 ∧ EncodedGraph (appendOne B (B old)) T p.2))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℕ × MixedCode //
          1 ≤ p.1 ∧ EncodedGraph (appendOne B (B old)) T p.2} =>
        DynamicMatrixFamilySource.answer M (extendedUnaries U D)
          (fun _ => 1) F p.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let HT := EncodedGraph (appendOne B (B old)) T
  let HS := EncodedGraph B T
  let transform : ℕ × MixedCode → MixedCode :=
    fun p => p.2.stretchLabelDomainsLength bt old.val
      (ut + privateX.val) p.1
  have validT : ∀ g, HT g → g.Valid (bt + 1) (ut + dt) :=
    fun _ h => (h.planarValid _ T).1
  have validS : ∀ g, HS g → g.Valid bt (ut + dt) :=
    fun _ h => (h.planarValid B T).1
  have hquery : ∀ g, HT g → ∀ n, 1 ≤ n → HS (transform (n,g)) :=
    fun g hg n _ => hg.stretchAppendedAuxiliary old privateX hpath (n - 1)
  have he : ∀ g (hg : HT g) n (hn : 1 ≤ n),
      (transform (n,g)).evaluate (validS _ (hquery g hg n hn)) M
        (extendedUnaries U D) (fun _ => 1) =
        g.evaluate (validT g hg) (appendOne M (F n))
          (extendedUnaries U D) (fun _ => 1) := by
    intro g hg n hn
    have hs : ∀ c d, M old c d ≠ 0 →
        extendedUnaries U D (Fin.natAdd ut privateX) c = 1 := by
      intro c d hc
      have hx : c ∈ D privateX := by
        by_contra h
        exact hc (hsupport c h d)
      simp [extendedUnaries, indicator, hx]
    have hf := g.evaluate_stretchLabel_withFreshDomains_of_support
      (validT g hg) bt (n - 1) old
      (g.appended_companion_bound (validT g hg))
      (Fin.natAdd ut privateX) M (extendedUnaries U D) (fun _ => 1) hs
    have hp := g.evaluate_stretchLabelLength_appendOne
      (validT g hg) old n hn M (extendedUnaries U D)
    apply (hf.trans hp).trans
    apply encodedGraph_evaluate_congr _ _ U (fun _ => 1)
      D (appendOne B (B old)) T ?_ g hg
    intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · intro x y hl i hi j hj
      simp only [appendOne_old]
    · intro x y hl i hi j hj
      have hlast : Fin.natAdd bt l = Fin.last bt := by
        have : l = (0 : Fin 1) := Subsingleton.elim _ _
        subst l
        exact Fin.ext (Nat.add_zero bt)
      simp only [hlast, appendOne_aux] at hl ⊢
      exact (hF n hn x y hl i hi j hj).symm
  apply DynamicMatrixFamilySource.familySingleQueryStructuredFiniteQuery
    basis M (extendedUnaries U D) (fun _ => 1) F
    (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ HT p.2) HS transform
    (fp_stretchLabelDomainsLength bt old.val (ut + privateX.val))
  · intro p hp
    exact hquery p.2 hp.2 p.1 hp.1
  · intro p hp
    rw [DynamicMatrixFamilySource.answer,
      totalEvaluation_valid (appendOne M (F p.1))
        (extendedUnaries U D) (fun _ => 1) p.2 (validT p.2 hp.2),
      totalEvaluation_valid M (extendedUnaries U D) (fun _ => 1)
        (transform p) (validS _ (hquery p.2 hp.2 p.1 hp.1))]
    exact (he p.2 hp.2 p.1 hp.1).symm

end PlanarHom.TypedBipartiteSpectral
