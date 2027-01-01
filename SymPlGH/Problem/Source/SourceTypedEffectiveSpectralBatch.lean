/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedBipartiteSpectralEffective.lean`
and `PlanarHom/TypedBipartiteSpectralEffectiveCompletion.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceFixedSpectralBatch
public import SymPlGH.Problem.Source.SourceUniformFamilyBatch
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.TypedBipartiteSpectralEffective

/-! Effective spectral transfer in a typed mixed context. The sampled family,
compatibility test, and bounded Lagrange recovery use fixed exact-field
programs; every submitted path remains in the original typed palette. -/

@[expose] public section

noncomputable section
namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q bt ut dt dimension : ℕ}

/-- Compose bounded spectral sampling with the typed uniform path simulator. -/
def supportedEffectiveStructuredFiniteQuery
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
    (hFpower : ∀ n, 1 ≤ n → ∀ x y, B old x y →
      ∀ i ∈ D x, ∀ j ∈ D y, F n i j = (M old ^ n) i j)
    (N : Matrix (Fin q) (Fin q) K)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (c : Polynomial ℕ)
    (hF : FP BitEncoding.unaryNat
      ((numberFieldEncoding basis).vector (q*q))
      (fun n => binaryAlphabet (F n)))
    (hNonzero : ∀ n, n₀ ≤ n → ∀ i j, F n i j ≠ 0)
    (hSample : ∀ m, ∃ j < c.eval m,
      ExponentProductTables.CompatibleAt
        (binaryAlphabet (F (n₀ + j))) (binaryAlphabet N) m) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M N) (extendedUnaries U D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let HT := EncodedGraph (appendOne B (B old)) T
  let first := RestrictedFixedSpectralTransfer.fixedSpectralStructuredFiniteQuery
    basis M (extendedUnaries U D) (fun _ => 1) F N HT
    (fun _ h => (h.planarValid _ T).1)
    (fun g hg s => hg.parallelLabel _ T bt s)
    n₀ hn₀ c hF hNonzero hSample
  let second := supportedUniformStructuredFiniteQuery
    basis M U D B T old privateX hsupport hpath F hFpower
  exact second.comp first

end PlanarHom.TypedBipartiteSpectral
namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.EffectiveProductTransfer
open PlanarHom.SpectralFieldPresentation
open PlanarHom.ExponentProductTables
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q y bt ut dt dimension : ℕ}

/-- The X block supplies all positivity and product identities. Repeated X
entries fill unused ambient positions for the sample search. -/
def effectiveAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin (q+y)) (Fin (q+y)) K)
    (U : Fin ut → Fin (q+y) → K)
    (D : Fin dt → Set (Fin (q+y)))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (privateX : Fin dt)
    (hX : D privateX = Set.range (leftEmbedding (q:=q) (y:=y)))
    (hpath : ∀ x z, B old x z → PathDomainTyping B old privateX x z)
    (htype : ∀ x z, B old x z →
      D x ⊆ Set.range (leftEmbedding (q:=q) (y:=y)) ∧
      D z ⊆ Set.range (leftEmbedding (q:=q) (y:=y)))
    (A N : Matrix (Fin q) (Fin q) K)
    (hA : M old = zeroExtendFin A)
    (x₀ : Fin q) (hpd : (realMatrix A).PosDef)
    (hNs : ∀ i j, N i j = N j i)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hp : ∀ n, n₀ ≤ n → ∀ i j, 0 < matrixPowerRealFamily A n i j)
    (hi : ProductIdentities (matrixPowerRealFamily A)
      (fun i j => (N i j : ℝ))) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (zeroExtendFin N))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let ρ := retractLeft (y:=y) x₀
  let F := fun n => repeatEntries ρ (A ^ n)
  let N' := repeatEntries ρ N
  have hsup : ∀ c, c ∉ D privateX → ∀ d, M old c d = 0 := by
    rw [hX, hA]
    exact zeroExtendFin_support A
  have hpow : ∀ n, 1 ≤ n → ∀ x z, B old x z →
      ∀ i ∈ D x, ∀ j ∈ D z, F n i j = (M old ^ n) i j := by
    intro n hn x z hb i hi j hj
    obtain ⟨i, rfl⟩ := (htype x z hb).1 hi
    obtain ⟨j, rfl⟩ := (htype x z hb).2 hj
    rw [hA]
    exact repeatEntries_power_on_X A x₀ n (by omega) i j
  let c := spectralCandidateCount q (Nat.card (spectrum ℝ (realMatrix A)))
  have hfp : FP BitEncoding.unaryNat
      ((numberFieldEncoding basis).vector ((q+y)*(q+y)))
      (fun n => binaryAlphabet (F n)) := by
    have h := (SpectralPowerEvaluationMachines.fp_matrixPowers
      basis A hpd.1).comp (fp_repeatEntries basis ρ)
    exact h.congr (fun n => (binaryAlphabet_repeatEntries ρ (A ^ n)).symm)
  have hnz : ∀ n, n₀ ≤ n → ∀ i j, F n i j ≠ 0 := by
    intro n hn i j hz
    have hpos := hp n hn (ρ i) (ρ j)
    rw [← matrixPowerFamily_coe A hpd.1] at hpos
    change (A ^ n) (ρ i) (ρ j) = 0 at hz
    rw [hz] at hpos
    exact lt_irrefl 0 hpos
  have hs : ∀ m, ∃ j < c.eval m,
      CompatibleAt (binaryAlphabet (F (n₀+j))) (binaryAlphabet N') m := by
    intro m
    obtain ⟨j,hj,hc⟩ := spectral_samples A N hpd n₀ hNs hi m
    refine ⟨j,hj,?_⟩
    rw [binaryAlphabet_repeatEntries, binaryAlphabet_repeatEntries]
    exact compatibleAt_comp _ _ _ m hc
  let reduction := supportedEffectiveStructuredFiniteQuery
    basis M U D B T old privateX hsup hpath F hpow N' n₀ hn₀ c hfp hnz hs
  have hsource :
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M N') (extendedUnaries U D)
          (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (zeroExtendFin N))
          (extendedUnaries U D) (fun _ => 1) g.val) := by
    funext g
    apply TypedGadgetAppend.totalEvaluation_congr_on_domains
      basis _ _ U (fun _ => 1) D (appendOne B (B old)) T ?_
      g.val g.property
    intro l
    refine Fin.addCases (fun l x z hb i hi j hj => ?_)
      (fun l x z hb i hi j hj => ?_) l
    · simp only [appendOne, Fin.addCases_left]
    · have hl0 : l = (0 : Fin 1) := Subsingleton.elim _ _
      subst l
      have he : Fin.natAdd bt (0 : Fin 1) = Fin.last bt :=
        Fin.ext (Nat.add_zero bt)
      simp only [he, appendOne_aux] at hb ⊢
      obtain ⟨i, rfl⟩ := (htype x z hb).1 hi
      obtain ⟨j, rfl⟩ := (htype x z hb).2 hj
      simp [N', repeatEntries, ρ]
  exact reduction.changeSemantics hsource rfl

end PlanarHom.TypedBipartiteSpectral

namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.EffectiveProductTransfer
open PlanarHom.SpectralFieldPresentation
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q y bt ut dt dimension : ℕ}

/-- Entries of the selected label outside its permitted X endpoints are
irrelevant to every typed query and to the target value. -/
def typedEffectiveAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin (q+y)) (Fin (q+y)) K)
    (U : Fin ut → Fin (q+y) → K)
    (D : Fin dt → Set (Fin (q+y)))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (privateX : Fin dt)
    (hX : D privateX = Set.range (leftEmbedding (q:=q) (y:=y)))
    (hpath : ∀ x z, B old x z → PathDomainTyping B old privateX x z)
    (htype : ∀ x z, B old x z →
      D x ⊆ Set.range (leftEmbedding (q:=q) (y:=y)) ∧
      D z ⊆ Set.range (leftEmbedding (q:=q) (y:=y)))
    (A N : Matrix (Fin q) (Fin q) K)
    (hblock : ∀ i j, M old (leftEmbedding i) (leftEmbedding j) = A i j)
    (x₀ : Fin q) (hpd : (realMatrix A).PosDef)
    (hNs : ∀ i j, N i j = N j i)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hp : ∀ n, n₀ ≤ n → ∀ i j, 0 < matrixPowerRealFamily A n i j)
    (hi : ProductIdentities (matrixPowerRealFamily A)
      (fun i j => (N i j : ℝ))) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (zeroExtendFin N))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let MN : Fin bt → Matrix (Fin (q+y)) (Fin (q+y)) K :=
    fun l => if l = old then zeroExtendFin A else M l
  have hMN : MN old = zeroExtendFin A := by simp [MN]
  have hc : ∀ l x z, B l x z →
      ∀ i ∈ D x, ∀ j ∈ D z, MN l i j = M l i j := by
    intro l x z hl i hi j hj
    by_cases he : l = old
    · subst l
      obtain ⟨i, rfl⟩ := (htype x z hl).1 hi
      obtain ⟨j, rfl⟩ := (htype x z hl).2 hj
      simpa [MN] using (hblock i j).symm
    · simp [MN, he]
  let reduction := effectiveAppendStructuredFiniteQuery
    basis MN U D B T old privateX hX hpath htype
    A N hMN x₀ hpd hNs n₀ hn₀ hp hi
  have hbase :
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation MN (extendedUnaries U D) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
    funext g
    exact TypedGadgetAppend.totalEvaluation_congr_on_domains
      basis MN M U (fun _ => 1) D B T hc g.val g.property
  have hsource :
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne MN (zeroExtendFin N))
          (extendedUnaries U D) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation (appendOne M (zeroExtendFin N))
          (extendedUnaries U D) (fun _ => 1) g.val) := by
    funext g
    apply TypedGadgetAppend.totalEvaluation_congr_on_domains
      basis _ _ U (fun _ => 1) D (appendOne B (B old)) T ?_
      g.val g.property
    intro l
    refine Fin.addCases (fun l x z hl i hi j hj => ?_)
      (fun l x z hl i hi j hj => ?_) l
    · simp only [appendOne_old] at hl
      calc
        _ = MN l i j := congrFun (congrFun
          (appendOne_old MN (zeroExtendFin N) l) i) j
        _ = M l i j := hc l x z hl i hi j hj
        _ = _ := (congrFun (congrFun
          (appendOne_old M (zeroExtendFin N) l) i) j).symm
    · have hl0 : l = (0 : Fin 1) := Subsingleton.elim _ _
      subst l
      have he : Fin.natAdd bt (0 : Fin 1) = Fin.last bt :=
        Fin.ext (Nat.add_zero bt)
      rw [he]
      simp only [appendOne_aux]
  exact reduction.changeSemantics hsource hbase

end PlanarHom.TypedBipartiteSpectral
