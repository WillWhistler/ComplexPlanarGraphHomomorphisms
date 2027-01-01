/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedBipartiteSpectralAvailability.lean`
and `PlanarHom/TypedBipartiteSpectralCompletion.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedSupportedSpectralBatch
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import PlanarHom.TypedBipartiteSpectralAvailability
public import PlanarHom.TypedBipartiteSpectralCompletion
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch

/-!
Continuous functional calculus of supported X blocks as typed structured finite queries, including
rational powers of positive definite blocks.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Classical
namespace PlanarHom.TypedBipartiteSpectral
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open PlanarHom.PrescribedDomains
open PlanarHom.SpectralFieldPresentation
open PlanarHom.SpectralAvailability
open PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact
variable {K₀ : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K₀]
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {q bt ut dt dimension : ℕ}

/-- The CFC of a supported X block is available through typed path queries
and exact field-map recovery, with every companion retained. -/
def cfcAppendStructuredFiniteQuery
    (b₀ : Module.Basis (Fin dimension) ℚ K₀)
    (M : Fin bt → Matrix (Fin q ⊕ Y) (Fin q ⊕ Y) K₀)
    (U : Fin ut → (Fin q ⊕ Y) → K₀)
    (D : Fin dt → Set (Fin q ⊕ Y))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (privateX : Fin dt)
    (hX : D privateX = Set.range Sum.inl)
    (hpath : ∀ x y, B old x y → PathDomainTyping B old privateX x y)
    (A : Matrix (Fin q) (Fin q) K₀)
    (hA : M old = zeroExtend A)
    (hC : (realMatrix A).IsHermitian)
    (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ (realMatrix A), IsAlgebraic ℚ (f x))
    (hzero : ∀ i, RealSpectralInterpolation.scalar (realMatrix A) i = 0 →
      f (RealSpectralInterpolation.scalar (realMatrix A) i) = 0)
    (hcompat : Compatible
      (RealSpectralInterpolation.scalar (realMatrix A))
      (fun i => f (RealSpectralInterpolation.scalar (realMatrix A) i))) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding (basis A hC f hf)).toFinEncoding
      (numberFieldEncoding b₀).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne (fun l i j => inclusion A f (M l i j))
            (zeroExtend (N A f)))
          (extendedUnaries (fun l i => inclusion A f (U l i)) D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let φ := inclusion A f
  let bF := basis A hC f hf
  let MF : Fin bt → Matrix (Fin q ⊕ Y) (Fin q ⊕ Y) (field A f) :=
    fun l i j => φ (M l i j)
  let UF : Fin ut → (Fin q ⊕ Y) → field A f :=
    fun l i => φ (U l i)
  have hMF : MF old = zeroExtend (sourceMatrix A f) := by
    ext (i|i) (j|j) <;> simp [MF, φ, hA, zeroExtend, sourceMatrix, Matrix.map_apply]
  have hs : ∀ c, c ∉ D privateX → ∀ d, MF old c d = 0 := by
    intro c hc d
    rw [hMF]
    rcases c with c|c
    · exact (hc (by rw [hX]; exact ⟨c, rfl⟩)).elim
    · exact zeroExtend_inr_left _ _ _
  have hp : ∀ n : ℕ, 0 < n →
      MF old ^ n = ∑ i, a A f i ^ n • zeroExtend (P A f i) := by
    intro n hn
    rw [hMF, zeroExtend_pow _ n hn, sourceMatrix_pow A hC f n,
      zeroExtend_sum_smul]
  let first := supportedSpectralAppendStructuredFiniteQuery
    bF MF UF D B T old privateX hs hpath
    (fun i => zeroExtend (P A f i)) (a A f) (b A f)
    hp (zero_lift A f hzero) (compatible_lift A f hcompat)
  have second : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding bF).toFinEncoding
      (numberFieldEncoding b₀).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation MF (extendedUnaries UF D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
    simpa only [map_one] using
      domainFieldMapStructuredFiniteQuery b₀ bF φ M U (fun _ => 1) D B T
  change StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
      (EncodedGraph (appendOne B (B old)) T))
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
    (numberFieldEncoding bF).toFinEncoding
    (numberFieldEncoding b₀).toFinEncoding
    (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
      totalEvaluation (appendOne MF (zeroExtend (N A f)))
        (extendedUnaries UF D) (fun _ => 1) g.val)
    (fun g : {g : MixedCode // EncodedGraph B T g} =>
      totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val)
  rw [N_eq_sum A f, zeroExtend_sum_smul]
  exact second.comp first


/-- The selected X block may have arbitrary unused matrix entries. The
typed value sees only entries permitted by its endpoint domains. -/
def typedCfcAppendStructuredFiniteQuery
    (b₀ : Module.Basis (Fin dimension) ℚ K₀)
    (M : Fin bt → Matrix (Fin q ⊕ Y) (Fin q ⊕ Y) K₀)
    (U : Fin ut → (Fin q ⊕ Y) → K₀)
    (D : Fin dt → Set (Fin q ⊕ Y))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (privateX : Fin dt)
    (hX : D privateX = Set.range Sum.inl)
    (hpath : ∀ x y, B old x y → PathDomainTyping B old privateX x y)
    (htype : ∀ x y, B old x y →
      D x ⊆ Set.range Sum.inl ∧ D y ⊆ Set.range Sum.inl)
    (A : Matrix (Fin q) (Fin q) K₀)
    (hblock : ∀ i j, M old (.inl i) (.inl j) = A i j)
    (hC : (realMatrix A).IsHermitian)
    (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ (realMatrix A), IsAlgebraic ℚ (f x))
    (hzero : ∀ i, RealSpectralInterpolation.scalar (realMatrix A) i = 0 →
      f (RealSpectralInterpolation.scalar (realMatrix A) i) = 0)
    (hcompat : Compatible
      (RealSpectralInterpolation.scalar (realMatrix A))
      (fun i => f (RealSpectralInterpolation.scalar (realMatrix A) i))) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding (basis A hC f hf)).toFinEncoding
      (numberFieldEncoding b₀).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne (fun l i j => inclusion A f (M l i j))
            (zeroExtend (N A f)))
          (extendedUnaries (fun l i => inclusion A f (U l i)) D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let MN := supportedContext M old A
  have hMN : MN old = zeroExtend A := supportedContext_self M old A
  have hc := supportedContext_congr M old A hblock D B htype
  let r := cfcAppendStructuredFiniteQuery b₀ MN U D B T old privateX
    hX hpath A hMN hC f hf hzero hcompat
  have hsource :
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation MN (extendedUnaries U D) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
    funext g
    exact TypedGadgetAppend.totalEvaluation_congr_on_domains b₀
      MN M U (fun _ => 1) D B T hc g.val g.property
  have htarget :
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne (fun l i j => inclusion A f (MN l i j))
            (zeroExtend (N A f)))
          (extendedUnaries (fun l i => inclusion A f (U l i)) D)
          (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne (fun l i j => inclusion A f (M l i j))
            (zeroExtend (N A f)))
          (extendedUnaries (fun l i => inclusion A f (U l i)) D)
          (fun _ => 1) g.val) := by
    funext g
    apply TypedGadgetAppend.totalEvaluation_congr_on_domains
      (basis A hC f hf) _ _ _ _ D (appendOne B (B old)) T ?_
      g.val g.property
    intro l
    refine Fin.addCases (fun l x y hl i hi j hj => ?_)
      (fun l x y hl i hi j hj => ?_) l
    · simp only [appendOne_old] at hl
      calc
        _ = (inclusion A f) (MN l i j) := congrFun (congrFun
          (appendOne_old (fun l i j => inclusion A f (MN l i j))
            (zeroExtend (N A f)) l) i) j
        _ = (inclusion A f) (M l i j) :=
          congrArg (inclusion A f) (hc l x y hl i hi j hj)
        _ = _ := (congrFun (congrFun
          (appendOne_old (fun l i j => inclusion A f (M l i j))
            (zeroExtend (N A f)) l) i) j).symm
    · have hl0 : l = (0 : Fin 1) := Subsingleton.elim _ _
      subst l
      have he : Fin.natAdd bt (0 : Fin 1) = Fin.last bt :=
        Fin.ext (Nat.add_zero bt)
      rw [he]
      calc
        _ = zeroExtend (N A f) i j := congrFun (congrFun
          (appendOne_aux (fun l i j => inclusion A f (MN l i j))
            (zeroExtend (N A f))) i) j
        _ = _ := (congrFun (congrFun
          (appendOne_aux (fun l i j => inclusion A f (M l i j))
            (zeroExtend (N A f))) i) j).symm
  rw [hsource, htarget] at r
  exact r

/-- Every rational CFC power of a positive definite X block is a costed
typed append, including the zero and negative exponents. -/
def typedRationalPowerAppendStructuredFiniteQuery
    (b₀ : Module.Basis (Fin dimension) ℚ K₀)
    (M : Fin bt → Matrix (Fin q ⊕ Y) (Fin q ⊕ Y) K₀)
    (U : Fin ut → (Fin q ⊕ Y) → K₀)
    (D : Fin dt → Set (Fin q ⊕ Y))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (old : Fin bt) (privateX : Fin dt)
    (hX : D privateX = Set.range Sum.inl)
    (hpath : ∀ x y, B old x y → PathDomainTyping B old privateX x y)
    (htype : ∀ x y, B old x y →
      D x ⊆ Set.range Sum.inl ∧ D y ⊆ Set.range Sum.inl)
    (A : Matrix (Fin q) (Fin q) K₀)
    (hblock : ∀ i j, M old (.inl i) (.inl j) = A i j)
    (hpd : (realMatrix A).PosDef)
    (r : ℚ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (B old)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding
        (basis A hpd.1 (fun z => z ^ (r : ℝ))
          (powerFunction_algebraic A hpd r))).toFinEncoding
      (numberFieldEncoding b₀).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (B old)) T g} =>
        totalEvaluation
          (appendOne
            (fun l i j => inclusion A (fun z => z ^ (r : ℝ)) (M l i j))
            (zeroExtend (N A (fun z => z ^ (r : ℝ)))))
          (extendedUnaries
            (fun l i => inclusion A (fun z => z ^ (r : ℝ)) (U l i)) D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) :=
  typedCfcAppendStructuredFiniteQuery b₀ M U D B T old privateX
    hX hpath htype A hblock hpd.1
    (fun z => z ^ (r : ℝ)) (powerFunction_algebraic A hpd r)
    (powerFunction_zero A hpd r)
    (PositiveUnaryRationalPowers.compatible_real_rpow _
      (RealSpectralInterpolation.scalar_pos _ hpd) r)

end PlanarHom.TypedBipartiteSpectral
