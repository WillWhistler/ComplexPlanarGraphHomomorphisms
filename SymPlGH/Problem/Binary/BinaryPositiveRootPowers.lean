module

public import SymPlGH.Problem.CompensatedSquareFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Statement.QbarComplexEmbedding
public import PlanarHom.BooleanPDNormalization

/-!
# Joint payment of the positive square root and its relative powers

A nonnegative placed label supplies its positive square root and
the powers divided entrywise by that root. All constants live in
one fixed overfield. The same product interpolation keeps the
original tables and their policies available for the compensated
series square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility

private theorem realProduct_hasProductMaps
    {I K : Type} [Field K] (embed : K →+* ℂ) (A B : I → K) (r : I → ℝ)
    (positive : ∀ i, 0 ≤ r i)
    (f : ℝ → ℝ) (one : f 1 = 1)
    (multiplicative : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x * y) = f x * f y)
    (source : ∀ i, embed (A i) = (r i : ℂ))
    (target : ∀ i, embed (B i) = (f (r i) : ℂ)) :
    HasProductMaps A B := by
  apply hasProductMaps_of_compatible
  have mapWord (a : I → K) (v : I → ℝ) (read : ∀ i, embed (a i) = (v i : ℂ))
      (word : List I) : embed (word.map a).prod = ((word.map v).prod : ℂ) := by
    induction word with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, read, ih, Complex.ofReal_mul]
  have mulWord (word : List I) : (word.map (fun i => f (r i))).prod = f (word.map r).prod := by
    induction word with
    | nil => simp [one]
    | cons x rest ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      exact (multiplicative _ _ (positive x)
        (List.prod_nonneg (fun y hy => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
          exact positive i))).symm
  intro xs ys _ _ _ same
  have real : (xs.map r).prod = (ys.map r).prod := by
    apply Complex.ofReal_inj.mp
    rw [← mapWord A r source xs, ← mapWord A r source ys, same]
  apply embed.injective
  rw [mapWord B _ target xs, mapWord B _ target ys, mulWord xs, mulWord ys, real]

private theorem realEntry_sqrt_isAlgebraic
    (F : ExactFieldPresentation) (value : F.K) (r : ℝ) (nonnegative : 0 ≤ r)
    (realizes : F.complexEmbedding value = (r : ℂ)) :
    IsAlgebraic ℚ (Real.sqrt r : ℂ) := by
  let : Module.Finite ℚ F.K := Module.Finite.of_basis F.planarHomBasis
  let includeReal : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have algebraic : IsAlgebraic ℚ r := by
    apply (isAlgebraic_algHom_iff includeReal includeReal.injective).mp
    change IsAlgebraic ℚ (r : ℂ)
    rw [← realizes]
    exact (Algebra.IsAlgebraic.isAlgebraic value).algHom F.complexEmbedding.toRatAlgHom
  exact (PlanarHom.BooleanPDNormalization.isAlgebraic_sqrt nonnegative algebraic).algHom includeReal

variable {q b u dt : ℕ}

/-- Divide the entrywise power by the supplied positive root.
The field inverse keeps zero entries at zero. -/
def binaryRelativeRootPower {K : Type} [Field K]
    (V root : Matrix (Fin q) (Fin q) K) (n : ℕ) : Matrix (Fin q) (Fin q) K :=
  fun i j => V i j ^ n / root i j

/-- Append the positive root and each relative power in the same
exact overfield, retaining every old binary and unary placement. -/
theorem exists_paidBinaryPositiveRootPowerFamily
    {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
    {oracle : Q → W}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (source : Fin b) (tag : Fin dt) (placed : B source tag tag)
    (r : Fin q → Fin q → ℝ) (nonnegative : ∀ i j, 0 ≤ r i j)
    (realizes : ∀ i j, F.complexEmbedding (M source i j) = (r i j : ℂ))
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (root : Matrix (Fin q) (Fin q) G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ i j, G.complexEmbedding (root i j) = (Real.sqrt (r i j) : ℂ)) ∧
      ∀ n, Nonempty (DomainProductQuery G.planarHomBasis
        (appendOne (appendOne (fun l i j => φ (M l i j)) root)
          (binaryRelativeRootPower (fun i j => φ (M source i j)) root n))
        (fun l i => φ (U l i)) (fun _ => 1)
        D (appendOne (appendOne B (fun x y => x = tag ∧ y = tag)) (fun x y => x = tag ∧ y = tag))
        T qbits wbits oracle) := by
  classical
  let I := Fin q × Fin q
  have algebraic (p : I) := realEntry_sqrt_isAlgebraic F (M source p.1 p.2)
    (r p.1 p.2) (nonnegative p.1 p.2) (realizes p.1 p.2)
  choose a evaluate using fun p => SymPlGH.Statement.qbarEmbed_surjective_on_algebraic
    SymPlGH.Bridge.qbarComplexEmbedding _ (algebraic p)
  let constants := Finset.univ.image a
  let G := F.extendFiniteQbarConstants constants
  let φ : F.K →ₐ[ℚ] G.K := F.intoExtendedQbarField constants
  let root (i j : Fin q) : G.K :=
    ⟨a (i, j), F.constant_mem_extendedQbarField constants _ (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_univ _, rfl⟩)⟩
  let M₀ : Fin b → Matrix (Fin q) (Fin q) G.K := fun l i j => φ (M l i j)
  let U₀ : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let same : Fin dt → Fin dt → Prop := fun x y => x = tag ∧ y = tag
  let M₁ := appendOne M₀ root
  let B₁ := appendOne B same
  have oldValue (i j : Fin q) : G.complexEmbedding (M₀ source i j) = (r i j : ℂ) :=
    realizes i j
  have newValue (i j : Fin q) : G.complexEmbedding (root i j) = (Real.sqrt (r i j) : ℂ) :=
    evaluate (i, j)
  have rootZero (i j : Fin q) (hz : M₀ source i j = 0) : root i j = 0 := by
    have value := oldValue i j
    rw [hz, map_zero] at value
    have zero := Complex.ofReal_eq_zero.mp value.symm
    apply G.complexEmbedding.injective
    simp [newValue, zero]
  have transport := domainFieldMapStructuredFiniteQuery F.planarHomBasis G.planarHomBasis
    φ M U (fun _ => 1) D B T
  simp only [map_one] at transport
  have payRoot := domainBinaryAppendProductStructuredFiniteQuery G.planarHomBasis
    M₀ U₀ (fun _ => 1) D B T same root source
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact placed)
    rootZero
    (realProduct_hasProductMaps G.complexEmbedding
      (fun p : I => M₀ source p.1 p.2) (fun p : I => root p.1 p.2) (fun p => r p.1 p.2)
      (fun p => nonnegative p.1 p.2)
      Real.sqrt Real.sqrt_one (fun _ _ hx _ => Real.sqrt_mul hx _)
      (fun p => oldValue p.1 p.2) (fun p => newValue p.1 p.2))
  refine ⟨G, φ, root, fun _ => rfl, newValue, ?_⟩
  intro n
  let f (x : ℝ) := x ^ n / Real.sqrt x
  let power := binaryRelativeRootPower (M₀ source) root n
  let old := Fin.castAdd 1 source
  have read : M₁ old = M₀ source := appendOne_old _ _ _
  have powerValue (i j : Fin q) : G.complexEmbedding (power i j) = (f (r i j) : ℂ) := by
    change G.complexEmbedding (M₀ source i j ^ n / root i j) = _
    rw [map_div₀, map_pow, oldValue, newValue, Complex.ofReal_div, Complex.ofReal_pow]
  have products := realProduct_hasProductMaps G.complexEmbedding
    (fun p : I => M₀ source p.1 p.2) (fun p : I => power p.1 p.2) (fun p => r p.1 p.2)
    (fun p => nonnegative p.1 p.2) f (by simp [f])
    (fun x y hx _ => by
      unfold f
      rw [mul_pow, Real.sqrt_mul hx, mul_div_mul_comm])
    (fun p => oldValue p.1 p.2) (fun p => powerValue p.1 p.2)
  have appendPower := domainBinaryAppendProductStructuredFiniteQuery G.planarHomBasis
    M₁ U₀ (fun _ => 1) D B₁ T same power old
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      simpa only [B₁, old, appendOne_old] using placed)
    (fun i j zero => by
      rw [read] at zero
      change M₀ source i j ^ n / root i j = 0
      rw [rootZero i j zero, div_zero])
    (by rw [read]; exact products)
  exact ⟨available.comp (transport.comp (payRoot.comp appendPower))⟩

end SymPlGH.TwoSorted
