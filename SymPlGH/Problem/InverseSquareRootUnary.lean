module

public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Statement.QbarComplexEmbedding
public import PlanarHom.BooleanPDNormalization

/-!
# A paid positive inverse-square-root unary

The positive real square root is multiplicative on nonnegative
entries. An exact common extension stores its inverses, including
zero. This allows all original labels and their placement policies
to remain available through unary interpolation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact

private theorem mapProduct_of_realEntries
    {I K : Type} [Field K] (embed : K →+* ℂ) (u : I → K) (r : I → ℝ)
    (realizes : ∀ i, embed (u i) = (r i : ℂ)) (xs : List I) :
    embed (xs.map u).prod = ((xs.map r).prod : ℂ) := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons, List.prod_cons, map_mul, realizes, ih,
      Complex.ofReal_mul]

private theorem inverseSquareRoot_listProd
    {I : Type} (r : I → ℝ) (nonnegative : ∀ i, 0 ≤ r i) (xs : List I) :
    (xs.map (fun i => (Real.sqrt (r i))⁻¹)).prod = (Real.sqrt (xs.map r).prod)⁻¹ := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Real.sqrt_mul (nonnegative i), mul_inv_rev]
    exact mul_comm _ _

/-- The positive inverse square root respects all product collisions
of a nonnegative source unary, including arbitrary repeated uses. -/
theorem inverseSquareRoot_hasProductMaps
    {I K : Type} [Field K] (embed : K →+* ℂ) (u v : I → K) (r : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ r i)
    (source : ∀ i, embed (u i) = (r i : ℂ))
    (target : ∀ i, embed (v i) = (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ)) :
    HasProductMaps u v := by
  apply hasProductMaps_of_compatible
  intro xs ys _ _ _ equal
  have same : (xs.map r).prod = (ys.map r).prod := by
    apply Complex.ofReal_inj.mp
    rw [← mapProduct_of_realEntries embed u r source xs,
      ← mapProduct_of_realEntries embed u r source ys, equal]
  apply embed.injective
  rw [mapProduct_of_realEntries embed v _ target xs, mapProduct_of_realEntries embed v _ target ys,
    inverseSquareRoot_listProd r nonnegative xs, inverseSquareRoot_listProd r nonnegative ys, same]

private theorem complexRealEntry_inverseSquareRoot_isAlgebraic
    (F : ExactFieldPresentation) (v : F.K) (r : ℝ) (nonnegative : 0 ≤ r)
    (realizes : F.complexEmbedding v = (r : ℂ)) :
    IsAlgebraic ℚ (((Real.sqrt r)⁻¹ : ℝ) : ℂ) := by
  let : Module.Finite ℚ F.K := Module.Finite.of_basis F.planarHomBasis
  let includeReal : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have algebraic : IsAlgebraic ℚ r := by
    apply (isAlgebraic_algHom_iff includeReal includeReal.injective).mp
    change IsAlgebraic ℚ (r : ℂ)
    rw [← realizes]
    exact (Algebra.IsAlgebraic.isAlgebraic v).algHom F.complexEmbedding.toRatAlgHom
  exact (PlanarHom.BooleanPDNormalization.isAlgebraic_sqrt nonnegative algebraic).inv.algHom
    includeReal

variable {q b u dt : ℕ}

/-- Append an exact inverse-square-root unary in a common extension
of a paid prescribed-domain language. The old unary policy is used
for every new occurrence. -/
theorem exists_paidInverseSquareRootUnary
    {OracleInput OracleValue : Type}
    {inputBits : SymPlGH.BitEncoding OracleInput} {valueBits : SymPlGH.BitEncoding OracleValue}
    {oracle : OracleInput → OracleValue}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin u) (r : Fin q → ℝ) (nonnegative : ∀ i, 0 ≤ r i)
    (realizes : ∀ i, F.complexEmbedding (U old i) = (r i : ℂ))
    (available : DomainProductQuery F.planarHomBasis M U w D B T inputBits valueBits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (v : Fin q → G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ i, G.complexEmbedding (v i) = (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis
        (fun l i j => φ (M l i j)) (appendOne (fun l i => φ (U l i)) v)
        (fun i => φ (w i)) D B (appendOne T (T old)) inputBits valueBits oracle) := by
  classical
  have algebraic (i : Fin q) := complexRealEntry_inverseSquareRoot_isAlgebraic
    F (U old i) (r i) (nonnegative i) (realizes i)
  choose z hz using fun i => SymPlGH.Statement.qbarEmbed_surjective_on_algebraic
    SymPlGH.Bridge.qbarComplexEmbedding _ (algebraic i)
  let constants := Finset.univ.image z
  let G := F.extendFiniteQbarConstants constants
  let φ := F.intoExtendedQbarField constants
  let v (i : Fin q) : G.K := ⟨z i, F.constant_mem_extendedQbarField constants _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  have evaluate (i : Fin q) : G.complexEmbedding (v i) = (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) :=
    hz i
  have oldValue (i : Fin q) : G.complexEmbedding (φ (U old i)) = (r i : ℂ) :=
    realizes i
  let M' : Fin b → Matrix (Fin q) (Fin q) G.K := fun l i j => φ (M l i j)
  let U' : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let w' : Fin q → G.K := fun i => φ (w i)
  have preservesZero (i : Fin q) (zero : U' old i = 0) : v i = 0 := by
    have hsource := oldValue i
    change G.complexEmbedding (U' old i) = (r i : ℂ) at hsource
    rw [zero, map_zero] at hsource
    have zr : r i = 0 := Complex.ofReal_eq_zero.mp hsource.symm
    apply G.complexEmbedding.injective
    simp [evaluate i, zr]
  let extend := domainFieldMapStructuredFiniteQuery F.planarHomBasis G.planarHomBasis
    φ M U w D B T
  let root := domainUnaryAppendProductStructuredFiniteQuery G.planarHomBasis M' U' w'
    D B T (T old) v old (fun _ h => h) preservesZero
    (inverseSquareRoot_hasProductMaps G.complexEmbedding (U' old) v r nonnegative
      oldValue evaluate)
  exact ⟨G, φ, v, fun _ => rfl, evaluate, ⟨available.comp (extend.comp root)⟩⟩

end SymPlGH.TwoSorted
