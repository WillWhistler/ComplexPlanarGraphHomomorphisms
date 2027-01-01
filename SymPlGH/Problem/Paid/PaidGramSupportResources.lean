module

public import SymPlGH.Problem.Paid.PaidNormalizedOriginalGram
public import SymPlGH.Problem.Twin.TwinIndicatorInterpolation

/-!
# Joint payment of the Gram modulus and proportional-class indicator

The entrywise squared modulus is readable from products of Hermitian
entries. It is nonnegative and contracting, so products of modulus
entries also detect when every factor is one. Both exact product
interpolations keep the original Gram and the rest of the palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {X Y K : Type} [Field K]

/-- The squared-modulus table when the complex image of the source is
Hermitian. Its entries lie in the source field. -/
def gramModulusSquare (H : Matrix X X K) : Matrix X X K :=
  fun i j => H i j * H j i

/-- Select the unit entries of the modulus table. -/
def gramUnitIndicator (V : Matrix X X K) : Matrix X X K := by
  classical
  exact fun i j => if V i j = 1 then 1 else 0

/-- For a Hermitian table, the squared moduli of its entries have product maps over the entries. -/
theorem gramModulusSquare_hasProductMaps (H : Matrix X X K) (embed : K →+* ℂ)
    (hermitian : ∀ i j, embed (H j i) = star (embed (H i j))) :
    HasProductMaps (fun p : X × X => H p.1 p.2)
      (fun p : X × X => gramModulusSquare H p.1 p.2) := by
  apply hasProductMaps_of_compatible
  let A : X × X → K := fun p => H p.1 p.2
  let B : X × X → K := fun p => gramModulusSquare H p.1 p.2
  have product (xs : List (X × X)) :
      embed (xs.map B).prod = embed (xs.map A).prod * star (embed (xs.map A).prod) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have factor : embed (B p) = embed (A p) * star (embed (A p)) := by
        change embed (H p.1 p.2 * H p.2 p.1) = _
        rw [map_mul, hermitian p.1 p.2]
      simp only [List.map_cons, List.prod_cons, map_mul, ih, factor, star_mul]
      ac_rfl
  intro xs ys _ _ _ same
  change (xs.map B).prod = (ys.map B).prod
  apply embed.injective
  rw [product xs, product ys, show (xs.map A).prod = (ys.map A).prod from same]

variable [Fintype Y]

theorem normalizedGram_conjugate (A : Matrix X Y ℂ)
    (H : Matrix X X K) (embed : K →+* ℂ)
    (evaluate : ∀ i j, embed (H i j) = unitNormalizedRowGram A i j) (i j : X) :
    embed (H j i) = star (embed (H i j)) := by
  rw [evaluate, evaluate]
  exact ((unitNormalizedRowGram_hermitian A).apply j i).symm

/-- The Gram modulus square embeds as the squared modulus of the normalized row Gram. -/
theorem embed_gramModulusSquare_eq (A : Matrix X Y ℂ) (H : Matrix X X K)
    (embed : K →+* ℂ) (evaluate : ∀ i j, embed (H i j) = unitNormalizedRowGram A i j)
    (i j : X) :
    embed (gramModulusSquare H i j) = ((‖unitNormalizedRowGram A i j‖ ^ 2 : ℝ) : ℂ) := by
  change embed (H i j * H j i) = _
  rw [map_mul, normalizedGram_conjugate A H embed evaluate i j, evaluate]
  simpa only [Complex.star_def, Complex.ofReal_pow] using
    Complex.mul_conj' (unitNormalizedRowGram A i j)

/-- The normalized Gram is still contracting when the ambient type
contains a row that is zero on the chosen column domain. -/
theorem unitNormalizedRowGram_norm_sq_le_one_total (A : Matrix X Y ℂ) (i j : X) :
    ‖unitNormalizedRowGram A i j‖ ^ 2 ≤ 1 := by
  classical
  have rowZero (x : X) (dead : ¬ ∃ a : Y, A x a ≠ 0) (a : Y) :
      unitNormalizedRows A x a = 0 := by
    have zero : A x a = 0 := not_ne_iff.mp (fun h => dead ⟨a, h⟩)
    simp only [unitNormalizedRows, zero, mul_zero]
  by_cases left : ∃ a : Y, A i a ≠ 0
  · by_cases right : ∃ a : Y, A j a ≠ 0
    · exact unitNormalizedRowGram_norm_sq_le_one A i j left right
    · simp [unitNormalizedRowGram, Matrix.mul_apply, rowZero j right]
  · simp [unitNormalizedRowGram, Matrix.mul_apply, rowZero i left]

/-- If `H` evaluates to the unit normalized row Gram matrix of `A`, its unit indicator at two
    nonzero rows is 1 when the rows are proportional and 0 otherwise. -/
theorem gramUnitIndicator_eq_of_live (A : Matrix X Y ℂ) (H : Matrix X X K)
    (embed : K →+* ℂ) (evaluate : ∀ i j, embed (H i j) = unitNormalizedRowGram A i j)
    (i j : X) (hi : ∃ a : Y, A i a ≠ 0) (hj : ∃ a : Y, A j a ≠ 0) :
    gramUnitIndicator (gramModulusSquare H) i j =
      haveI := Classical.propDecidable (FlatRowsProportional A i j)
      if FlatRowsProportional A i j then 1 else 0 := by
  classical
  have unit : gramModulusSquare H i j = 1 ↔ FlatRowsProportional A i j := by
    rw [← embed.injective.eq_iff, map_one, embed_gramModulusSquare_eq A H embed evaluate,
      ← Complex.ofReal_one, Complex.ofReal_inj, ← unitNormalizedRowGram_norm_eq_one_iff A i j hi hj]
    constructor
    · intro h
      apply (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp
      simpa only [pow_two, mul_one] using h
    · intro h
      rw [h, one_pow]
  simp only [gramUnitIndicator, unit]

theorem normalizedGram_unitIndicator_hasProductMaps (A : Matrix X Y ℂ)
    (H : Matrix X X K) (embed : K →+* ℂ)
    (evaluate : ∀ i j, embed (H i j) = unitNormalizedRowGram A i j) :
    HasProductMaps (fun p : X × X => gramModulusSquare H p.1 p.2)
      (fun p : X × X => gramUnitIndicator (gramModulusSquare H) p.1 p.2) := by
  let size : K →* NNReal := {
    toFun x := ‖embed x‖₊
    map_one' := by simp
    map_mul' x y := by simp only [map_mul, nnNorm_mul] }
  have absValue (i j : X) :
      ((size (gramModulusSquare H i j) : NNReal) : ℝ) = ‖unitNormalizedRowGram A i j‖ ^ 2 := by
    change ‖embed (gramModulusSquare H i j)‖ = _
    rw [embed_gramModulusSquare_eq A H embed evaluate, Complex.norm_of_nonneg (sq_nonneg _)]
  have bound (p : X × X) : size (gramModulusSquare H p.1 p.2) ≤ 1 := by
    have h := unitNormalizedRowGram_norm_sq_le_one_total A p.1 p.2
    rw [← absValue] at h
    exact_mod_cast h
  have detect (p : X × X) (unit : size (gramModulusSquare H p.1 p.2) = 1) :
      gramModulusSquare H p.1 p.2 = 1 := by
    have real : ‖unitNormalizedRowGram A p.1 p.2‖ ^ 2 = 1 := by
      rw [← absValue, unit, NNReal.coe_one]
    apply embed.injective
    rw [map_one, embed_gramModulusSquare_eq A H embed evaluate, real, Complex.ofReal_one]
  exact SymPlGH.GHStatement.hasProductMaps_unitIndicator _
    (SymPlGH.GHStatement.unitProduct_of_contracting_monoidHom _ size bound detect)

variable {q b u dt dimension : ℕ} [Algebra ℚ K]

/-- Keep the Gram and add both its squared modulus and its proportional-class
indicator at the chosen row placement. One exact finite-query reduction
supports arbitrary mixtures of the resulting labels. -/
def gramModulusAndIndicatorAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (gram : Fin b) (rowTag : Fin dt) (placed : B gram rowTag rowTag)
    (A : Matrix (Fin q) Y ℂ) (embed : K →+* ℂ)
    (evaluate : ∀ i j, embed (M gram i j) = unitNormalizedRowGram A i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne (appendOne B (fun x y => x = rowTag ∧ y = rowTag))
          (fun x y => x = rowTag ∧ y = rowTag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode //
        EncodedGraph (appendOne (appendOne B (fun x y => x = rowTag ∧ y = rowTag))
          (fun x y => x = rowTag ∧ y = rowTag)) T g} =>
        totalEvaluation (appendOne (appendOne M (gramModulusSquare (M gram)))
          (gramUnitIndicator (gramModulusSquare (M gram))))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let same : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let V := gramModulusSquare (M gram)
  let M' := appendOne M V
  let B' := appendOne B same
  have addV := domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1) D B T
    same V gram
    (fun x y legal => by
      obtain ⟨rfl, rfl⟩ := legal
      exact placed)
    (fun i j zero => by simp only [V, gramModulusSquare, zero, zero_mul])
    (gramModulusSquare_hasProductMaps (M gram) embed (normalizedGram_conjugate A _ _ evaluate))
  have read : M' (Fin.last b) = V := appendOne_aux _ _
  have appendIndicator : ∀ x y, same x y → B' (Fin.last b) x y := by
    rw [show B' (Fin.last b) = same from appendOne_aux _ _]
    exact fun _ _ h => h
  have zeroIndicator (i j : Fin q) (zero : M' (Fin.last b) i j = 0) :
      gramUnitIndicator V i j = 0 := by
    rw [read] at zero
    simp [gramUnitIndicator, zero]
  have products : HasProductMaps (fun p : Fin q × Fin q => M' (Fin.last b) p.1 p.2)
      (fun p : Fin q × Fin q => gramUnitIndicator V p.1 p.2) := by
    rw [read]
    exact normalizedGram_unitIndicator_hasProductMaps A (M gram) embed evaluate
  have addIndicator := domainBinaryAppendProductStructuredFiniteQuery basis
    M' U (fun _ => 1) D B' T same (gramUnitIndicator V) (Fin.last b)
    appendIndicator zeroIndicator products
  exact addV.comp addIndicator

end SymPlGH.TwoSorted
