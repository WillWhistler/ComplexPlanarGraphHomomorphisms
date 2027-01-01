module

public import SymPlGH.Core.AffineTorusPowerRelations
public import SymPlGH.Core.SaturatedTorusPolynomialDensity
public import SymPlGH.Core.SaturatedTorusCoordinates
public import SymPlGH.Core.Finite.FiniteHadamardClosureCollision
public import SymPlGH.Core.BoundedDegreeRootsOfUnity
public import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# Finite generators for an irreducible Hadamard family

On the zero-free part, powers of the finitely many generator
tables impose exactly the saturated Laurent relations. A dense
source inside the chosen component suffices to select them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical BigOperators

variable {I J K : Type} [Field K]

/-- Read a tuple of units as affine coordinates. -/
def unitTupleValues (x : I → Kˣ) : I → K :=
  fun i => x i

/-- The unit tuples whose values lie in the affine set. -/
def unitTuplesIn (S : Set (I → K)) : Set (I → Kˣ) :=
  unitTupleValues ⁻¹' S

/-- The values of the generated unit tuples are the finite Hadamard powers of the generator values. -/
theorem unitTupleValues_image_generated [Fintype J] (u : J → I → Kˣ) :
    unitTupleValues '' (Submonoid.closure (Set.range u) : Set (I → Kˣ)) =
      finiteHadamardPowers (unitTupleValues ∘ u) := by
  have product (power : J → ℕ) (i : I) :
      ((∏ j, u j i ^ power j : Kˣ) : K) = ∏ j, (u j i : K) ^ power j := by
    change (Units.coeHom K) (∏ j, u j i ^ power j) = _
    rw [map_prod]
    simp only [map_pow, Units.coeHom_apply]
  ext x
  constructor
  · rintro ⟨a, member, rfl⟩
    obtain ⟨powers, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.mp member
    refine ⟨powers, funext fun i => ?_⟩
    simp only [unitTupleValues, Function.comp_apply, Finset.prod_apply, Pi.pow_apply]
    exact (product powers i).symm
  · rintro ⟨powers, rfl⟩
    refine ⟨∏ j, u j ^ powers j, Submonoid.mem_closure_range_iff_of_fintype.mpr ⟨powers, rfl⟩,
      funext fun i => ?_⟩
    simp only [unitTupleValues, Function.comp_apply, Finset.prod_apply, Pi.pow_apply]
    exact product powers i

variable [Fintype I]

/-- The tuples with no zero coordinate form an open set in the polynomial topology. -/
theorem isOpen_zeroFreeTuples :
    @IsOpen _ (affinePolynomialTopology I K) {x : I → K | ∀ i, x i ≠ 0} := by
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  let product : MvPolynomial I K := ∏ i, X i
  have closed : IsClosed {x : I → K | eval x product = 0} :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_zeroLocus product)
  convert closed.isOpen_compl using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, product, map_prod, eval_X,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

/-- The unit part is dense in a polynomially closed irreducible
set containing the all-ones tuple. -/
theorem polynomialClosure_unitTuplesIn (Y : Set (I → K))
    (closed : polynomialClosure Y = Y)
    (irreducible : @IsIrreducible _ (affinePolynomialTopology I K) Y) (ones : 1 ∈ Y) :
    polynomialClosure (unitTupleValues '' unitTuplesIn Y) = Y := by
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  have shape : unitTupleValues '' unitTuplesIn Y = Y ∩ {x | ∀ i, x i ≠ 0} := by
    ext x
    constructor
    · rintro ⟨u, mem, rfl⟩
      exact ⟨mem, fun i => (u i).ne_zero⟩
    · rintro ⟨mem, live⟩
      exact ⟨fun i => Units.mk0 (x i) (live i), mem, rfl⟩
  rw [shape]
  have large : Y ⊆ @closure _ (affinePolynomialTopology I K) (Y ∩ {x | ∀ i, x i ≠ 0}) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen irreducible.isPreirreducible
      isOpen_zeroFreeTuples ⟨1, ones, fun _ => one_ne_zero⟩
  rw [affinePolynomialTopology_closure_eq] at large
  refine Set.Subset.antisymm ?_ large
  calc
    _ ⊆ polynomialClosure Y := polynomialClosure_mono Set.inter_subset_left
    _ = _ := closed

/-- Finitely many powered source tuples generate an irreducible
Hadamard family when one exponent kills the source's torsion
characters. The ambient field may contain further torsion. -/
theorem exists_finite_hadamard_generators_of_uniform
    (Y R : Set (I → K)) (closed : polynomialClosure Y = Y)
    (irreducible : @IsIrreducible _ (affinePolynomialTopology I K) Y)
    (ones : 1 ∈ Y) (hadamard : ∀ x ∈ Y, ∀ y ∈ Y, x * y ∈ Y)
    (source : R ⊆ Y) (dense : Y ⊆ polynomialClosure R)
    (N : ℕ) (positive : 0 < N)
    (torsion : ∀ (e : I → ℤ) (x : I → Kˣ), unitTupleValues x ∈ R →
      IsOfFinOrder (torusCharacter e x) → torusCharacter e x ^ N = 1) :
    ∃ T : Finset (unitTuplesIn R),
      polynomialClosure (finiteHadamardPowers
        (fun a : T => unitTupleValues (a.val.val ^ N))) = Y ∧
      ∀ u : I → Kˣ, unitTupleValues u ∈ Y ↔
        ∀ e : I → ℤ, e ∈ saturatedTorusLattice (unitTuplesIn R) → torusCharacter e u = 1 := by
  let S := unitTuplesIn R
  obtain ⟨T, tests⟩ := exists_finitePowerClosure_iff_saturatedRelations_of_uniform S N positive
    (fun e powers x member => torsion e x member (powers x member))
  let u (a : T) := a.val.val ^ N
  let M := Submonoid.closure (Set.range u)
  let W := unitTupleValues '' (M : Set (I → Kˣ))
  have values : W = finiteHadamardPowers (unitTupleValues ∘ u) := unitTupleValues_image_generated u
  have within : W ⊆ Y := by
    let allowed : Submonoid (I → Kˣ) :=
      { carrier := unitTuplesIn Y
        one_mem' := ones
        mul_mem' := fun {x y} hx hy => hadamard (unitTupleValues x) hx (unitTupleValues y) hy }
    have gens : M ≤ allowed := Submonoid.closure_le.mpr (by
      rintro _ ⟨a, rfl⟩
      exact pow_mem (show a.val.val ∈ allowed from source a.val.property) _)
    exact fun _ ⟨a, mem, same⟩ => same ▸ gens mem
  have closureWithin : polynomialClosure W ⊆ Y := by
    calc
      _ ⊆ polynomialClosure Y := polynomialClosure_mono within
      _ = _ := closed
  have relations (u : I → Kˣ) (mem : unitTupleValues u ∈ Y) (e : I → ℤ)
      (inLattice : e ∈ saturatedTorusLattice S) : torusCharacter e u = 1 := by
    have sourcePower (x : I → Kˣ) (member : unitTupleValues x ∈ R) :
        torusCharacter e x ^ N = 1 :=
      torsion e x member ((mem_saturatedTorusLattice S e).mp inLattice x member)
    have componentPower (x : I → Kˣ) (member : unitTupleValues x ∈ Y) :
        torusCharacter e x ^ N = 1 :=
      torusCharacter_pow_eq_one_of_mem_polynomialClosure R e N sourcePower x (dense member)
    have h := torusCharacter_eq_of_affineIrreducible Y irreducible e positive
      componentPower u 1 mem ones
    simpa only [map_one] using h
  have eqAtUnit (u' : I → Kˣ) : unitTupleValues u' ∈ Y ↔ unitTupleValues u' ∈ polynomialClosure W := by
    refine ⟨fun mem => (tests u').mp ?_, fun mem => closureWithin mem⟩
    exact fun e h => relations u' mem e ((mem_saturatedTorusLattice S e).mpr h)
  have full : polynomialClosure W = Y := by
    refine Set.Subset.antisymm closureWithin ?_
    rw [← polynomialClosure_unitTuplesIn Y closed irreducible ones, ← polynomialClosure_idempotent W]
    apply polynomialClosure_mono
    rintro _ ⟨u', mem, rfl⟩
    exact (eqAtUnit u').mp mem
  refine ⟨T, ?_, fun u' => ⟨relations u', ?_⟩⟩
  · exact values ▸ full
  · intro all
    apply closureWithin
    exact (tests u').mp fun e h => all e ((mem_saturatedTorusLattice S e).mpr h)

variable [CharZero K] [FiniteDimensional ℚ K]

/-- In a fixed number field, finitely many powered zero-free
source tuples generate the entire irreducible Hadamard family. -/
theorem exists_finite_hadamard_generators
    (Y R : Set (I → K)) (closed : polynomialClosure Y = Y)
    (irreducible : @IsIrreducible _ (affinePolynomialTopology I K) Y)
    (ones : 1 ∈ Y) (hadamard : ∀ x ∈ Y, ∀ y ∈ Y, x * y ∈ Y)
    (source : R ⊆ Y) (dense : Y ⊆ polynomialClosure R) :
    ∃ (N : ℕ) (_ : 0 < N) (T : Finset (unitTuplesIn R)),
      polynomialClosure (finiteHadamardPowers
        (fun a : T => unitTupleValues (a.val.val ^ N))) = Y ∧
      ∀ u : I → Kˣ, unitTupleValues u ∈ Y ↔
        ∀ e : I → ℤ, e ∈ saturatedTorusLattice (unitTuplesIn R) → torusCharacter e u = 1 := by
  let N := boundedTotientCommonExponent (Module.finrank ℚ K)
  have positive : 0 < N := boundedTotientCommonExponent_pos _
  exact ⟨N, positive,
    exists_finite_hadamard_generators_of_uniform Y R closed irreducible ones hadamard source dense
      N positive (fun e x _ finite => by
        apply Units.ext
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
          rootOfUnity_pow_commonExponent_eq_one (Units.isOfFinOrder_val.mpr finite))⟩

end SymPlGH
