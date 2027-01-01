module

public import SymPlGH.Problem.Record.RecordFixedTree

/-!
# Reading fixed record stencils from their actual maps

The stencil coefficients are the images of coordinate basis
vectors under the supplied linear and bilinear maps. Their
costed contractions then use exactly those maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open scoped Classical BigOperators

namespace FixedRecordTables

variable {K Local Leaf Unary Binary : Type} [Field K] {width : ℕ}

local notation "V" => (Fin width → K)
/-- The `j`-th coordinate basis vector. -/
def coordinateBasis (j : Fin width) : V := Pi.single j (1 : K)

local notation "basis" => (coordinateBasis (K := K))

private theorem sum_coordinate (x : V) : (∑ j, x j • basis j) = x := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [coordinateBasis]
  · intro j _ different
    simp [coordinateBasis, Pi.single_eq_of_ne different.symm]
  · simp

variable (leaf : Leaf → Local → Fin width → K)
  (linear : Unary → Local → (Fin width → K) →ₗ[K] (Fin width → K))
  (bilinear : Binary → Local → (Fin width → K) →ₗ[K] (Fin width → K) →ₗ[K] (Fin width → K))

include leaf linear bilinear in
/-- Use the finite arrays of actual stencil map entries. -/
def fromMaps : FixedRecordTables K Local Leaf Unary Binary width where
  leaf := leaf
  unary tag p i j := linear tag p (basis j) i
  binary tag p i j k := bilinear tag p (basis j) (basis k) i

/-- The leaf table read from maps is the leaf map. -/
@[simp] theorem fromMaps_leaf (tag : Leaf) (p : Local) :
    (fromMaps leaf linear bilinear).leaf tag p = leaf tag p := rfl

/-- The record tables built from maps have the given linear map as unary map. -/
@[simp] theorem fromMaps_unaryMap (tag : Unary) (p : Local) (x : V) :
    (fromMaps leaf linear bilinear).unaryMap tag p x = linear tag p x := by
  funext i
  have expand := congrArg (fun v => linear tag p v i) (sum_coordinate x)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at expand
  calc
    _ = ∑ j, linear tag p (basis j) i * x j := rfl
    _ = ∑ j, x j * linear tag p (basis j) i := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = _ := expand

/-- The binary map of the record tables built from maps is the given bilinear map. -/
@[simp] theorem fromMaps_binaryMap (tag : Binary) (p : Local) (x y : V) :
    (fromMaps leaf linear bilinear).binaryMap tag p x y = bilinear tag p x y := by
  funext i
  change (∑ b : Fin width × Fin width, bilinear tag p (basis b.1) (basis b.2) i *
    (x b.1 * y b.2)) = bilinear tag p x y i
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, x a * (∑ b, y b * bilinear tag p (basis a) (basis b) i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, x a * bilinear tag p (basis a) y i := by
      apply Finset.sum_congr rfl
      intro a _
      have expand := congrArg (fun v => bilinear tag p (basis a) v i) (sum_coordinate y)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at expand
      rw [expand]
    _ = _ := by
      have expand := congrArg (fun v => bilinear tag p v y i) (sum_coordinate x)
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using expand

end FixedRecordTables

end SymPlGH.Record
