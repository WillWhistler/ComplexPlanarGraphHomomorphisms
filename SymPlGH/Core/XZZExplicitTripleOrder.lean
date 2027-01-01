module

public import SymPlGH.Core.XZZPhysicalEndpointDet
public import Mathlib.Data.List.NodupEquivFin

/-!
# An explicit order for the XZZ degree-three exponent triples

The interpolation matrix originally numbers its columns with
`Fintype.equivFin` applied to a noncomputable `Fintype.ofFinite`.
The list below instead enumerates the first two exponents by two
bounded physical loops and filters on their sum. It provides the
column order that a paid query printer can actually generate.
-/

@[expose] public section

namespace SymPlGH.XZZ

/-- Row-major pairs of exponents whose sum is at most `n`. -/
def explicitDegreeThreeIndices (n : ℕ) :
    List (DegreeThreeIndex n) :=
  ((List.finRange (n + 1)).product (List.finRange (n + 1))).filterMap
    (fun pair =>
      if h : pair.1.val + pair.2.val ≤ n then some ⟨pair, h⟩ else none)

/-- Every degree-three index occurs in the explicit list. -/
theorem mem_explicitDegreeThreeIndices (n : ℕ)
    (index : DegreeThreeIndex n) :
    index ∈ explicitDegreeThreeIndices n := by
  simp only [explicitDegreeThreeIndices, List.mem_filterMap]
  refine ⟨index.val, ?_, ?_⟩
  · exact List.mem_product.mpr
      ⟨List.mem_finRange _, List.mem_finRange _⟩
  · simp [index.property]

/-- The explicit degree-three indices are distinct. -/
theorem explicitDegreeThreeIndices_nodup (n : ℕ) :
    (explicitDegreeThreeIndices n).Nodup := by
  unfold explicitDegreeThreeIndices
  apply List.Nodup.filterMap
    (l := (List.finRange (n + 1)).product (List.finRange (n + 1)))
  · intro a a' b hb hb'
    split_ifs at hb hb' <;> simp_all
    exact congrArg Subtype.val (hb.trans hb'.symm)
  · exact (List.nodup_finRange (n + 1)).product
      (List.nodup_finRange (n + 1))

/-- The concrete finite index used by the printed XZZ column list. -/
def explicitDegreeThreeEquiv (n : ℕ) :
    Fin (explicitDegreeThreeIndices n).length ≃ DegreeThreeIndex n :=
  List.Nodup.getEquivOfForallMemList
    (explicitDegreeThreeIndices n)
    (explicitDegreeThreeIndices_nodup n)
    (mem_explicitDegreeThreeIndices n)

/-- The explicit equivalence reads the explicit list. -/
@[simp] theorem explicitDegreeThreeEquiv_apply (n : ℕ)
    (i : Fin (explicitDegreeThreeIndices n).length) :
    explicitDegreeThreeEquiv n i =
      (explicitDegreeThreeIndices n).get i := rfl

/-- Turn the two free exponents back into the homogeneous triple. -/
noncomputable def degreeThreeIndexToMonomial (n : ℕ)
    (index : DegreeThreeIndex n) : DegreeThreeMonomial n := by
  let triple : Fin 3 → ℕ := fun i =>
    if i = 0 then index.val.1.val
    else if i = 1 then index.val.2.val
    else n - index.val.1.val - index.val.2.val
  refine ⟨Finsupp.equivFunOnFinite.symm triple, ?_⟩
  have hsum : index.val.1.val + index.val.2.val +
      (n - index.val.1.val - index.val.2.val) = n := by
    omega
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three, triple]
    using hsum

/-- Passing from an index to a monomial and back recovers the index. -/
@[simp] theorem monomialToDegreeThreeIndex_indexToMonomial (n : ℕ)
    (index : DegreeThreeIndex n) :
    monomialToDegreeThreeIndex n
      (degreeThreeIndexToMonomial n index) = index := by
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;>
    simp [degreeThreeIndexToMonomial,
      monomialToDegreeThreeIndex]

/-- Passing from a monomial to an index and back recovers the monomial. -/
@[simp] theorem indexToMonomial_monomialToDegreeThreeIndex (n : ℕ)
    (d : DegreeThreeMonomial n) :
    degreeThreeIndexToMonomial n
      (monomialToDegreeThreeIndex n d) = d := by
  apply monomialToDegreeThreeIndex_injective n
  simp

/-- An explicit row-major list index for the original monomial type. -/
noncomputable def explicitDegreeThreeMonomialEquiv (n : ℕ) :
    Fin (explicitDegreeThreeIndices n).length ≃
      DegreeThreeMonomial n :=
  (explicitDegreeThreeEquiv n).trans
    { toFun := degreeThreeIndexToMonomial n
      invFun := monomialToDegreeThreeIndex n
      left_inv := monomialToDegreeThreeIndex_indexToMonomial n
      right_inv := indexToMonomial_monomialToDegreeThreeIndex n }

/-- The explicit list has one entry per degree-three monomial. -/
theorem explicitDegreeThreeIndices_length (n : ℕ) :
    (explicitDegreeThreeIndices n).length =
      Fintype.card (DegreeThreeMonomial n) := by
  simpa using Fintype.card_congr
    (explicitDegreeThreeMonomialEquiv n)

/-- The actual cap matrix with columns in the explicit triple order. -/
noncomputable def explicitPhysicalEndpointRatMatrix (n : ℕ) :
    Matrix (Fin (explicitDegreeThreeIndices n).length)
      (Fin (explicitDegreeThreeIndices n).length) ℚ :=
  fun row column =>
    ∏ i : Fin 3,
      xzzCappedTransfer (row.val + 1) i ^
        (explicitDegreeThreeMonomialEquiv n column).val i

noncomputable def explicitPhysicalRowEquiv (n : ℕ) :
    Fin (explicitDegreeThreeIndices n).length ≃
      Fin (Fintype.card (DegreeThreeMonomial n)) :=
  (Fin.castOrderIso (explicitDegreeThreeIndices_length n)).toEquiv

noncomputable def explicitPhysicalColumnEquiv (n : ℕ) :
    Fin (explicitDegreeThreeIndices n).length ≃
      Fin (Fintype.card (DegreeThreeMonomial n)) :=
  (explicitDegreeThreeMonomialEquiv n).trans
    (Fintype.equivFin (DegreeThreeMonomial n))

/-- The explicit endpoint matrix is a reindexing of the physical endpoint matrix. -/
theorem explicitPhysicalEndpointRatMatrix_eq_reindex (n : ℕ) :
    explicitPhysicalEndpointRatMatrix n =
      (xzzPhysicalEndpointRatMatrix n).reindex
        (explicitPhysicalRowEquiv n).symm
        (explicitPhysicalColumnEquiv n).symm := by
  ext row column
  simp [explicitPhysicalEndpointRatMatrix,
    xzzPhysicalEndpointRatMatrix,
    explicitPhysicalRowEquiv,
    explicitPhysicalColumnEquiv, Matrix.reindex_apply]

/-- The source's actual length schedule remains nonsingular in the
computable, row-major triple order. -/
theorem explicitPhysicalEndpointRatMatrix_det_ne_zero (n : ℕ) :
    (explicitPhysicalEndpointRatMatrix n).det ≠ 0 := by
  rw [explicitPhysicalEndpointRatMatrix_eq_reindex, Matrix.det_reindex]
  exact mul_ne_zero (by simp)
    (xzzPhysicalEndpointRatMatrix_det_ne_zero n)

/-- Flatten the pairs with cycle-middle exponent zero and cross-zero
exponent zero in the same row-major order as the two-grid solver. -/
def explicitSelectedCoefficientIndices (nCycle nCross : ℕ) :
    List (Fin ((explicitDegreeThreeIndices nCycle).length *
      (explicitDegreeThreeIndices nCross).length)) :=
  (((List.finRange (explicitDegreeThreeIndices nCycle).length).product
      (List.finRange (explicitDegreeThreeIndices nCross).length)).filter
    (fun pair =>
      (explicitDegreeThreeEquiv nCycle pair.1).val.2.val = 0 ∧
      (explicitDegreeThreeEquiv nCross pair.2).val.1.val = 0)).map
    finProdFinEquiv

/-- The selected coefficient indices are distinct. -/
theorem explicitSelectedCoefficientIndices_nodup
    (nCycle nCross : ℕ) :
    (explicitSelectedCoefficientIndices nCycle nCross).Nodup := by
  unfold explicitSelectedCoefficientIndices
  exact (((List.nodup_finRange _).product
    (List.nodup_finRange _)).filter _).map finProdFinEquiv.injective

/-- An index is selected exactly when its cycle part has zero second coordinate and its cross part
    has zero first coordinate. -/
theorem mem_explicitSelectedCoefficientIndices_iff
    (nCycle nCross : ℕ)
    (index : Fin ((explicitDegreeThreeIndices nCycle).length *
      (explicitDegreeThreeIndices nCross).length)) :
    index ∈ explicitSelectedCoefficientIndices nCycle nCross ↔
      (explicitDegreeThreeEquiv nCycle
          (finProdFinEquiv.symm index).1).val.2.val = 0 ∧
      (explicitDegreeThreeEquiv nCross
          (finProdFinEquiv.symm index).2).val.1.val = 0 := by
  simp only [explicitSelectedCoefficientIndices,
    List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨pair, ⟨_, hselected⟩, rfl⟩
    simpa using hselected
  · intro hselected
    refine ⟨finProdFinEquiv.symm index, ⟨?_, ?_⟩, ?_⟩
    · exact List.mem_product.mpr
        ⟨List.mem_finRange _, List.mem_finRange _⟩
    · simpa using hselected
    · exact Equiv.apply_symm_apply _ _

end SymPlGH.XZZ
