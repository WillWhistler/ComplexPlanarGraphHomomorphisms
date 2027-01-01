module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantDegrees
public import SymPlGH.Problem.TwoSorted.TwoSortedHadamardExactField

/-!
# The two-primary mark pendant

The first path tests equality of the retained colour by inverse Hadamard
orthogonality. The second path corrects the grade without restricting
the discarded colour. The two periods of the chart have different
roles: the core entries can have the smaller period, while the powered
gauges and all pendant degrees use the joint two-primary period.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

noncomputable section

/-- The CRT-powered block in the supplied row and column numbering. The
first coordinates are summed out by the pendant. -/
structure TwoPrimaryPoweredBlock {K : Type} [Field K] {q : ℕ}
    (m n period : ℕ) (block : Fin q → Fin q → K) where
  rowNumber : Fin q ≃ Fin m × Fin n
  columnNumber : Fin q ≃ Fin m × Fin n
  core : Fin n → Fin n → K
  leftGauge : Fin q → K
  rightGauge : Fin q → K
  read : ∀ i j, block i j =
    leftGauge i * core (rowNumber i).2 (columnNumber j).2 * rightGauge j
  leftRoot : ∀ i, leftGauge i ^ period = 1
  rightRoot : ∀ i, rightGauge i ^ period = 1
  coreRoot : ∀ x y, core x y ^ period = 1
  rowGram : ∀ x y, (∑ z, core x z * (core y z)⁻¹) = scaledEqualityConnector (n : K) x y
  columnGram : ∀ x y, (∑ z, core z x * (core z y)⁻¹) = scaledEqualityConnector (n : K) x y

namespace TwoPrimaryPoweredBlock

variable {K : Type} [Field K] {q m n period : ℕ} {block : Fin q → Fin q → K}
variable (D : TwoPrimaryPoweredBlock m n period block)

/-- Lift the original entry period to the larger two-primary period.
The exact Gram identities only need the supplied complex Hadamard
certificate on the retained core. -/
def ofHadamard (rowNumber columnNumber : Fin q ≃ Fin m × Fin n)
    (core : Fin n → Fin n → K) (leftGauge rightGauge : Fin q → K)
    (read : ∀ i j, block i j =
      leftGauge i * core (rowNumber i).2 (columnNumber j).2 * rightGauge j)
    (leftRoot : ∀ i, leftGauge i ^ period = 1)
    (rightRoot : ∀ i, rightGauge i ^ period = 1)
    {entryPeriod : ℕ} (divides : entryPeriod ∣ period)
    (coreRoot : ∀ x y, core x y ^ entryPeriod = 1)
    (embedding : K →+* ℂ)
    (hadamard : Matrix.IsHadamard fun x y => embedding (core x y)) :
    TwoPrimaryPoweredBlock m n period block where
  rowNumber := rowNumber
  columnNumber := columnNumber
  core := core
  leftGauge := leftGauge
  rightGauge := rightGauge
  read := read
  leftRoot := leftRoot
  rightRoot := rightRoot
  coreRoot x y := by
    obtain ⟨r, equal⟩ := divides
    rw [equal,pow_mul,coreRoot,one_pow]
  rowGram x y := by
    simpa only [Fintype.card_fin] using
      exact_inverse_row_orthogonality_of_hadamard core embedding hadamard x y
  columnGram x y := by
    simpa only [Fintype.card_fin] using
      exact_inverse_column_orthogonality_of_hadamard core embedding hadamard x y

/-- The same construction on the other shore uses column orthogonality. -/
def swap : TwoPrimaryPoweredBlock m n period (Function.swap block) where
  rowNumber := D.columnNumber
  columnNumber := D.rowNumber
  core := Function.swap D.core
  leftGauge := D.rightGauge
  rightGauge := D.leftGauge
  read i j := by
    rw [Function.swap, D.read]
    dsimp [Function.swap]
    ring
  leftRoot := D.rightRoot
  rightRoot := D.leftRoot
  coreRoot x y := D.coreRoot y x
  rowGram := D.columnGram
  columnGram := D.rowGram

/-- Use the same numbered domain for the two choices of root shore. -/
def onShore (side : Bool) : TwoPrimaryPoweredBlock m n period (ProductPendant.shoreBlock block side) :=
  match side with
  | false => D
  | true => D.swap

/-- The colour count of a powered block is the product of its two factor sizes. -/
theorem card_eq (H : TwoPrimaryPoweredBlock m n period block) : q = m * n := by
  simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr H.columnNumber

private theorem path_factor (width : ℕ) (bound : width ≤ period) (i j : Fin q) :
    bundledPathTable block width (period - width) i j =
      (m : K) * (D.leftGauge i ^ width * D.leftGauge j ^ (period - width)) *
        bundledPathTable D.core width (period - width) (D.rowNumber i).2 (D.rowNumber j).2 := by
  let row (u : Fin n) :=
    D.core (D.rowNumber i).2 u ^ width * D.core (D.rowNumber j).2 u ^ (period - width)
  let phase := D.leftGauge i ^ width * D.leftGauge j ^ (period - width)
  have term (t : Fin q) :
      block i t ^ width * block j t ^ (period - width) = phase * row (D.columnNumber t).2 := by
    rw [D.read i t,D.read j t]
    dsimp [phase,row]
    simp only [mul_pow]
    calc
      _ = (D.leftGauge i ^ width * D.leftGauge j ^ (period - width)) *
          (D.core (D.rowNumber i).2 (D.columnNumber t).2 ^ width *
            D.core (D.rowNumber j).2 (D.columnNumber t).2 ^ (period - width)) *
          (D.rightGauge t ^ width * D.rightGauge t ^ (period - width)) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le bound,D.rightRoot,mul_one]
  calc
    _ = ∑ t : Fin q, phase * row (D.columnNumber t).2 := Finset.sum_congr rfl (fun u _ => term u)
    _ = ∑ t : Fin m × Fin n, phase * row t.2 :=
      D.columnNumber.sum_comp (fun t => phase * row t.2)
    _ = _ := by
      change (∑ t : Fin m × Fin n, phase * row t.2) = (m : K) * phase * (∑ u, row u)
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      rw [mul_left_comm]

/-- The complementary two-edge bundle reads equality of the
retained colour with the displayed phases at the two ports. -/
theorem firstPath (positive : 0 < period) (i j : Fin q) :
    bundledPathTable block 1 (period - 1) i j =
      (D.leftGauge i * D.leftGauge j ^ (period - 1)) *
        scaledEqualityConnector (q : K) (D.rowNumber i).2 (D.rowNumber j).2 := by
  rw [D.path_factor 1 positive]
  have inner :
      bundledPathTable D.core 1 (period - 1) (D.rowNumber i).2 (D.rowNumber j).2 =
        scaledEqualityConnector (n : K) (D.rowNumber i).2 (D.rowNumber j).2 := by
    simpa only [bundledPathTable, parallelPathConnector, pow_one] using
      parallelPathConnector_eq_scaledEquality D.core period positive D.coreRoot (n : K)
        D.rowGram (D.rowNumber i).2 (D.rowNumber j).2
  have count : (q : K) = (m : K) * (n : K) :=
    (congrArg (fun k : ℕ => (k : K)) D.card_eq).trans (Nat.cast_mul _ _)
  rw [inner,count]
  by_cases eqColor : (D.rowNumber i).2 = (D.rowNumber j).2 <;>
    simp only [scaledEqualityConnector, eqColor, ite_true, ite_false, pow_one, mul_zero]
  ring

private theorem secondPath (width : ℕ) (bound : width ≤ period) {i j : Fin q}
    (eqColor : (D.rowNumber i).2 = (D.rowNumber j).2) :
    bundledPathTable block width (period - width) i j =
      (q : K) * (D.leftGauge i ^ width * D.leftGauge j ^ (period - width)) := by
  have count : (q : K) = (m : K) * (n : K) :=
    (congrArg (fun k : ℕ => (k : K)) D.card_eq).trans (Nat.cast_mul _ _)
  rw [D.path_factor width bound, eqColor,
    bundledPathTable_diag D.core D.coreRoot (Nat.add_sub_of_le bound), count]
  simp only [Fintype.card_fin]
  ring

private theorem path_product_eq (positive : 0 < period) (grade : ℕ) (i j : Fin q) :
    bundledPathTable block 1 (period-1) i j *
      bundledPathTable block (TwoPrimaryPendant.front period grade)
        (period - TwoPrimaryPendant.front period grade) i j =
      if (D.rowNumber i).2 = (D.rowNumber j).2 then
        (q : K)^2 * D.leftGauge i ^ (1 + TwoPrimaryPendant.front period grade) *
          D.leftGauge j ^ grade
      else 0 := by
  let width := TwoPrimaryPendant.front period grade
  rw [D.firstPath positive]
  by_cases eqColor : (D.rowNumber i).2 = (D.rowNumber j).2
  · rw [ite_eq_left eqColor, D.secondPath width (TwoPrimaryPendant.front_le period grade) eqColor]
    simp only [scaledEqualityConnector, eqColor, ite_true]
    have clone : D.leftGauge j ^ ((period - 1) + (period - width)) = D.leftGauge j ^ grade :=
      pow_eq_pow_of_modEq (TwoPrimaryPendant.cloneDegree_modEq positive grade) (D.leftRoot j)
    rw [← clone, pow_add, pow_add, pow_one]
    ring
  · simp [scaledEqualityConnector, eqColor]

/-- The powered clone field induces one field on the retained colour.
The literal support on discarded colours is counted independently
for this occurrence. -/
theorem markPendant_read (positive : 0 < period) (grade : ℕ) (support : Finset (Fin m))
    (weight : Fin q → K) (field phase : Fin n → K)
    (fieldRead : ∀ a x,
      weight (D.rowNumber.symm (a,x)) * D.leftGauge (D.rowNumber.symm (a,x)) ^ grade =
        if a ∈ support then field x * phase x ^ grade else 0)
    (root : Fin q) :
    (∑ clone, weight clone * bundledPathTable block 1 (period-1) root clone *
      bundledPathTable block (TwoPrimaryPendant.front period grade)
        (period - TwoPrimaryPendant.front period grade) root clone) =
      ((q : K)^2 * (support.card : K)) * D.leftGauge root ^ (1 + TwoPrimaryPendant.front period grade) *
        (field (D.rowNumber root).2 * phase (D.rowNumber root).2 ^ grade) := by
  let width := TwoPrimaryPendant.front period grade
  let rootPhase := (q : K)^2 * D.leftGauge root ^ (1 + width)
  let x₀ := (D.rowNumber root).2
  let term (c : Fin q) := if x₀ = (D.rowNumber c).2 then
    rootPhase * (weight c * D.leftGauge c ^ grade) else 0
  have sumTerms :
      (∑ clone, weight clone * bundledPathTable block 1 (period-1) root clone *
        bundledPathTable block width (period - width) root clone) =
      ∑ c, term c := by
    apply Finset.sum_congr rfl
    intro c _
    rw [mul_assoc, D.path_product_eq positive]
    dsimp [term,rootPhase,x₀,width]
    by_cases eqColor : (D.rowNumber root).2 = (D.rowNumber c).2
    · simp only [eqColor, ite_true]
      ring
    · simp [eqColor]
  change _ = ((q : K)^2 * (support.card : K)) * D.leftGauge root ^ (1 + width) *
    (field x₀ * phase x₀ ^ grade)
  rw [sumTerms, ← D.rowNumber.symm.sum_comp term]
  simp only [term, D.rowNumber.apply_symm_apply, fieldRead, Fintype.sum_prod_type]
  have reduce (a : Fin m) :
      (∑ x : Fin n, if x₀ = x then rootPhase * (if a ∈ support then field x * phase x ^ grade else 0)
        else 0) =
      if a ∈ support then rootPhase * (field x₀ * phase x₀ ^ grade) else 0 := by
    rw [Finset.sum_ite_eq]
    by_cases ha : a ∈ support <;> simp [ha]
  simp_rw [reduce]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  dsimp [rootPhase]
  ring

end TwoPrimaryPoweredBlock

namespace TwoPrimaryPendant

open PlanarHom SymPlGH.TwoSorted.ProductPendant

/-- The two independent path sums are the value of an actual planar
numbered attachment on either shore. -/
theorem markCode_read {K : Type} [Field K] {q m n : ℕ} {block : Fin q → Fin q → K}
    (period : TwoPrimaryProjectionPeriod)
    (D : TwoPrimaryPoweredBlock m n period.twoPeriod block) (side : Bool)
    (grade : ℕ) (support : Finset (Fin m)) (weight : Fin q → K) (field phase : Fin n → K)
    (fieldRead : ∀ a x,
      weight ((D.onShore side).rowNumber.symm (a,x)) *
        (D.onShore side).leftGauge ((D.onShore side).rowNumber.symm (a,x)) ^ grade =
        if a ∈ support then field x * phase x ^ grade else 0)
    (root : Fin q) :
    rootedWeightedValue
      (VariableRootedBipartiteMacro.oriented ⟨_,markCode period grade⟩ side)
      (symmetricBlock block) (numberedField side weight) (numberedColour q side (.inl root)) =
      ((q : K)^2 * (support.card : K)) *
        (D.onShore side).leftGauge root ^ (1 + front period.twoPeriod grade) *
        (field ((D.onShore side).rowNumber root).2 * phase ((D.onShore side).rowNumber root).2 ^ grade) := by
  unfold markCode
  rw [bundledRooted_read_numbered_paths]
  exact (D.onShore side).markPendant_read period.twoPeriod_pos grade support weight field phase fieldRead root

end TwoPrimaryPendant
end
end SymPlGH.TwoSorted
