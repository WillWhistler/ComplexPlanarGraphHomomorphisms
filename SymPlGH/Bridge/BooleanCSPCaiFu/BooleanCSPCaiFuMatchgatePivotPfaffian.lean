module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePivotIdentity
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryParityChart

/-!
# Principal Pfaffian representation at a matchgate pivot

With a nonzero vacuum, the normalized two-port values are the entries
of a skew matrix. The track of its ordered principal Pfaffians agrees
at the pivot and all two-port toggles, so uniqueness identifies the
whole table. A general pivot uses a symmetric difference of supports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped symmDiff

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

/-- Without auxiliary modes the bordered Gaussian coefficient is the scalar times the Pfaffian of
    the support. -/
theorem borderedGaussianCoefficient_zeroAux_eq_pfaffianSet
    (scalar : K) (matrix : Matrix (Fin n) (Fin n) K) (support : Finset (Fin n)) :
    borderedGaussianCoefficient scalar matrix
        (fun (_ : Fin n) (aux : Fin 0) => aux.elim0) support =
      scalar * pfaffianSet matrix support := by
  rw [borderedGaussianCoefficient_zeroAux_eq_regular]
  by_cases odd : support.card % 2 = 1
  · have hodd := Nat.odd_iff.mpr odd
    simp [odd, pfaffianSet_zero_of_odd matrix _ hodd]
  · have even : Even support.card := Nat.not_odd_iff_even.mp
      (fun hodd => odd (Nat.odd_iff.mp hodd))
    rw [ite_eq_right odd, pfaffianSet_eq_orderEmbOfFin (fun i j => matrix i j) support rfl even]
    rfl

/-- The principal Pfaffian minor of the empty set is one. -/
theorem pfaffianSet_empty (matrix : Matrix (Fin n) (Fin n) K) :
    pfaffianSet matrix (∅ : Finset (Fin n)) = 1 := by
  rw [pfaffianSet_eq_orderEmbOfFin (fun i j => matrix i j) ∅ Finset.card_empty ⟨0, rfl⟩]
  exact pfaffian_empty _

/-- The principal Pfaffian minor of a pair `i < j` of a skew-symmetric matrix is its `(i, j)`
    entry. -/
theorem pfaffianSet_pair [CharZero K] (matrix : Matrix (Fin n) (Fin n) K)
    (skew : ∀ i j, matrix j i = -matrix i j) (i j : Fin n) (ordered : i < j) :
    pfaffianSet matrix {i, j} = matrix i j := by
  simpa only [borderedGaussianCoefficient_zeroAux_eq_pfaffianSet, one_mul] using
    (borderedGaussianCoefficient_zeroAux_pair (1 : K) matrix skew i j ordered)

/-- The skew matrix with entries `table {i, j} / table ∅` above the diagonal. -/
def caiFuMatchgateVacuumSkew (table : Finset (Fin n) → K) : Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if i < j then table {i, j} / table ∅
    else if j < i then -(table {j, i} / table ∅) else 0

/-- The vacuum-normalised two-port matrix of a table is skew-symmetric. -/
theorem caiFuMatchgateVacuumSkew_skew (table : Finset (Fin n) → K) :
    ∀ i j, caiFuMatchgateVacuumSkew table j i = -caiFuMatchgateVacuumSkew table i j := by
  intro i j
  by_cases forward : i < j
  · simp [caiFuMatchgateVacuumSkew, forward, not_lt_of_gt forward]
  · by_cases reverse : j < i <;> simp [caiFuMatchgateVacuumSkew, forward, reverse]

/-- A nonzero vacuum determines the table by the exact ordered
principal Pfaffians of its normalized pair entries. -/
theorem caiFuMatchgateIdentities_eq_vacuumPfaffian [CharZero K]
    (table : Finset (Fin n) → K) (identity : CaiFuMatchgateIdentities table)
    (vacuum : table ∅ ≠ 0) :
    table = fun support => table ∅ * pfaffianSet (caiFuMatchgateVacuumSkew table) support := by
  let matrix := caiFuMatchgateVacuumSkew table
  have skew := caiFuMatchgateVacuumSkew_skew table
  apply caiFuMatchgateIdentities_eq_of_pivot _ _ identity
    ((caiFuMatchgateIdentities_pfaffianSet matrix skew).scale (table ∅)) ∅ vacuum
  · simp [pfaffianSet_empty]
  · intro i j distinct
    have pair :
        ((∅ : Finset (Fin n)) ∆ {i}) ∆ {j} = {i, j} := by
      ext point
      simp only [Finset.mem_symmDiff, Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · tauto
      · rintro (h | h)
        · subst point
          simp [distinct]
        · subst point
          simp [distinct.symm]
    rw [pair]
    rcases lt_or_gt_of_ne distinct with ordered | ordered
    · rw [pfaffianSet_pair matrix skew i j ordered]
      simp only [matrix, caiFuMatchgateVacuumSkew, ite_eq_left ordered]
      field_simp
    · rw [Finset.pair_comm i j, pfaffianSet_pair matrix skew j i ordered]
      simp only [matrix, caiFuMatchgateVacuumSkew, ite_eq_left ordered]
      field_simp

/-- The normalized Pfaffian form with any nonzero pivot, including
odd parity and zero vacuum. The index translation is explicit. -/
theorem caiFuMatchgateIdentities_exists_pivotPfaffian [CharZero K]
    (table : Finset (Fin n) → K) (identity : CaiFuMatchgateIdentities table)
    (pivot : Finset (Fin n)) (nonzero : table pivot ≠ 0) :
    ∃ matrix : Matrix (Fin n) (Fin n) K,
      (∀ i j, matrix j i = -matrix i j) ∧
      ∀ support, table support = table pivot * pfaffianSet matrix (support ∆ pivot) := by
  let shifted : Finset (Fin n) → K := fun support => table (support ∆ pivot)
  have hscale : shifted ∅ = table pivot := by
    change table (∅ ∆ pivot) = table pivot
    congr 1
    ext port
    simp [Finset.mem_symmDiff]
  have htable := caiFuMatchgateIdentities_eq_vacuumPfaffian shifted
    (identity.translate pivot) (by rwa [hscale])
  refine ⟨caiFuMatchgateVacuumSkew shifted, caiFuMatchgateVacuumSkew_skew shifted, ?_⟩
  intro support
  have h := congrFun htable (support ∆ pivot)
  have hindex : (support ∆ pivot) ∆ pivot = support := by
    rw [symmDiff_assoc, symmDiff_self]
    simp
  simpa only [hscale, shifted, hindex] using h

/-- A table satisfying the matchgate identities vanishes on odd sets, from a pivot. -/
theorem caiFuMatchgateIdentities_zero_of_odd_from_pivot [CharZero K]
    (table : Finset (Fin n) → K) (identity : CaiFuMatchgateIdentities table)
    (pivot support : Finset (Fin n)) (nonzero : table pivot ≠ 0)
    (odd : Odd (support ∆ pivot).card) :
    table support = 0 := by
  obtain ⟨matrix, _, h⟩ :=
    caiFuMatchgateIdentities_exists_pivotPfaffian table identity pivot nonzero
  rw [h support, pfaffianSet_zero_of_odd (fun i j => matrix i j) _ odd, mul_zero]

/-- The table indexed by occupied physical ports of a Boolean signature. -/
def caiFuMatchgateOccupiedTable (P : Presentation 2) (signature : Statement.Signature P.K 2)
    (support : Finset (Fin signature.arity)) : P.K :=
  signature.table (fun port => if port ∈ support then 1 else 0)

/-- The occupied matchgate table at the set of occupied ports of an assignment is the signature
    value at that assignment. -/
theorem caiFuMatchgateOccupiedTable_readout (P : Presentation 2)
    (signature : Statement.Signature P.K 2) (assignment : Fin signature.arity → Fin 2) :
    caiFuMatchgateOccupiedTable P signature (occupiedBooleanPorts assignment) =
      signature.table assignment := by
  unfold caiFuMatchgateOccupiedTable
  congr 1
  funext port
  simp only [occupiedBooleanPorts, Finset.mem_filter, Finset.mem_univ, true_and]
  generalize assignment port = bit
  fin_cases bit <;> decide

end

end SymPlGH.Bridge
