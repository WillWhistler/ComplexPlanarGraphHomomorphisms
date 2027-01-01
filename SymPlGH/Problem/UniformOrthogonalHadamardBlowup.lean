module

public import SymPlGH.Problem.HadamardBlowupRows
public import SymPlGH.Problem.NormalizedProportionalQuotient
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientHadamard

/-!
# A Hadamard quotient of the actual proportional classes

Orthogonal distinct classes give the same quotient count on both
shores. Summing a column class with unit gauges contributes exactly
its cardinality to the row Gram of the representative block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical Matrix

set_option backward.isDefEq.respectTransparency false in
private theorem rank_eq_classCard_of_orthogonal {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (live : ∀ i, ∃ a, A i a ≠ 0)
    (orthogonal : ∀ i j, ¬ FlatRowsProportional A i j → complexRowPairing A i j = 0) :
    A.rank = Fintype.card (ProportionalRowClass A) := by
  have normalized : (unitNormalizedRows A : Fin q → Fin q → ℂ) =
      gaugeCore A (fun i => (inverseRowNorm A i : ℂ)) (fun _ => 1) := by
    funext i j
    simp [unitNormalizedRows, gaugeCore]
  have identity : representativeRowGram A = 1 := by
    ext i j
    by_cases same : i = j
    · subst j
      rw [representativeRowGram_diagonal A live, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne same]
      change complexRowPairing (unitNormalizedRows A) (Quotient.out i) (Quotient.out j) = _
      have different : ¬ FlatRowsProportional A (Quotient.out i) (Quotient.out j) := by
        intro proportional
        have eq := Quotient.sound (s := proportionalRowsSetoid A) proportional
        rw [Quotient.out_eq, Quotient.out_eq] at eq
        exact same eq
      rw [normalized, complexRowPairing_gaugeCore _ _ _ (fun _ => one_mem _), orthogonal _ _ different,
        mul_zero]
  rw [← representativeRowGram_rank A live, identity, Matrix.rank_one]

private theorem exists_representativePhase {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (base : Fin q) (unit : ∀ i j, ‖A i j‖ = 1) :
    ∃ phase : Fin q → ℂ, (∀ i, phase i ∈ unitary ℂ) ∧
      ∀ i j, A i j = phase i * A (Quotient.out (proportionalRowClassOf A i)) j := by
  have phases (i : Fin q) : ∃ p : ℂ, p ∈ unitary ℂ ∧
      ∀ j, A i j = p * A (Quotient.out (proportionalRowClassOf A i)) j := by
    obtain ⟨p, nonzero, eq⟩ := (Quotient.eq (r := proportionalRowsSetoid A)).mp
      (proportionalRowClassOf_out A (proportionalRowClassOf A i)).symm
    have norm := congrArg (fun z : ℂ => ‖z‖) (eq base)
    rw [unit, norm_mul, unit, mul_one] at norm
    exact ⟨p, (isUnit_iff_ne_zero.mpr nonzero).mem_unitary_of_mul_star_self
      (unitPhase_mul_star p norm.symm), eq⟩
  choose phase unitPhase read using phases
  exact ⟨phase, unitPhase, read⟩

/-- The powered table is a gauged Hadamard blow-up once distinct
row and column classes are orthogonal and the column fibres are
uniform. Both label maps enumerate all actual proportional classes. -/
theorem exists_hadamardBlowup_of_orthogonal_classes {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (positive : 0 < q) (unit : ∀ i j, ‖A i j‖ = 1)
    (rowOrthogonal : ∀ i j, ¬ FlatRowsProportional A i j → complexRowPairing A i j = 0)
    (columnOrthogonal : ∀ i j, ¬ FlatRowsProportional Aᵀ i j → complexRowPairing Aᵀ i j = 0)
    (uniformColumns : ∀ i j, Fintype.card {z // FlatRowsProportional Aᵀ i z} =
      Fintype.card {z // FlatRowsProportional Aᵀ j z}) :
    ∃ B : HadamardBlowup (fun i j => A i j), Function.Surjective B.rowClass := by
  let base : Fin q := ⟨0, positive⟩
  have live (i j : Fin q) : A i j ≠ 0 := norm_ne_zero_iff.mp ((unit i j).trans_ne one_ne_zero)
  let Row := ProportionalRowClass A
  let Col := ProportionalRowClass Aᵀ
  let n := Fintype.card Row
  have equalCounts : Fintype.card Col = n := by
    calc
      _ = Aᵀ.rank := (rank_eq_classCard_of_orthogonal Aᵀ (fun i => ⟨base, live base i⟩) columnOrthogonal).symm
      _ = A.rank := Matrix.rank_transpose A
      _ = _ := rank_eq_classCard_of_orthogonal A (fun i => ⟨base, live i base⟩) rowOrthogonal
  let row := Fintype.equivFin Row
  let col : Col ≃ Fin n := Fintype.equivFinOfCardEq equalCounts
  let repR (i : Fin n) : Fin q := Quotient.out (row.symm i)
  let repC (j : Fin n) : Fin q := Quotient.out (col.symm j)
  let rowClass := row ∘ proportionalRowClassOf A
  let columnClass := col ∘ proportionalRowClassOf Aᵀ
  let core : Matrix (Fin n) (Fin n) ℂ := fun i j => A (repR i) (repC j)
  let width := Fintype.card {z // FlatRowsProportional Aᵀ base z}
  have widthPositive : 0 < width := Fintype.card_pos_iff.mpr
    ⟨⟨base, (proportionalRowsSetoid Aᵀ).refl base⟩⟩
  have card (c : Col) : Fintype.card {i // proportionalRowClassOf Aᵀ i = c} = width :=
    (proportionalRowClass_fibre_card Aᵀ c).trans (uniformColumns c.out base)
  have total : n * width = q := by
    have formula : Fintype.card Col * width = Fintype.card (Fin q) :=
      SymPlGH.Core.uniformQuotient_card_mul (proportionalRowsSetoid Aᵀ) width card
    rwa [equalCounts, Fintype.card_fin] at formula
  obtain ⟨left, leftUnit, readLeft⟩ := exists_representativePhase A base unit
  obtain ⟨right, rightUnit, readRight⟩ := exists_representativePhase Aᵀ base (fun i j => unit j i)
  have rowOrth (i j : Fin n) : complexRowPairing A (repR i) (repR j) =
      (q : ℂ) * (if i = j then 1 else 0) := by
    by_cases same : i = j
    · subst j
      simp only [ite_true, mul_one, complexRowPairing, unitPhase_mul_star _ (unit _ _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [ite_eq_right same, mul_zero]
      apply rowOrthogonal
      intro related
      have eq := Quotient.sound (s := proportionalRowsSetoid A) related
      change proportionalRowClassOf A (Quotient.out (row.symm i)) =
        proportionalRowClassOf A (Quotient.out (row.symm j)) at eq
      rw [proportionalRowClassOf_out, proportionalRowClassOf_out] at eq
      exact same (row.symm.injective eq)
  have coreGram (i j : Fin n) : complexRowPairing core i j = (n : ℂ) * (if i = j then 1 else 0) := by
    have sum := classPhase_rowGram (proportionalRowsSetoid Aᵀ) width card
      (fun i y => A (repR i) y) (fun i c => A (repR i) c.out) right
      (fun _ => Unitary.mul_star_self_of_mem (rightUnit _))
      (fun i y => (readRight y (repR i)).trans (mul_comm _ _)) i j
    have perm : (∑ c : Col, A (repR i) c.out * star (A (repR j) c.out)) =
        complexRowPairing core i j :=
      Fintype.sum_equiv col _ _ (fun c => by simp [core, repC])
    change complexRowPairing A (repR i) (repR j) = (width : ℂ) * _ at sum
    rw [perm, rowOrth, ← total, Nat.cast_mul] at sum
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr widthPositive.ne' : (width : ℂ) ≠ 0)
    rw [← sum]
    ring
  have nPositive : 0 < n := Fintype.card_pos_iff.mpr ⟨proportionalRowClassOf A base⟩
  have hadamard : core.IsHadamard := by
    apply Matrix.IsHadamard.of_mul_conjTranspose (A := core)
    · intro i j
      exact (isUnit_iff_ne_zero.mpr (live _ _)).mem_unitary_of_mul_star_self
        (unitPhase_mul_star _ (unit _ _))
    · ext i j
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, complexRowPairing, Fintype.card_fin] using coreGram i j
    · simpa only [Fintype.card_fin] using
        (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr nPositive.ne' : (n : ℂ) ≠ 0))
  refine ⟨{
    order := n
    columnMultiplicity := width
    core := core
    hadamard := hadamard
    rowClass := rowClass
    columnClass := columnClass
    left := left
    right := right
    leftUnit := leftUnit
    rightUnit := rightUnit
    columnCard := ?_
    table := ?_ }, ?_⟩
  · intro j
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => col.eq_symm_apply.symm)).trans (card (col.symm j))
  · intro i j
    rw [readLeft i j]
    simp only [core, rowClass, columnClass, repR, repC, Function.comp_apply, Equiv.symm_apply_apply]
    rw [show A (Quotient.out (proportionalRowClassOf A i)) j =
      right j * A (Quotient.out (proportionalRowClassOf A i))
        (Quotient.out (proportionalRowClassOf Aᵀ j)) from readRight j _]
    ring
  · intro i
    refine ⟨repR i, ?_⟩
    simp [rowClass, repR]

end SymPlGH.TwoSorted
