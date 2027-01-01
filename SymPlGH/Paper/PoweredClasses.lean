module

public import SymPlGH.Structure.Primary.Powers

@[expose] public section

attribute [local simp] Function.swap

/-!
# Entrywise powers of a dephased Hadamard matrix with finitely many lines

Lemma 9.3. Let `H` be a Hadamard matrix whose entries are roots of
unity of order dividing a period, dephased (first row and first column of
ones), whose two-terminal gadget values on each side lie on finitely many
lines. The library gives, for each power, a phased blow-up of a Hadamard
matrix (`exists_poweredHadamardBlowup_of_finiteRawType`): rows proportional
by unit factors, column classes of one size.

Here the statement is read for the dephased matrix, where proportional means
equal, and on both sides (`poweredClasses_of_finiteRawType`): for every power
`j` of `H`,

* any two rows are equal or orthogonal, and so are any two columns;
* the classes of equal rows all have one size `r`, and the classes of equal
  columns have the same size `r`;
* the power is the pullback of a Hadamard matrix on the classes of rows and of
  columns.

The same holds for integer exponents (`poweredClasses_of_finiteRawType_zpow`),
since the entries are roots of unity of order dividing the period.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Structure.Primary
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- Summing a function of the column class over the columns of a blow-up. -/
theorem HadamardBlowup.sum_columnClass {N : Fin q → Fin q → ℂ} (B : HadamardBlowup N)
    (g : Fin B.order → ℂ) : ∑ j, g (B.columnClass j) = (B.columnMultiplicity : ℂ) * ∑ b, g b := by
  rw [← Finset.sum_fiberwise Finset.univ B.columnClass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
    nsmul_eq_mul, ← B.columnCard b, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Entrywise powers of a dephased Hadamard matrix.** Let the block of `P`
have entries that are `period`th roots of unity, a first row and a first column
of ones, and finitely many lines of two-terminal values on both sides. Let `N`
be its `power`th entrywise power, read in `ℂ`. Then any two rows of `N` are
equal or orthogonal, and so are any two columns; the classes of equal rows all
have one size `r`, and the classes of equal columns have the same size; and
`N` is the pullback of a Hadamard matrix `C` along the maps sending a row and
a column to its class. -/
theorem poweredClasses_of_finiteRawType
    (embed : P.field.K →+* ℂ) (qPositive : 0 < q)
    (period power : ℕ) (wide : 2 ≤ period)
    (left : R.leftOrder ∣ period) (right : R.rightOrder ∣ period)
    (root : ∀ i j, P.block i j ^ period = 1)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, P.block i₀ j = 1) (firstColumn : ∀ i, P.block i j₀ = 1)
    (N : Matrix (Fin q) (Fin q) ℂ) (hN : ∀ i j, N i j = embed (P.block i j ^ power)) :
    (∀ i i', N i = N i' ∨ ∑ k, N i k * star (N i' k) = 0) ∧
    (∀ j j', (fun k => N k j) = (fun k => N k j') ∨ ∑ k, N k j * star (N k j') = 0) ∧
    ∃ r : ℕ, (∀ i, (Finset.univ.filter fun i' => N i' = N i).card = r) ∧
      (∀ j, (Finset.univ.filter fun j' => (fun k => N k j') = (fun k => N k j)).card = r) ∧
      ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℂ) (rowClass colClass : Fin q → Fin m),
        C.IsHadamard ∧ Function.Surjective rowClass ∧ Function.Surjective colClass ∧
        (∀ i i', rowClass i = rowClass i' ↔ N i = N i') ∧
        (∀ j j', colClass j = colClass j' ↔ (fun k => N k j) = (fun k => N k j')) ∧
        ∀ i j, N i j = C (rowClass i) (colClass j) := by
  have hNeq : N = fun i j => embed (P.block i j ^ power) := funext fun i => funext (hN i)
  obtain ⟨B, onto⟩ : ∃ B : HadamardBlowup N, Function.Surjective B.rowClass := by
    rw [hNeq]
    exact exists_poweredHadamardBlowup_of_finiteRawType R embed qPositive period power wide left
      right root finite
  obtain ⟨C, ontoT⟩ : ∃ C : HadamardBlowup (fun i j => N j i), Function.Surjective C.rowClass := by
    rw [hNeq]
    exact exists_poweredHadamardBlowup_of_finiteRawType R.transpose embed qPositive period power
      wide right left (fun i j => root j i) (finite_rays_transpose_all R finite)
  have col0 (i : Fin q) : N i j₀ = 1 := by rw [hN, firstColumn, one_pow, map_one]
  have row0 (j : Fin q) : N i₀ j = 1 := by rw [hN, firstRow, one_pow, map_one]
  have rowsEq (i i' : Fin q) : B.rowClass i = B.rowClass i' ↔ N i = N i' :=
    (B.rowClass_eq_iff_proportional i i').trans (rectRowProportional_iff_eq N j₀ col0 i i')
  have colsEqT (j j' : Fin q) :
      C.rowClass j = C.rowClass j' ↔ (fun k => N k j) = (fun k => N k j') :=
    (C.rowClass_eq_iff_proportional j j').trans
      (rectRowProportional_iff_eq (fun i j => N j i) i₀ row0 j j')
  have colsEq (j j' : Fin q) :
      B.columnClass j = B.columnClass j' ↔ (fun k => N k j) = (fun k => N k j') :=
    (B.columnClass_eq_iff_proportional onto j j').trans
      (rectRowProportional_iff_eq (fun b a => N a b) i₀ row0 j j')
  have colOnto := B.columnClass_surjective qPositive
  refine ⟨fun i i' => ?_, fun j j' => ?_, B.columnMultiplicity, fun i => ?_, fun j => ?_, ?_⟩
  · by_cases h : B.rowClass i = B.rowClass i'
    · exact .inl ((rowsEq i i').mp h)
    · exact .inr (B.pairing_of_distinct_rows i i' h)
  · by_cases h : C.rowClass j = C.rowClass j'
    · exact .inl ((colsEqT j j').mp h)
    · exact .inr (C.pairing_of_distinct_rows j j' h)
  · rw [← (order_eq_of_transpose qPositive B C onto ontoT).2,
      ← rowFibre_card B C onto ontoT j₀ col0 i]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [← B.columnCard (B.columnClass j), Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    exact Finset.filter_congr fun j' _ => (colsEq j' j).symm
  · let sec := Function.surjInv onto
    let secc := Function.surjInv colOnto
    let C' : Matrix (Fin B.order) (Fin B.order) ℂ := fun a b => N (sec a) (secc b)
    have entry (i j : Fin q) : N i j = C' (B.rowClass i) (B.columnClass j) := by
      have r1 : N (sec (B.rowClass i)) = N i :=
        (rowsEq _ _).mp (Function.surjInv_eq onto _)
      have c1 : (fun k => N k (secc (B.columnClass j))) = fun k => N k j :=
        (colsEq _ _).mp (Function.surjInv_eq colOnto _)
      change N i j = N (sec (B.rowClass i)) (secc (B.columnClass j))
      rw [r1]
      exact (congrFun c1 i).symm
    have unit (a b : Fin B.order) : C' a b ∈ unitary ℂ := B.entry_unit _ _
    have orderPos : 0 < B.order := Fin.pos (B.rowClass ⟨0, qPositive⟩)
    have mulC : C' * C'ᴴ = (Fintype.card (Fin B.order) : ℂ) • (1 : Matrix _ _ ℂ) := by
      ext a a'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.card_fin]
      by_cases h : a = a'
      · subst h
        simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun b _ => Unitary.mul_star_self_of_mem (unit a b),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · simp only [h, ↓reduceIte]
        have pair := B.pairing_of_distinct_rows (sec a) (sec a') (by
          rw [Function.surjInv_eq onto, Function.surjInv_eq onto]; exact h)
        unfold complexRowPairing at pair
        have hs (c : Fin B.order) : B.rowClass (sec c) = c := Function.surjInv_eq onto c
        simp only [entry (sec a), entry (sec a'), hs] at pair
        rw [B.sum_columnClass (fun b => C' a b * star (C' a' b))] at pair
        have μ : (B.columnMultiplicity : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (B.columnMultiplicity_pos qPositive).ne'
        exact (mul_eq_zero.mp pair).resolve_left μ
    have had : C'.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose unit mulC
      (IsRegular.of_ne_zero (by simp [orderPos.ne']))
    exact ⟨B.order, C', B.rowClass, B.columnClass, had, onto, colOnto, rowsEq, colsEq, entry⟩

/-- A root of unity of order dividing `p` has the same integer power at `j`
and at the residue of `j` modulo `p`. -/
theorem zpow_eq_pow_emod_toNat {z : ℂ} {p : ℕ} (hp : 0 < p) (hz : z ^ p = 1) (j : ℤ) :
    z ^ j = z ^ (j % p).toNat := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hz
    exact zero_ne_one hz
  have h0 : 0 ≤ j % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have split : z ^ j = z ^ (j % (p : ℤ)) := by
    calc z ^ j = z ^ (j % (p : ℤ) + p * (j / p)) := by rw [Int.emod_add_mul_ediv]
      _ = z ^ (j % (p : ℤ)) := by rw [zpow_add₀ z0, zpow_mul, zpow_natCast, hz, one_zpow, mul_one]
  rw [split, ← zpow_natCast, Int.toNat_of_nonneg h0]

/-- **Entrywise powers at an integer exponent**: the statement of
`poweredClasses_of_finiteRawType` for the entrywise power `H(a, y) ^ j` with
`j` any integer. -/
theorem poweredClasses_of_finiteRawType_zpow
    (embed : P.field.K →+* ℂ) (qPositive : 0 < q)
    (period : ℕ) (j : ℤ) (wide : 2 ≤ period)
    (left : R.leftOrder ∣ period) (right : R.rightOrder ∣ period)
    (root : ∀ i j, P.block i j ^ period = 1)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, P.block i₀ j = 1) (firstColumn : ∀ i, P.block i j₀ = 1)
    (N : Matrix (Fin q) (Fin q) ℂ) (hN : ∀ a y, N a y = embed (P.block a y) ^ j) :
    (∀ i i', N i = N i' ∨ ∑ k, N i k * star (N i' k) = 0) ∧
    (∀ j j', (fun k => N k j) = (fun k => N k j') ∨ ∑ k, N k j * star (N k j') = 0) ∧
    ∃ r : ℕ, (∀ i, (Finset.univ.filter fun i' => N i' = N i).card = r) ∧
      (∀ j, (Finset.univ.filter fun j' => (fun k => N k j') = (fun k => N k j)).card = r) ∧
      ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℂ) (rowClass colClass : Fin q → Fin m),
        C.IsHadamard ∧ Function.Surjective rowClass ∧ Function.Surjective colClass ∧
        (∀ i i', rowClass i = rowClass i' ↔ N i = N i') ∧
        (∀ j j', colClass j = colClass j' ↔ (fun k => N k j) = (fun k => N k j')) ∧
        ∀ i j, N i j = C (rowClass i) (colClass j) := by
  refine poweredClasses_of_finiteRawType R embed qPositive period (j % period).toNat wide left
    right root finite i₀ j₀ firstRow firstColumn N fun a y => ?_
  have hz : embed (P.block a y) ^ period = 1 := by rw [← map_pow, root, map_one]
  rw [hN, map_pow]
  exact zpow_eq_pow_emod_toNat (by omega) hz j

end SymPlGH.TwoSorted
