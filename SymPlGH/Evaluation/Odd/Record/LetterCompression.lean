module

public import SymPlGH.Evaluation.Odd.Record.Datum

/-!
# Passages of the reference through a cut piece of a letter

Lemma 13.19 (the passage `c_Y` of the reference through a carrier with its laws), Sections 13 and 14 (a reader of a
letter is natural for the family, and the selected pieces are partial Morita lines), Lemma 15.17 (leg expansion onto
pieces by isometries).

A piece of a letter `Y` is the range of an isometry `V : Y ← S`; its projection `Θ = V Vᴴ` commutes
with the passage `c` of the reference through `Y` (the reader is natural for the family). The
compressed passage `(Vᴴ ⊗ 1) c (1 ⊗ V)` (`letterCompress`) inherits, from `c`:

* unitarity (`letterCompress_unitary`);
* the unit law (`letterCompress_unit`);
* the product law (`letterCompress_mul`), in the form of `RecordDatum.Laws.passage_mul`, for any
  product of the reference.

The convention is that of the record datum: the passage `R ⊗ Y → Y ⊗ R` at `((y', v), (u, y))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Matrix Kronecker

variable {Y Rg : Type} [Fintype Y] [DecidableEq Y] [Fintype Rg] [DecidableEq Rg] {d : ℕ}
  (c : Matrix (Y × Rg) (Rg × Y) ℂ) (V : Matrix Y (Fin d) ℂ)

/-- **The passage through a piece**: `(Vᴴ ⊗ 1) c (1 ⊗ V)`. -/
def letterCompress : Matrix (Fin d × Rg) (Rg × Fin d) ℂ :=
  (Vᴴ ⊗ₖ (1 : Matrix Rg Rg ℂ)) * c * ((1 : Matrix Rg Rg ℂ) ⊗ₖ V)

/-- The entries of the compression of `c` by `V`: the sum of `conj (V y' j') c ((y', v), (u, y)) V y j`. -/
theorem letterCompress_apply (j' : Fin d) (v u : Rg) (j : Fin d) :
    letterCompress c V (j', v) (u, j) = ∑ y', ∑ y, star (V y' j') * c (y', v) (u, y) * V y j := by
  simp [letterCompress, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {c V}

/-- **Unitarity passes to the piece.** -/
theorem letterCompress_unitary (iso : Vᴴ * V = 1)
    (cunit : cᴴ * c = 1 ∧ c * cᴴ = 1)
    (comm : c * ((1 : Matrix Rg Rg ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix Rg Rg ℂ)) * c) :
    (letterCompress c V)ᴴ * letterCompress c V = 1 ∧ letterCompress c V * (letterCompress c V)ᴴ = 1 := by
  set A : Matrix (Fin d × Rg) (Y × Rg) ℂ := Vᴴ ⊗ₖ (1 : Matrix Rg Rg ℂ) with hA
  set B : Matrix (Rg × Y) (Rg × Fin d) ℂ := (1 : Matrix Rg Rg ℂ) ⊗ₖ V with hB
  have AA : Aᴴ * A = (V * Vᴴ) ⊗ₖ (1 : Matrix Rg Rg ℂ) := by
    rw [hA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have AA' : A * Aᴴ = 1 := by
    rw [hA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have BB : B * Bᴴ = (1 : Matrix Rg Rg ℂ) ⊗ₖ (V * Vᴴ) := by
    rw [hB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have BB' : Bᴴ * B = 1 := by
    rw [hB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have commAdj : cᴴ * ((V * Vᴴ) ⊗ₖ (1 : Matrix Rg Rg ℂ)) = ((1 : Matrix Rg Rg ℂ) ⊗ₖ (V * Vᴴ)) * cᴴ := by
    have := congrArg Matrix.conjTranspose comm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  have unfold : letterCompress c V = A * c * B := rfl
  rw [unfold]
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc Bᴴ * (cᴴ * Aᴴ) * (A * c * B) = Bᴴ * (cᴴ * (Aᴴ * A)) * c * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (B * Bᴴ) * (cᴴ * c) * B := by
          rw [AA, commAdj, ← BB]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [cunit.1, Matrix.mul_one, ← Matrix.mul_assoc, BB', Matrix.one_mul, BB']
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc A * c * B * (Bᴴ * (cᴴ * Aᴴ)) = A * (c * (B * Bᴴ)) * cᴴ * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = A * (Aᴴ * A) * (c * cᴴ) * Aᴴ := by
          rw [BB, comm, ← AA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [cunit.2, Matrix.mul_one, ← Matrix.mul_assoc, AA', Matrix.one_mul, AA']

/-- **The unit law passes to the piece.** -/
theorem letterCompress_unit (iso : Vᴴ * V = 1) (unit : Rg → ℂ)
    (cunit : ∀ y' v y, ∑ u, unit u * c (y', v) (u, y) = if y' = y then unit v else 0)
    (j' : Fin d) (v : Rg) (j : Fin d) :
    ∑ u, unit u * letterCompress c V (j', v) (u, j) = if j' = j then unit v else 0 := by
  simp only [letterCompress_apply, Finset.mul_sum]
  calc ∑ u, ∑ y', ∑ y, unit u * (star (V y' j') * c (y', v) (u, y) * V y j)
      = ∑ y', ∑ y, star (V y' j') * V y j * ∑ u, unit u * c (y', v) (u, y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
    _ = (∑ y, star (V y j') * V y j) * unit v := by
        simp only [cunit, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    _ = if j' = j then unit v else 0 := by
        have h := congrFun₂ iso j' j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
        rw [h]
        split_ifs <;> simp

/-- The projection of the piece moves through the passage, entrywise. -/
theorem piece_commute_entry
    (comm : c * ((1 : Matrix Rg Rg ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix Rg Rg ℂ)) * c)
    (a' : Y) (t x : Rg) (a : Y) :
    ∑ b', c (a', t) (x, b') * (V * Vᴴ) b' a = ∑ a'', (V * Vᴴ) a' a'' * c (a'', t) (x, a) := by
  have h := congrFun₂ comm (a', t) (x, a)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h

/-- **The product law passes to the piece** (the form of `RecordDatum.Laws.passage_mul`). -/
theorem letterCompress_mul (iso : Vᴴ * V = 1) (m : Matrix Rg (Rg × Rg) ℂ)
    (cmul : ∀ y' v x y z, ∑ t, c (y', v) (t, y) * m t (x, z) =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (z, y) * c (y', t) (x, y₁) * m v (t, s))
    (comm : c * ((1 : Matrix Rg Rg ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix Rg Rg ℂ)) * c)
    (j' : Fin d) (v x : Rg) (j : Fin d) (z : Rg) :
    ∑ t, letterCompress c V (j', v) (t, j) * m t (x, z) =
      ∑ j₁, ∑ s, ∑ t, letterCompress c V (j₁, s) (z, j) * letterCompress c V (j', t) (x, j₁) * m v (t, s) := by
  have absorb : ∀ a'', ∑ a', star (V a' j') * (V * Vᴴ) a' a'' = star (V a'' j') := by
    intro a''
    have h := congrFun₂ (show Vᴴ * (V * Vᴴ) = Vᴴ by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]) j' a''
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have lhs : ∑ t, letterCompress c V (j', v) (t, j) * m t (x, z) =
      ∑ y', ∑ y, star (V y' j') * V y j * ∑ y₁, ∑ s, ∑ t, c (y₁, s) (z, y) * c (y', t) (x, y₁) * m v (t, s) := by
    simp only [letterCompress_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← cmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have e1 : ∑ j₁, ∑ s, ∑ t, letterCompress c V (j₁, s) (z, j) * letterCompress c V (j', t) (x, j₁) * m v (t, s) =
      ∑ s, ∑ t, ∑ a, ∑ b, ∑ a', ∑ b', star (V a' j') * V b j * c (a, s) (z, b) * c (a', t) (x, b') *
        (∑ j₁, V b' j₁ * star (V a j₁)) * m v (t, s) := by
    simp only [letterCompress_apply, Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      ⟨fun q => (q.2.1, q.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.2.1.1, q.2.2.2.1.2, q.1),
        fun q => (q.2.2.2.2.2.2, q.1, q.2.1, (q.2.2.2.2.1, q.2.2.2.2.2.1), (q.2.2.1, q.2.2.2.1)),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  have e2 : ∑ s, ∑ t, ∑ a, ∑ b, ∑ a', ∑ b', star (V a' j') * V b j * c (a, s) (z, b) * c (a', t) (x, b') *
        (∑ j₁, V b' j₁ * star (V a j₁)) * m v (t, s) =
      ∑ s, ∑ t, ∑ a, ∑ b, ∑ a'', star (V a'' j') * V b j * c (a, s) (z, b) * c (a'', t) (x, a) * m v (t, s) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have Θ : ∀ b', (∑ j₁, V b' j₁ * star (V a j₁)) = (V * Vᴴ) b' a := fun b' => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc ∑ a', ∑ b', star (V a' j') * V b j * c (a, s) (z, b) * c (a', t) (x, b') *
          (∑ j₁, V b' j₁ * star (V a j₁)) * m v (t, s)
        = V b j * c (a, s) (z, b) * m v (t, s) *
            ∑ a', star (V a' j') * ∑ b', c (a', t) (x, b') * (V * Vᴴ) b' a := by
          simp only [Θ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          ring
      _ = V b j * c (a, s) (z, b) * m v (t, s) *
            ∑ a'', (∑ a', star (V a' j') * (V * Vᴴ) a' a'') * c (a'', t) (x, a) := by
          simp only [piece_commute_entry comm, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun a' _ => ?_
          ring
      _ = _ := by
          simp only [absorb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          ring
  rw [lhs, e1, e2]
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q => (q.2.2.2.1, q.2.2.2.2, q.2.2.1, q.2.1, q.1),
    fun q => (q.2.2.2.2, q.2.2.2.1, q.2.2.1, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **An operator of the reference intertwined by the passage is intertwined by the passage through
the piece** (the form of `RecordDatum.Laws.passage_slotAction`). -/
theorem letterCompress_intertwine (α : Matrix Rg Rg ℂ)
    (cα : ∀ y' v u y, ∑ t, c (y', v) (t, y) * α t u = ∑ t, α v t * c (y', t) (u, y))
    (j' : Fin d) (v u : Rg) (j : Fin d) :
    ∑ t, letterCompress c V (j', v) (t, j) * α t u = ∑ t, α v t * letterCompress c V (j', t) (u, j) := by
  simp only [letterCompress_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ t, ∑ y', ∑ y, star (V y' j') * c (y', v) (t, y) * V y j * α t u
      = ∑ y', ∑ y, star (V y' j') * V y j * ∑ t, c (y', v) (t, y) * α t u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ t, ∑ y', ∑ y, α v t * (star (V y' j') * c (y', t) (u, y) * V y j) := by
        simp only [cα, Finset.mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.1, q.2.1), fun q => (q.2.1, q.2.2, q.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

end SymPlGH.Evaluation.Odd.Record
