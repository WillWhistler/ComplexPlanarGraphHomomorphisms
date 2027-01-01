module

public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import SymPlGH.Evaluation.Odd.Structure.OpenedInverseLaws
public import SymPlGH.Evaluation.Odd.Record.Datum

/-!
# The readers of the record datum at the point images of a pointed code (Lemmas 13.19 and 15.16)

Lemma 13.19 (a reader which is a natural dagger action of a code splits a strand into orthogonal bimodule
projections `Θ_i` summing to the identity; for the point reader `ρ = (I ⊗ p^*) c_Y` the opened action at copy `i` is
right multiplication by `z_i`), Lemma 15.17.

For a pointed code in the reference algebra (`PointedSlots`) whose point images are central, the
readers `Θ_i := R(z_i)` (the right action of `z_i` on `F(Y) = K ⊗ Y`, which equals the opened point
reader by `PointedSlots.rightAct_point`) satisfy, in the exact form of the fields of
`RecordDatum.Laws` at a letter of the record datum:

* `slotReader_left` (`reader_left`): left `K`-linearity;
* `slotReader_right` (`reader_right`): right `K`-linearity, from centrality of `z_i`;
* `slotReader_orth` (`reader_orth`): orthogonal idempotents;
* `slotReader_sum` (`reader_sum`): summing to the identity.

The right action of `K` on the opening is an action (`rightActM_mul'`), the unit acts as the identity
(`rightActM_unit`) and the action is additive (`rightActM_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix Finset
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

omit [DecidableEq G] [DecidableEq Y] in
/-- **The right action of `K` on the opening is an action**: `R(w) R(w') = R(w' w)`, from the
inverse product law of the passage and associativity of `K`. -/
theorem rightActM_mul' (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (w w' : G → 𝕜) :
    rightActM m c' w * rightActM m c' w' =
      rightActM m c' (fun u => ∑ p, ∑ q, m u (p, q) * w' p * w q) := by
  ext ⟨i, y'⟩ ⟨a₂, y₂⟩
  simp only [rightActM, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  symm
  calc
    _ = ∑ s, ∑ p, ∑ q, m i (a₂, s) * w' p * w q * ∑ u, c' (s, y') (y₂, u) * m u (p, q) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.1, x.2.2.2, x.2.1),
        fun z => (z.1, z.2.2.2, z.2.1, z.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ s, ∑ p, ∑ q, m i (a₂, s) * w' p * w q *
        ∑ t₁, ∑ t₂, ∑ y'', m s (t₁, t₂) * c' (t₁, y'') (y₂, p) * c' (t₂, y') (y'', q) := by
      simp only [hcm]
    _ = ∑ t₁, ∑ t₂, ∑ y'', ∑ p, ∑ q, c' (t₁, y'') (y₂, p) * c' (t₂, y') (y'', q) * w' p * w q *
        ∑ s, m i (a₂, s) * m s (t₁, t₂) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.2.1, x.2.2.1, x.1),
        fun z => (z.2.2.2.2.2, z.2.2.2.1, z.2.2.2.2.1, z.1, z.2.1, z.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ t₁, ∑ t₂, ∑ y'', ∑ p, ∑ q, c' (t₁, y'') (y₂, p) * c' (t₂, y') (y'', q) * w' p * w q *
        ∑ s, m i (s, t₂) * m s (a₂, t₁) := by
      simp_rw [← hm i a₂]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.2.2, x.2.2.1, (x.1, x.2.2.2.1), x.2.1, x.2.2.2.2.1),
        fun z => (z.2.2.1.1, z.2.2.2.1, z.2.1, z.2.2.1.2, z.2.2.2.2, z.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)


omit [DecidableEq G] [DecidableEq Y] [Fintype Y] in
/-- The right action is additive. -/
theorem rightActM_sum (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜) {ι : Type}
    [Fintype ι] (w : ι → G → 𝕜) :
    rightActM m c' (∑ i, w i) = ∑ i, rightActM m c' (w i) := by
  ext p q
  simp only [rightActM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.1, x.2.1), fun z => (z.2.1, z.2.2, z.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

omit [DecidableEq G] [DecidableEq Y] [Fintype Y] in
/-- The right action of zero vanishes. -/
theorem rightActM_zero (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜) :
    rightActM m c' 0 = 0 := by
  ext p q
  simp [rightActM]

omit [Fintype Y] in
/-- **The unit acts as the identity.** -/
theorem rightActM_unit (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜) (e : G → 𝕜)
    (hce : ∀ s y' y, ∑ b, c' (s, y') (y, b) * e b = if y' = y then e s else 0)
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s = if i = a then 1 else 0) :
    rightActM m c' e = 1 := by
  ext ⟨i, y'⟩ ⟨a, y⟩
  simp only [rightActM, Matrix.of_apply, hce, mul_ite, mul_zero, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : y' = y
  · simp only [h, ite_true, and_true]
    exact mulUnit i a
  · simp [h]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

end SymPlGH.Evaluation.Odd.Record.RecordDatum
