module

public import SymPlGH.Paper.RowCriterionPrintedVR20

/-!
# Step 3 of the procedure (bit vectors), as printed

For a block `A` with a normal form `F` and a choice of one colour in each class (bit vector, index), all the chosen
colours of one magnitude on each side, let `K` be the matrix on the chosen colours and `U = (K K^* K)/K`. Step 3:

* in a normal form no entry of `U` is zero (the first verdict of Step 3);
* two classes lie on one bit vector if and only if their rows of `|K|` are proportional and their rows of `U` are
  proportional;
* the classes on one bit vector are `m` in number, and the bit vectors `2^e`.

* `step3_bitVectors`: for a bipartite normal form;
* `step3_bitVectors_normalForm`: for a normal form of the nonbipartite kind.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- **The row relation of Step 3**: the rows of `|K|` are proportional and the rows of `U` are proportional. -/
def RowsProportional {F : BipartiteNormalForm A} (C : ClassChoice F)
    (p p' : (Fin F.bits → Bool) × Fin F.order) : Prop :=
  (∃ c : ℂ, ∀ r, (‖classTable C p r‖ : ℂ) = c * ‖classTable C p' r‖) ∧
    ∃ c : ℂ, ∀ r, classPath C p r = c * classPath C p' r

/-- **In a normal form no entry of `U = (K K^* K)/K` is zero.** -/
theorem classPath_ne_zero {F : BipartiteNormalForm A} (C : ClassChoice F) (p q) : classPath C p q ≠ 0 := by
  rw [classPath_eq]
  have h1 := F.scale_ne_zero
  have h2 : C.rowMag ≠ 0 := by rw [← C.row_mag p]; exact rm_ne_zero F _
  have h3 : C.colMag ≠ 0 := by rw [← C.col_mag q]; exact cm_ne_zero F _
  have hN : (Complex.normSq (F.scale * C.rowMag * C.colMag) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 (mul_ne_zero (mul_ne_zero h1 h2) h3)).ne'
  have hm : (F.order : ℂ) ≠ 0 := Nat.cast_ne_zero.2 F.order_pos.ne'
  have hP : prodTable (fun j => cubicFactor (F.coupling j)) p.1 q.1 ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => SymPlGH.Paper.Choices.cubicFactor_ne_zero _ _ _
  exact mul_ne_zero (mul_ne_zero hN hm) hP

open scoped Classical in
/-- **Step 3, for a bipartite normal form**, as printed: no entry of `U = (K K^* K)/K` is zero; two classes lie on one
bit vector if and only if their rows of `|K|` and of `U` are proportional; the classes on one bit vector (those whose
rows are proportional to the rows of a given class) are `m` in number; and the bit vectors (the sets of classes
with proportional rows) are `2^e` in number. -/
theorem step3_bitVectors {F : BipartiteNormalForm A} (C : ClassChoice F) :
    (∀ p q, classPath C p q ≠ 0) ∧
    (∀ p p', RowsProportional C p p' ↔ p.1 = p'.1) ∧
    (∀ p, (Finset.univ.filter fun p' => RowsProportional C p p').card = F.order) ∧
    (Finset.univ.image fun p => Finset.univ.filter fun p' => RowsProportional C p p').card = 2 ^ F.bits := by
  classical
  have hR : ∀ p p', RowsProportional C p p' ↔ p.1 = p'.1 := fun p p' => rowCriterion C p p'
  have hfil : ∀ p, (Finset.univ.filter fun p' => RowsProportional C p p') =
      (Finset.univ.filter fun p' : (Fin F.bits → Bool) × Fin F.order => p'.1 = p.1) := by
    intro p
    ext p'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR, eq_comm]
  refine ⟨classPath_ne_zero C, hR, fun p => ?_, ?_⟩
  · rw [hfil]
    have : (Finset.univ.filter fun p' : (Fin F.bits → Bool) × Fin F.order => p'.1 = p.1) =
        Finset.image (fun a => (p.1, a)) Finset.univ := by
      ext ⟨s, a⟩
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_univ,
      Fintype.card_fin]
  · simp_rw [hfil]
    have : (Finset.univ.image fun p : (Fin F.bits → Bool) × Fin F.order =>
        Finset.univ.filter fun p' : (Fin F.bits → Bool) × Fin F.order => p'.1 = p.1) =
        Finset.image (fun s : Fin F.bits → Bool =>
          Finset.univ.filter fun p' : (Fin F.bits → Bool) × Fin F.order => p'.1 = s) Finset.univ := by
      ext X
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
      · rintro ⟨s, rfl⟩; exact ⟨(s, ⟨0, F.order_pos⟩), rfl⟩
    rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    intro s s' h
    simp only at h
    have hm : (s, (⟨0, F.order_pos⟩ : Fin F.order)) ∈
        Finset.univ.filter fun p' : (Fin F.bits → Bool) × Fin F.order => p'.1 = s := by simp
    rw [h, Finset.mem_filter] at hm
    exact hm.2

open scoped Classical in
/-- **Step 3, for a normal form of the nonbipartite kind**, as printed (read as a bipartite normal form with equal
sides): no entry of `U = (K K^* K)/K` is zero; two classes lie on one bit vector if and only if their rows of `|K|`
and of `U` are proportional; the classes on one bit vector are `m` in number, and the bit vectors `2^e`. -/
theorem step3_bitVectors_normalForm {q : ℕ} {A : Fin q → Fin q → ℂ} {F : NormalForm A}
    (C : ClassChoice F.toBipartite) :
    (∀ p q, classPath C p q ≠ 0) ∧
    (∀ p p', RowsProportional C p p' ↔ p.1 = p'.1) ∧
    (∀ p, (Finset.univ.filter fun p' => RowsProportional C p p').card = F.order) ∧
    (Finset.univ.image fun p => Finset.univ.filter fun p' => RowsProportional C p p').card = 2 ^ F.bits :=
  step3_bitVectors C

end SymPlGH.Paper.Procedure
