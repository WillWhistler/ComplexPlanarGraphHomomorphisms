module

public import SymPlGH.Even.Support.NativeSpan

/-!
# Domination of native objects

See Theorem 42.2. For a family `B` of native
objects, `Dominated Y B` says that `Y` embeds isometrically, by native maps, into a finite sum of members of
the family: native maps `ιₖ : Y → B (jₖ)` with `∑ ιₖᴴ ιₖ = 1`.

* `Dominated.single`, `Dominated.of_isometry`: one isometric native map.
* `Dominated.trans`: domination of every member of the family by a second family.
* `Dominated.tensor`: domination of tensor products by the tensor products of the members.
* `Dominated.reindex`: a family read through a map of indices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **Domination by a family** (Theorem 42.2): native maps `ιₖ : Y → B (jₖ)` over a finite index set with
`∑ ιₖᴴ ιₖ = 1`, an isometric native embedding of `Y` into a finite sum of members of the family. -/
def Dominated {β : Type} (Y : NativeObject R) (B : β → NativeObject R) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (j : S → β) (ι : ∀ k, Matrix (B (j k)).X Y.X ℂ),
    (∀ k, ι k ∈ Y.Hom (B (j k))) ∧ ∑ k, (ι k)ᴴ * ι k = 1

namespace Dominated

variable {β γ : Type} {Y Z : NativeObject R} {B : β → NativeObject R} {C : γ → NativeObject R}

/-- One isometric native map into a member of the family. -/
theorem of_isometry (b : β) (ι : Matrix (B b).X Y.X ℂ) (hι : ι ∈ Y.Hom (B b)) (iso : ιᴴ * ι = 1) :
    Dominated Y B :=
  ⟨Unit, inferInstance, fun _ => b, fun _ => ι, fun _ => hι, by simpa using iso⟩

/-- Every object is dominated by any family containing it. -/
theorem single (b : β) (h : B b = Y) : Dominated Y B := by
  subst h
  exact of_isometry b 1 (B b).one_mem (by simp)

/-- **Transitivity** (Theorem 42.2): if `Y` is dominated by `B` and every member of `B` by `C`, then `Y` is
dominated by `C`. -/
theorem trans (hY : Dominated Y B) (hB : ∀ b, Dominated (B b) C) : Dominated Y C := by
  classical
  obtain ⟨S, _, j, ι, hι, hsum⟩ := hY
  choose T fT k κ hκ hκsum using hB
  refine ⟨Σ s : S, T (j s), inferInstance, fun x => k (j x.1) x.2, fun x => κ (j x.1) x.2 * ι x.1,
    fun x => NativeObject.comp_mem (hι x.1) (hκ (j x.1) x.2), ?_⟩
  rw [Fintype.sum_sigma]
  calc ∑ s, ∑ t, (κ (j s) t * ι s)ᴴ * (κ (j s) t * ι s)
      = ∑ s, (ι s)ᴴ * (∑ t, (κ (j s) t)ᴴ * κ (j s) t) * ι s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        simp only [hκsum, Matrix.mul_one]
        exact hsum

/-- **Compatibility with the tensor product** (Theorem 42.2). -/
theorem tensor (hY : Dominated Y B) (hZ : Dominated Z C) :
    Dominated (Y.tensor Z) (fun x : β × γ => (B x.1).tensor (C x.2)) := by
  classical
  obtain ⟨S, _, j, ι, hι, hsum⟩ := hY
  obtain ⟨T, _, k, κ, hκ, hκsum⟩ := hZ
  refine ⟨S × T, inferInstance, fun x => (j x.1, k x.2), fun x => ι x.1 ⊗ₖ κ x.2,
    fun x => NativeObject.tensor_mem (hι x.1) (hκ x.2), ?_⟩
  change ∑ x : S × T, (ι x.1 ⊗ₖ κ x.2)ᴴ * (ι x.1 ⊗ₖ κ x.2) = (1 : Matrix (Y.X × Z.X) (Y.X × Z.X) ℂ)
  rw [Fintype.sum_prod_type]
  calc ∑ s, ∑ t, (ι s ⊗ₖ κ t)ᴴ * (ι s ⊗ₖ κ t)
      = ∑ s, ∑ t, ((ι s)ᴴ * ι s) ⊗ₖ ((κ t)ᴴ * κ t) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    _ = (∑ s, (ι s)ᴴ * ι s) ⊗ₖ (∑ t, (κ t)ᴴ * κ t) := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
    _ = 1 := by rw [hsum, hκsum, Matrix.one_kronecker_one]

/-- A family read through a map of indices dominates what the original family dominates. -/
theorem reindex (hY : Dominated Y B) (f : β → γ) (hf : ∀ b, C (f b) = B b) : Dominated Y C := by
  refine hY.trans fun b => ?_
  exact single (f b) (hf b)

end Dominated

end SymPlGH.Even.Support
