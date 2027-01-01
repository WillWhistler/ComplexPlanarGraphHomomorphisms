module

public import SymPlGH.Core.Finite.FiniteGroupCopyAffinePullback

/-!
# The affine solution kernel for easy group-copy marks

For a finite family of quadratic-coset marks read through additive
maps from one global assignment group, their simultaneous nonzero
support is empty or one coset of an explicit subgroup. A chosen
feasible point identifies every local input with a fixed support
coordinate plus a homomorphic image of that subgroup. This is the
semantic linear-algebra interface for the easy-side evaluator; no
algorithm to find the point or a kernel basis is claimed.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A finite sum supported on one subgroup coset is exactly the
corresponding sum over subgroup coordinates. -/
theorem groupCopySum_supportedCoset
    [Fintype B]
    (K : AddSubgroup B) (base : B) (weight : B → ℂ)
    (hzero : ∀ x : B, x - base ∉ K → weight x = 0) :
    (∑ x : B, weight x) =
      ∑ k : K, weight (base + k.val) := by
  classical
  let p : B → Prop := fun x => x - base ∈ K
  let e : K ≃ {x : B // p x} := {
    toFun := fun k => ⟨base + k.val, by
      change base + k.val - base ∈ K
      simpa only [add_sub_cancel_left] using k.property⟩
    invFun := fun x => ⟨x.val - base, x.property⟩
    left_inv := by
      intro k
      apply Subtype.ext
      simp
    right_inv := by
      intro x
      apply Subtype.ext
      simp
  }
  calc
    (∑ x : B, weight x) =
        ∑ x ∈ Finset.univ.filter p, weight x := by
          symm
          apply Finset.sum_filter_of_ne
          intro x _ hx
          by_contra hnot
          exact hx (hzero x hnot)
    _ = ∑ x : {x : B // p x}, weight x.val := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          simp only [Finset.subtype_univ]
          rfl
    _ = ∑ k : K, weight (base + k.val) := by
          symm
          exact Fintype.sum_equiv e
            (fun k : K => weight (base + k.val))
            (fun x : {x : B // p x} => weight x.val)
            (by intro k; rfl)

end SymPlGH.Core
