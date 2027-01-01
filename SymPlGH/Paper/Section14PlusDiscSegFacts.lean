module

public import SymPlGH.Paper.Section14PlusDiscPrograms

/-!
# Two facts of the part of the discs of the fold (proof of Lemma 14.36)

* `discPairCode_hcode`: **the hypothesis `hcode` of the part of the discs at the pair codes** (the line and the top
  label): every nonzero value is a nonzero multiple of the direction of the line of its pair code, when its line is
  among the directions;
* `hval_of_castShape`: **the recursion of the values in the form of a shape** (the hypothesis `hval` at one entry):
  when the map of the rule is a nonzero multiple of the map of a shape, read along an equality of the numbers of discs
  inside, and the values of the discs inside are those of the entries of the row, the value of the entry is a nonzero
  multiple of the shape at those values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- **The hypothesis `hcode` at the pair codes.** -/
theorem discPairCode_hcode {r₀ g n d : ℕ} [NeZero r₀] (dir : Fin r₀ → V) (dom : (Fin n → Fin d) → Prop)
    (val : ℕ → (Fin n → Fin d) → V) (top : ℕ → (Fin n → Fin d) → Fin g) (N : ℕ)
    (hrange : ∀ t < N, ∀ z, dom z → lineDir K (val t z) ∈ Set.range dir) :
    ∀ t < N, ∀ z, dom z → val t z ≠ 0 → ∃ c : K, c ≠ 0 ∧
      val t z = c • (fun k : Fin (r₀ * g) => dir (discPairLine k)) (discPairCode (K := K) dir (val t z) (top t z)) :=
  fun t ht z hz _ => discPairCode_smul_dir dir (hrange t ht z hz) (top t z)

/-- **The recursion of the values in the form of a shape.** -/
theorem hval_of_castShape {h₁ h₂ : ℕ} (hh : h₂ = h₁) (Lam : MultilinearMap (RingHom.id K) (fun _ : Fin h₁ => V) V)
    (M : MultilinearMap (RingHom.id K) (fun _ : Fin h₂ => V) V) (a : K) (ha : a ≠ 0)
    (hshape : ∀ x : Fin h₁ → V, Lam x = a • M (fun j => x (Fin.cast hh j))) (w : V) (xs : Fin h₁ → V)
    (hw : w = Lam xs) (ys : Fin h₂ → V) (hys : ∀ j, xs (Fin.cast hh j) = ys j) :
    ∃ c : K, c ≠ 0 ∧ w = c • M ys := by
  refine ⟨a, ha, ?_⟩
  rw [hw, hshape]
  congr 2
  funext j
  exact hys j

end SymPlGH.Paper.Section14Record
