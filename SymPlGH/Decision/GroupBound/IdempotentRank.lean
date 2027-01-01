module

public import SymPlGH.Decision.GroupBound.Idempotent

/-!
# The finite group bound at the rank of the identity

See Section 42.

A finite set `S` of square matrices over a field `K` of degree `b` over `ℚ`, closed under products, with a two-sided
identity `e ∈ S` and right inverses relative to `e`, has at most `3 ^ (b * t²)` elements whenever the range of `e` has
dimension at most `t` (`card_le_of_idempotent_rank`): the restrictions to the range of `e` form a finite subgroup of
`GL` of that range, and the finite group bound `card_le_three_pow` applies in a basis of it. The size of the matrices
does not enter, so the matrices may be read in coordinates much larger than the range of `e`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.GroupBound

open Module Idempotent
open scoped Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] [Algebra ℚ K] [FiniteDimensional ℚ K]

/-- **The finite group bound at the rank of the identity** (Lemma 42.3): a finite set of square
matrices over a field of degree `b` over `ℚ`, closed under products, with a two-sided identity `e` in the set and right
inverses relative to `e`, has at most `3 ^ (b * t²)` elements when the range of `e` has dimension at most `t`. -/
theorem card_le_of_idempotent_rank {S : Set (Matrix n n K)} (hS : S.Finite) {e : Matrix n n K} (he : e ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, x * y = e) {t : ℕ}
    (ht : finrank K (LinearMap.range (Matrix.toLin' e)) ≤ t) :
    Nat.card S ≤ 3 ^ (finrank ℚ K * t ^ 2) := by
  classical
  set V := range e
  let b := Module.finBasis K V
  set r := finrank K V
  let M : ∀ {x : Matrix n n K}, x ∈ S → Matrix (Fin r) (Fin r) K := fun hx =>
    LinearMap.toMatrix b b (restr hleft hx)
  have M_mul : ∀ {x y} (hx : x ∈ S) (hy : y ∈ S), M (hmul x hx y hy) = M hx * M hy := by
    intro x y hx hy
    simp only [M, restr_mul hleft hx hy (hmul x hx y hy), LinearMap.toMatrix_comp b b b]
  have M_one : M he = 1 := by
    simp only [M, restr_one hleft he, LinearMap.toMatrix_id]
  have M_cong : ∀ {x y} (hx : x ∈ S) (hy : y ∈ S), x = y → M hx = M hy := by
    rintro x y hx hy rfl; rfl
  have M_inv : ∀ {x} (hx : x ∈ S), ∃ y, ∃ hy : y ∈ S, M hx * M hy = 1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hinv x hx
    exact ⟨y, hy, by rw [← M_mul hx hy, M_cong (hmul x hx y hy) he hxy, M_one]⟩
  have M_unit : ∀ {x} (hx : x ∈ S), IsUnit (M hx) := by
    intro x hx
    obtain ⟨y, hy, h⟩ := M_inv hx
    exact ⟨⟨M hx, M hy, h, mul_eq_one_comm.mp h⟩, rfl⟩
  have M_inj : ∀ {x y} (hx : x ∈ S) (hy : y ∈ S), M hx = M hy → x = y := by
    intro x y hx hy h
    exact restr_injective hleft hright hx hy ((LinearMap.toMatrix b b).injective h)
  -- the subgroup of the restrictions
  let H : Subgroup (GL (Fin r) K) :=
    { carrier := {g | ∃ x, ∃ hx : x ∈ S, (g : Matrix (Fin r) (Fin r) K) = M hx}
      one_mem' := ⟨e, he, by rw [M_one]; rfl⟩
      mul_mem' := by
        rintro g g' ⟨x, hx, hg⟩ ⟨y, hy, hg'⟩
        exact ⟨x * y, hmul x hx y hy, by rw [Units.val_mul, hg, hg', M_mul hx hy]⟩
      inv_mem' := by
        rintro g ⟨x, hx, hg⟩
        obtain ⟨y, hy, h⟩ := M_inv hx
        exact ⟨y, hy, Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact h)⟩ }
  let φ : S → H := fun x => ⟨(M_unit x.2).unit, x.1, x.2, rfl⟩
  have φ_inj : Function.Injective φ := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h' := congrArg (fun g : H => ((g : GL (Fin r) K) : Matrix (Fin r) (Fin r) K)) h
    exact Subtype.ext (M_inj hx hy h')
  have : Finite S := hS.to_subtype
  have hHfin : Finite H := by
    have hsurj : Function.Surjective φ := by
      rintro ⟨g, x, hx, hg⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (Units.ext hg.symm)⟩
    exact Finite.of_surjective φ hsurj
  calc Nat.card S ≤ Nat.card H := Nat.card_le_card_of_injective φ φ_inj
    _ ≤ 3 ^ (finrank ℚ K * r ^ 2) := card_le_three_pow H
    _ ≤ 3 ^ (finrank ℚ K * t ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

end SymPlGH.Decision.GroupBound
