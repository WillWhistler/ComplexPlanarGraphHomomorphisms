module

public import SymPlGH.Decision.GroupBound.Bound
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The finite group bound for matrices with an idempotent identity

Theorem 42.2 (restricting to the image of the identity gives a faithful
representation over `K₀` in dimension `t ≤ q²`, since `Φ_M E_{Q'} = Φ_M`) with Lemma 42.3.

A finite set `S` of square matrices over a field `K` of degree `b` over `ℚ`, closed under products,
with a two-sided identity `e ∈ S` (an idempotent, not necessarily the matrix `1`) and right inverses
relative to `e`, has at most `3 ^ (b * t²)` elements, `t` the size of the matrices
(`card_le_of_idempotent`). Every member maps into the range `V` of `e` (`e x = x`), its
restriction to `V` determines it (`x = x e`), and the restrictions form a finite subgroup of
`GL(V)`; the finite group bound `card_le_three_pow` applies in a basis of `V`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.GroupBound

open Module
open scoped Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

namespace Idempotent

variable (S : Set (Matrix n n K)) (e : Matrix n n K)

/-- The range of the identity `e`. -/
abbrev range : Submodule K (n → K) := LinearMap.range (Matrix.toLin' e)

variable {S e}

/-- A matrix fixed by `e` on the left sends every vector into the range of `e`. -/
theorem mulVec_mem (hleft : ∀ x ∈ S, e * x = x) {x : Matrix n n K} (hx : x ∈ S) (v : n → K) :
    x *ᵥ v ∈ range e :=
  ⟨x *ᵥ v, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hleft x hx]⟩

/-- The restriction of a member to the range of `e`. -/
def restr (hleft : ∀ x ∈ S, e * x = x) {x : Matrix n n K} (hx : x ∈ S) : range e →ₗ[K] range e :=
  (Matrix.toLin' x).restrict fun v _ => by
    rw [Matrix.toLin'_apply]
    exact mulVec_mem hleft hx v

/-- The restriction of such a matrix to the range of `e` acts as the matrix. -/
theorem restr_apply (hleft : ∀ x ∈ S, e * x = x) {x : Matrix n n K} (hx : x ∈ S) (v : range e) :
    ((restr hleft hx v : range e) : n → K) = x *ᵥ (v : n → K) := by
  simp [restr, LinearMap.restrict_apply]

/-- Restriction to the image of a left unit `e` of `S` is multiplicative. -/
theorem restr_mul (hleft : ∀ x ∈ S, e * x = x) {x y : Matrix n n K} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x * y ∈ S) : restr hleft hxy = restr hleft hx ∘ₗ restr hleft hy := by
  ext v
  simp only [restr_apply, LinearMap.comp_apply, Matrix.mulVec_mulVec]

/-- Restriction of `e` itself is the identity. -/
theorem restr_one (hleft : ∀ x ∈ S, e * x = x) (he : e ∈ S) : restr hleft he = LinearMap.id := by
  ext ⟨v, w, rfl⟩
  simp only [restr_apply, LinearMap.id_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hleft e he]

/-- For a two-sided unit `e` of `S`, restriction to the image of `e` is injective on `S`. -/
theorem restr_injective (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    {x y : Matrix n n K} (hx : x ∈ S) (hy : y ∈ S) (h : restr hleft hx = restr hleft hy) : x = y := by
  have hv : ∀ w : n → K, x *ᵥ w = y *ᵥ w := by
    intro w
    have hm : e *ᵥ w ∈ range e := ⟨w, by rw [Matrix.toLin'_apply]⟩
    have := congrArg (fun f : range e →ₗ[K] range e => ((f ⟨e *ᵥ w, hm⟩ : range e) : n → K)) h
    simp only [restr_apply, Matrix.mulVec_mulVec, hright x hx, hright y hy] at this
    exact this
  exact Matrix.toLin'.injective (LinearMap.ext hv)

end Idempotent

open Idempotent

variable [Algebra ℚ K] [FiniteDimensional ℚ K]

/-- **The finite group bound with an idempotent identity** (Theorem 42.2 with Lemma 42.3): a finite
set of `t × t` matrices over a field of degree `b` over `ℚ`, closed under products, with a two-sided
identity `e` in the set and right inverses relative to `e`, has at most `3 ^ (b * t²)` elements. -/
theorem card_le_of_idempotent {S : Set (Matrix n n K)} (hS : S.Finite) {e : Matrix n n K} (he : e ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, x * y = e) :
    Nat.card S ≤ 3 ^ (finrank ℚ K * Fintype.card n ^ 2) := by
  classical
  set V := range e
  let b := Module.finBasis K V
  set t := finrank K V
  let M : ∀ {x : Matrix n n K}, x ∈ S → Matrix (Fin t) (Fin t) K := fun hx =>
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
  let H : Subgroup (GL (Fin t) K) :=
    { carrier := {g | ∃ x, ∃ hx : x ∈ S, (g : Matrix (Fin t) (Fin t) K) = M hx}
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
    have h' := congrArg (fun g : H => ((g : GL (Fin t) K) : Matrix (Fin t) (Fin t) K)) h
    exact Subtype.ext (M_inj hx hy h')
  have : Finite S := hS.to_subtype
  have hHfin : Finite H := by
    have hsurj : Function.Surjective φ := by
      rintro ⟨g, x, hx, hg⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (Units.ext hg.symm)⟩
    exact Finite.of_surjective φ hsurj
  have ht : t ≤ Fintype.card n := by
    have := Submodule.finrank_le V
    rwa [Module.finrank_fintype_fun_eq_card] at this
  calc Nat.card S ≤ Nat.card H := Nat.card_le_card_of_injective φ φ_inj
    _ ≤ 3 ^ (finrank ℚ K * t ^ 2) := card_le_three_pow H
    _ ≤ 3 ^ (finrank ℚ K * Fintype.card n ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

end SymPlGH.Decision.GroupBound
