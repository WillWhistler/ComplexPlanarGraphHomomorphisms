module

public import SymPlGH.Paper.OddMomentBounds.PaperBounds
public import SymPlGH.Decision.Spaces.Pair.EmbeddedTuples
public import SymPlGH.Decision.GroupBound.SubfieldMatrices

/-!
# The restricted passages of the odd moment certificate

Step 2 of the proof of Theorem 43.9 bounds the number of restricted passages that occur. A restricted passage is a
unitary map of the wire of grade zero `Z`, read as a matrix on the colour wire squared that is extended by zero off `Z`;
so it is a matrix `ρ` with `e ρ = ρ = ρ e` and `ρᴴ ρ = e = ρ ρᴴ` for the orthogonal projection `e` onto `Z`
(`IsUnitaryOn`). Each fixes the cup. One of them, `ρ₀`, is fixed, and the products of the maps `ρ₀ᴴ ρ`
(`passageProducts`) are class maps at a fixed boundary: they lie on finitely many lines and are multiples of matrices
over the field `ℚ(ζ_T)` of the `T`th roots of unity, whose degree is `φ(T)`. The cup has its entries in that field.

* `passageProducts_isUnitaryOn`, `passageProducts_mul_cup`: the products are unitary maps of `Z` and fix the cup;
* `passageProducts_exists_mul_eq`: in a finite set of such products every member has an inverse relative to `e`, so
  the products form a finite group with identity `e`;
* `card_passageProducts_le`: **the group has at most `n_rep = 3 ^ (φ(T) m⁴)` elements** when `Z` has dimension at most
  `m²` (Lemma 42.3 for matrices of order `m²` over `ℚ(ζ_T)`);
* `card_restrictedPassages_le`: **at most `n_rep` restricted passages occur**, since `ρ` is determined by `ρ₀ᴴ ρ`;
* `card_restrictedPassages_le_of_colour`: the same for a colour wire of dimension at most `m`, the order of the power,
  where the dimension bound of `Z` holds by itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

open Module SymPlGH.Decision.GroupBound SymPlGH.Decision.Arithmetic SymPlGH.Paper.OddMomentBounds
open scoped Matrix

variable {n : Type*} [Fintype n]

/-- **A unitary map of the range of the projection `e`, extended by zero.** -/
structure IsUnitaryOn (e ρ : Matrix n n ℂ) : Prop where
  left : e * ρ = ρ
  right : ρ * e = ρ
  adj_mul : ρᴴ * ρ = e
  mul_adj : ρ * ρᴴ = e

/-- The products of the maps `ρ₀ᴴ ρ` for the restricted passages `ρ` of a set `P`. -/
def passageProducts (ρ₀ : Matrix n n ℂ) (P : Set (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  (Subsemigroup.closure ((fun ρ => ρ₀ᴴ * ρ) '' P) : Set (Matrix n n ℂ))

theorem passageProducts_mul_mem {ρ₀ : Matrix n n ℂ} {P : Set (Matrix n n ℂ)} {x y : Matrix n n ℂ}
    (hx : x ∈ passageProducts ρ₀ P) (hy : y ∈ passageProducts ρ₀ P) : x * y ∈ passageProducts ρ₀ P :=
  Subsemigroup.mul_mem _ hx hy

theorem mul_mem_passageProducts {ρ₀ ρ : Matrix n n ℂ} {P : Set (Matrix n n ℂ)} (hρ : ρ ∈ P) :
    ρ₀ᴴ * ρ ∈ passageProducts ρ₀ P :=
  Subsemigroup.subset_closure ⟨ρ, hρ, rfl⟩

section Products

variable {e ρ₀ : Matrix n n ℂ} {P : Set (Matrix n n ℂ)} {m : Type*} {V : Matrix n m ℂ}

/-- The unitary maps of the range of `e` that fix `V`, as a semigroup. -/
def unitaryFixing (e : Matrix n n ℂ) (V : Matrix n m ℂ) : Subsemigroup (Matrix n n ℂ) where
  carrier := {x | IsUnitaryOn e x ∧ x * V = V}
  mul_mem' := by
    rintro x y ⟨hx, hxV⟩ ⟨hy, hyV⟩
    refine ⟨⟨by rw [← Matrix.mul_assoc, hx.left], by rw [Matrix.mul_assoc, hy.right], ?_, ?_⟩, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx.adj_mul, hy.left, hy.adj_mul]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc y, hy.mul_adj, ← Matrix.mul_assoc,
        hx.right, hx.mul_adj]
    · rw [Matrix.mul_assoc, hyV, hxV]

variable (he : eᴴ = e) (hρ₀ : ρ₀ ∈ P) (hu : ∀ ρ ∈ P, IsUnitaryOn e ρ) (hfix : ∀ ρ ∈ P, ρ * V = V)
include he hρ₀ hu hfix

/-- **The products of the restricted passages are unitary maps of `Z` that fix the cup.** -/
theorem passageProducts_subset : passageProducts ρ₀ P ⊆ unitaryFixing e V := by
  have h0 := hu ρ₀ hρ₀
  have hadj : e * ρ₀ᴴ = ρ₀ᴴ := by
    conv_lhs => rw [← he]
    rw [← Matrix.conjTranspose_mul, h0.right]
  have hadj' : ρ₀ᴴ * e = ρ₀ᴴ := by
    conv_lhs => rw [← he]
    rw [← Matrix.conjTranspose_mul, h0.left]
  have hV0 : ρ₀ᴴ * V = V := by
    have hV : e * V = V := by
      calc e * V = e * (ρ₀ * V) := by rw [hfix ρ₀ hρ₀]
        _ = ρ₀ * V := by rw [← Matrix.mul_assoc, h0.left]
        _ = V := hfix ρ₀ hρ₀
    conv_lhs => rw [← hfix ρ₀ hρ₀]
    rw [← Matrix.mul_assoc, h0.adj_mul, hV]
  show Subsemigroup.closure _ ≤ unitaryFixing e V
  rw [Subsemigroup.closure_le]
  rintro _ ⟨ρ, hρ, rfl⟩
  have h := hu ρ hρ
  refine ⟨⟨by rw [← Matrix.mul_assoc, hadj], by rw [Matrix.mul_assoc, h.right], ?_, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ρ₀,
      h0.mul_adj, h.left, h.adj_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ρ,
      h.mul_adj, h0.left, h0.adj_mul]
  · rw [Matrix.mul_assoc, hfix ρ hρ, hV0]

theorem passageProducts_isUnitaryOn {x : Matrix n n ℂ} (hx : x ∈ passageProducts ρ₀ P) : IsUnitaryOn e x :=
  (passageProducts_subset he hρ₀ hu hfix hx).1

theorem passageProducts_mul_cup {x : Matrix n n ℂ} (hx : x ∈ passageProducts ρ₀ P) : x * V = V :=
  (passageProducts_subset he hρ₀ hu hfix hx).2

omit he hfix in
/-- The projection `e` is the product `ρ₀ᴴ ρ₀`, so it is one of the products. -/
theorem mem_passageProducts_self : e ∈ passageProducts ρ₀ P := by
  rw [← (hu ρ₀ hρ₀).adj_mul]
  exact mul_mem_passageProducts hρ₀

omit he hρ₀ hu hfix in
theorem pow_succ_mem_passageProducts [DecidableEq n] {x : Matrix n n ℂ} (hx : x ∈ passageProducts ρ₀ P) (k : ℕ) :
    x ^ (k + 1) ∈ passageProducts ρ₀ P := by
  induction k with
  | zero => rwa [zero_add, pow_one]
  | succ k ih => rw [pow_succ]; exact passageProducts_mul_mem ih hx

/-- **A finite set of products is a group with identity `e`**: a power of a member repeats, and since `xᴴ x = e`
the period of the repetition gives a power equal to `e`. -/
theorem passageProducts_exists_mul_eq [DecidableEq n] (hS : (passageProducts ρ₀ P).Finite) {x : Matrix n n ℂ}
    (hx : x ∈ passageProducts ρ₀ P) : ∃ y ∈ passageProducts ρ₀ P, x * y = e := by
  have hxu := passageProducts_isUnitaryOn he hρ₀ hu hfix hx
  have : Finite (passageProducts ρ₀ P) := hS.to_subtype
  let f : ℕ → passageProducts ρ₀ P := fun k => ⟨x ^ (k + 1), pow_succ_mem_passageProducts hx k⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpow : ∀ k : ℕ, (xᴴ) ^ (k + 1) * x ^ (k + 1) = e := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hxu.adj_mul]
    | succ k ih =>
      rw [pow_succ' xᴴ, pow_succ x, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ x, ih, hxu.left, hxu.adj_mul]
  -- a power `x ^ p` with `p ≥ 1` equals `e`
  have key : ∀ a b : ℕ, a < b → x ^ (a + 1) = x ^ (b + 1) → ∃ p, 1 ≤ p ∧ x ^ p = e := by
    intro a b hlt h
    refine ⟨b - a, by omega, ?_⟩
    have h1 : x ^ (b + 1) = x ^ (a + 1) * x ^ (b - a) := by
      rw [← pow_add]; congr 1; omega
    have h2 : e * x ^ (b - a) = e := by
      rw [← hpow a, Matrix.mul_assoc, ← h1, ← h]
    have hm : x ^ (b - a) ∈ passageProducts ρ₀ P := by
      obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
      rw [hk]; exact pow_succ_mem_passageProducts hx k
    rw [← h2, (passageProducts_isUnitaryOn he hρ₀ hu hfix hm).left]
  have hfab' : x ^ (a + 1) = x ^ (b + 1) := congrArg Subtype.val hfab
  obtain ⟨p, hp, hxp⟩ : ∃ p, 1 ≤ p ∧ x ^ p = e := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h hfab'
    · exact key b a h hfab'.symm
  have hee : e * e = e := (passageProducts_isUnitaryOn he hρ₀ hu hfix (mem_passageProducts_self hρ₀ hu)).left
  refine ⟨x ^ (p + p - 1), ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, p + p - 1 = k + 1 := ⟨p + p - 2, by omega⟩
    rw [hk]; exact pow_succ_mem_passageProducts hx k
  · rw [← pow_succ', show p + p - 1 + 1 = p + p by omega, pow_add, hxp, hee]

/-- **The group of products of the restricted passages has at most `n_rep = 3 ^ (φ(T) m⁴)` elements** (Step 2 of
the proof of Theorem 43.9, by Lemma 42.3): the products are unitary maps of `Z` that fix the cup; they lie on finitely
many lines, so they are finitely many; they are multiples of matrices over `ℚ(ζ_T)`, whose degree is `φ(T)`, and the
cup is a matrix over this field; and `Z`, the range of `e`, has dimension at most `m²`. -/
theorem card_passageProducts_le [DecidableEq n] [Fintype m] {T k : ℕ} (hT : 0 < T) (hV : V ≠ 0)
    (hlines : (projectiveRay ℂ '' passageProducts ρ₀ P).Finite)
    (hclass : ∀ x ∈ passageProducts ρ₀ P, ScaledIn (cycField T) x) (hcup : InField (cycField T) V)
    (hrank : e.rank ≤ k ^ 2) :
    Nat.card (passageProducts ρ₀ P) ≤ repCount T k := by
  have : FiniteDimensional ℚ (cycField T) := finiteDimensional_cycField hT
  have hfixS : ∀ x ∈ passageProducts ρ₀ P, x * V = V := fun x hx => passageProducts_mul_cup he hρ₀ hu hfix hx
  have hS : (passageProducts ρ₀ P).Finite := SymPlGH.Decision.GroupBound.finite_of_fixed_rays hlines hV hfixS
  obtain ⟨W, hW⟩ := inField_iff_map.1 hcup
  have hbound := card_le_of_fixed_rays_rank (algebraMap (cycField T) ℂ) (mem_passageProducts_self hρ₀ hu)
    (fun x hx y hy => passageProducts_mul_mem hx hy)
    (fun x hx => (passageProducts_isUnitaryOn he hρ₀ hu hfix hx).left)
    (fun x hx => (passageProducts_isUnitaryOn he hρ₀ hu hfix hx).right)
    (fun x hx => passageProducts_exists_mul_eq he hρ₀ hu hfix hS hx) hlines hV hfixS
    (fun x hx => scaledIn_iff_map.1 (hclass x hx)) (μ := 1) (W := W) (by rw [one_smul, hW]) hrank
  rw [finrank_cycField hT, ← pow_mul] at hbound
  exact hbound

/-- **At most `n_rep = 3 ^ (φ(T) m⁴)` restricted passages occur** (Step 2 of the proof of Theorem 43.9): a restricted
passage `ρ` is determined by the product `ρ₀ᴴ ρ`, since `ρ₀ ρ₀ᴴ ρ = e ρ = ρ`. -/
theorem card_restrictedPassages_le [DecidableEq n] [Fintype m] {T k : ℕ} (hT : 0 < T) (hV : V ≠ 0)
    (hlines : (projectiveRay ℂ '' passageProducts ρ₀ P).Finite)
    (hclass : ∀ x ∈ passageProducts ρ₀ P, ScaledIn (cycField T) x) (hcup : InField (cycField T) V)
    (hrank : e.rank ≤ k ^ 2) :
    Nat.card P ≤ repCount T k := by
  have hS : (passageProducts ρ₀ P).Finite :=
    SymPlGH.Decision.GroupBound.finite_of_fixed_rays hlines hV
      fun x hx => passageProducts_mul_cup he hρ₀ hu hfix hx
  have : Finite (passageProducts ρ₀ P) := hS.to_subtype
  let g : P → passageProducts ρ₀ P := fun ρ => ⟨ρ₀ᴴ * ρ, mul_mem_passageProducts ρ.2⟩
  have hg : Function.Injective g := by
    rintro ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ h
    have h' : ρ₀ * (ρ₀ᴴ * ρ) = ρ₀ * (ρ₀ᴴ * ρ') :=
      congrArg (fun y : passageProducts ρ₀ P => ρ₀ * (y : Matrix n n ℂ)) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hu ρ₀ hρ₀).mul_adj, (hu ρ hρ).left, (hu ρ' hρ').left] at h'
    exact Subtype.ext h'
  exact (Nat.card_le_card_of_injective g hg).trans
    (card_passageProducts_le he hρ₀ hu hfix hT hV hlines hclass hcup hrank)

end Products

/-- **At most `n_rep = 3 ^ (φ(T) m⁴)` restricted passages occur, for a colour wire of dimension at most `m`**: the
wire of grade zero lies in the colour wire squared, so its dimension is at most `m²`. -/
theorem card_restrictedPassages_le_of_colour {ι : Type*} [Fintype ι] [DecidableEq ι] {mc : Type*} [Fintype mc]
    {e ρ₀ : Matrix (ι × ι) (ι × ι) ℂ} {P : Set (Matrix (ι × ι) (ι × ι) ℂ)} {V : Matrix (ι × ι) mc ℂ}
    (he : eᴴ = e) (hρ₀ : ρ₀ ∈ P) (hu : ∀ ρ ∈ P, IsUnitaryOn e ρ) (hfix : ∀ ρ ∈ P, ρ * V = V)
    {T k : ℕ} (hT : 0 < T) (hι : Fintype.card ι ≤ k) (hV : V ≠ 0)
    (hlines : (projectiveRay ℂ '' passageProducts ρ₀ P).Finite)
    (hclass : ∀ x ∈ passageProducts ρ₀ P, ScaledIn (cycField T) x) (hcup : InField (cycField T) V) :
    Nat.card P ≤ repCount T k := by
  refine card_restrictedPassages_le he hρ₀ hu hfix hT hV hlines hclass hcup ?_
  calc e.rank ≤ Fintype.card (ι × ι) := e.rank_le_card_width
    _ = Fintype.card ι ^ 2 := by rw [Fintype.card_prod, sq]
    _ ≤ k ^ 2 := Nat.pow_le_pow_left hι 2

end SymPlGH.Paper.OddMomentSharp
