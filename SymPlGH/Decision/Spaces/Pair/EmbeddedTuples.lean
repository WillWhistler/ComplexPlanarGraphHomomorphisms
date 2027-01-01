module

public import SymPlGH.Decision.Spaces.Pair.ColumnBound
public import SymPlGH.Decision.GroupBound.IdempotentRank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tuple bound with field representatives through an embedding (Lemma 42.3 and Theorem 44.4)

Lemma 42.3 (zero extensions in fixed ambient coordinates, with field representatives up to scale of the single
`A_u` and of the insertion `I=ξ_X h` into `X h L_g` over one number field of degree `b`; then `e` is over the
field, a basis of its image can be chosen over the field, restriction to that image is faithful by zero
extension, and the group has size at most `3^{bt²}`) and Section 44 (the native ambient legs are kept and
extended by zero with their supported projections).

The field representatives of the products of the tuples need not exist in the coordinates of the restricted objects:
it suffices that they exist after a fixed embedding `E` into other coordinates (the native coordinates of the ambient
legs), isometric on the range of the identity `e` of the products. Since `x ↦ E x Eᴴ` is then multiplicative and
injective on the products, they keep their group structure, and the finite group bound applies at the rank of `e`,
which `E` does not raise:

* `matrix_rank_map_eq`: the rank of a square matrix is kept by an embedding of its field (`exists_rank_normal_form`);
* `card_le_of_fixed_rays_rank`: the finite group bound of `card_le_of_fixed_rays` at the rank of the identity;
* `card_le_of_fixed_rays_emb`: the same with the representatives through `E`, isometric on the range of `e`, the bound
  at the size of the restricted coordinates;
* `BimCat.ncard_le_of_tuples_emb`, `WordPassages.rowTuples_finite_ncard_emb`: the normalized tuples at one line, one
  projection and one passage are at most `3^(b t²)`, `t` the dimension of `X ⊗ L`, with the representatives through
  such an embedding;
* `WordPassages.lineTuples_of_supports_emb`: **the tuple bound of the table** `a · 2^k · (3^(b t²))^j` with the
  representatives through an embedding for each line, supporting projection and passage.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.GroupBound

open Module
open scoped Matrix

section Rank

variable {K L : Type*} [Field K] [Field L] {m : Type*} [Fintype m] [DecidableEq m]

/-- The rank of the block form `fromBlocks 1 0 0 0` read through an equivalence is the size of its identity block. -/
theorem rank_fromBlocks_one_submatrix {R : Type*} [Field R] {r s : ℕ} (e : m ≃ Fin r ⊕ Fin s) :
    ((Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 (0 : Matrix (Fin s) (Fin s) R)).submatrix e e).rank =
      r := by
  classical
  rw [Matrix.rank_submatrix, ← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
    Matrix.rank_diagonal]
  have hiff : ∀ z : Fin r ⊕ Fin s, Sum.elim (fun _ : Fin r => (1 : R)) (fun _ : Fin s => (0 : R)) z ≠ 0 ↔
      ∃ i, z = Sum.inl i := by
    rintro (z | z) <;> simp
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
  exact (Fintype.card_congr
    { toFun := fun i => (⟨Sum.inl i, i, rfl⟩ : {z : Fin r ⊕ Fin s // ∃ i, z = Sum.inl i})
      invFun := fun z => Classical.choose z.2
      left_inv := fun i => by
        have h := Classical.choose_spec (⟨i, rfl⟩ : ∃ j, (Sum.inl i : Fin r ⊕ Fin s) = Sum.inl j)
        exact (Sum.inl_injective h).symm
      right_inv := fun z => Subtype.ext (Classical.choose_spec z.2).symm }).symm.trans (Fintype.card_fin r)

/-- **The rank of a square matrix is kept by an embedding of its field** (Lemma 42.3 and Theorem 41.3): the normal form
`V M U = fromBlocks 1 0 0 0` over the field maps to one over the larger field, with the same invertible factors. -/
theorem matrix_rank_map_eq (φ : K →+* L) (M : Matrix m m K) : (M.map φ).rank = M.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := M.exists_rank_normal_form
  have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).1 hU
  have hVd' : IsUnit (V.map φ).det := by
    have h1 := hVd.map φ
    rw [RingHom.map_det] at h1
    exact h1
  have hUd' : IsUnit (U.map φ).det := by
    have h1 := hUd.map φ
    rw [RingHom.map_det] at h1
    exact h1
  have h' : V.map φ * M.map φ * U.map φ =
      (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) L) 0 0
        (0 : Matrix (Fin (Fintype.card m - M.rank)) (Fin (Fintype.card m - M.rank)) L)).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, apply_ite φ]
  have hr : (V.map φ * M.map φ * U.map φ).rank = (M.map φ).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUd', Matrix.rank_mul_eq_right_of_isUnit_det _ _ hVd']
  rw [← hr, h', rank_fromBlocks_one_submatrix]

end Rank

variable {n N m : Type*} [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m]
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- **The finite group bound for a multiplicative family fixing a nonzero matrix, at the rank of the identity** (Lemma
42.3 and Theorem 41.3): as `card_le_of_fixed_rays`, with the bound `3 ^ (b t²)` for any `t` at least the rank of the
identity `e`. -/
theorem card_le_of_fixed_rays_rank (φ : K₀ →+* ℂ) {S : Set (Matrix n n ℂ)} {e : Matrix n n ℂ} (he : e ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, x * y = e) (hfin : (projectiveRay ℂ '' S).Finite)
    {V : Matrix n m ℂ} (hV : V ≠ 0) (hfix : ∀ x ∈ S, x * V = V)
    (hrep : ∀ x ∈ S, ∃ (y : Matrix n n K₀) (c : ℂ), x = c • y.map φ)
    {W : Matrix n m K₀} {μ : ℂ} (hVW : V = μ • W.map φ) {t : ℕ} (ht : e.rank ≤ t) :
    Nat.card S ≤ 3 ^ (finrank ℚ K₀ * t ^ 2) := by
  classical
  have hS : S.Finite := finite_of_fixed_rays hfin hV hfix
  -- every member has entries in the field
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact hV (by rw [hVW, zero_smul])
  obtain ⟨i, j, hij⟩ : ∃ i j, W i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hV (by rw [hVW]; ext a b; simp [h a b])
  have hmem : ∀ x ∈ S, ∃ y : Matrix n n K₀, x = y.map φ := by
    intro x hx
    obtain ⟨y, c, rfl⟩ := hrep x hx
    have hfx := hfix _ hx
    rw [hVW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul] at hfx
    have hent := congrFun (congrFun hfx i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hent
    have hent' : c * φ ((y * W) i j) = φ (W i j) := by
      have := hent
      rw [mul_comm c μ, mul_assoc] at this
      exact mul_left_cancel₀ hμ this
    have hyW : (y * W) i j ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero] at hent'
      exact hij (φ.injective (by rw [map_zero, ← hent']))
    have hc : c = φ (W i j / (y * W) i j) := by
      rw [map_div₀, ← hent', mul_div_assoc, div_self (by rwa [ne_eq, map_eq_zero]), mul_one]
    refine ⟨(W i j / (y * W) i j) • y, ?_⟩
    ext a b
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hc]
  -- transport to matrices over the field
  set S' : Set (Matrix n n K₀) := {y | y.map φ ∈ S} with hS'
  have hφinj : Function.Injective (fun y : Matrix n n K₀ => y.map φ) := Matrix.map_injective φ.injective
  have himage : (fun y : Matrix n n K₀ => y.map φ) '' S' = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hmem x hx
      exact ⟨y, hx, rfl⟩
  obtain ⟨e', rfl⟩ := hmem e he
  have hS'fin : S'.Finite := hS.preimage hφinj.injOn
  have hcard : Nat.card S = Nat.card S' := by
    rw [← himage]
    exact Nat.card_image_of_injective hφinj S'
  rw [hcard]
  have hrank : finrank K₀ (LinearMap.range (Matrix.toLin' e')) ≤ t := by
    rw [Matrix.toLin'_apply']
    rw [Matrix.finrank_range_mulVecLin]
    rw [← matrix_rank_map_eq φ e']
    exact ht
  refine card_le_of_idempotent_rank hS'fin (e := e') he ?_ ?_ ?_ ?_ hrank
  · intro x hx y hy
    show (x * y).map φ ∈ S
    rw [Matrix.map_mul]
    exact hmul _ hx _ hy
  · intro x hx
    apply hφinj
    show (e' * x).map φ = x.map φ
    rw [Matrix.map_mul]
    exact hleft _ hx
  · intro x hx
    apply hφinj
    show (x * e').map φ = x.map φ
    rw [Matrix.map_mul]
    exact hright _ hx
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := hinv _ hx
    obtain ⟨z', rfl⟩ := hmem z hz
    refine ⟨z', hz, hφinj ?_⟩
    show (x * z').map φ = e'.map φ
    rw [Matrix.map_mul]
    exact hxz

/-- The conjugation by a matrix isometric on the range of a self-adjoint idempotent is injective on the matrices
supported by it. -/
theorem conj_injOn {E : Matrix N n ℂ} {e : Matrix n n ℂ} (hE : Eᴴ * E * e = e) (heh : eᴴ = e)
    {x y : Matrix n n ℂ} (hx : x = e * x * e) (hy : y = e * y * e) (h : E * x * Eᴴ = E * y * Eᴴ) : x = y := by
  have hE' : e * (Eᴴ * E) = e := by
    have := congrArg Matrix.conjTranspose hE
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, heh] at this
  have key : ∀ z : Matrix n n ℂ, z = e * z * e → Eᴴ * (E * z * Eᴴ) * E = z := by
    intro z hz
    calc Eᴴ * (E * z * Eᴴ) * E = Eᴴ * E * z * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * E * (e * z * e) * (Eᴴ * E) := by rw [← hz]
      _ = (Eᴴ * E * e) * z * (e * (Eᴴ * E)) := by simp only [Matrix.mul_assoc]
      _ = e * z * e := by rw [hE, hE']
      _ = z := hz.symm
  rw [← key x hx, ← key y hy, h]

/-- The conjugation by a matrix isometric on the range of a self-adjoint idempotent is multiplicative on the matrices
supported by it. -/
theorem conj_mul_of {E : Matrix N n ℂ} {e : Matrix n n ℂ} (hE : Eᴴ * E * e = e) (hee : e * e = e)
    {x y : Matrix n n ℂ} (hx : x * e = x) (hy : e * y = y) :
    E * x * Eᴴ * (E * y * Eᴴ) = E * (x * y) * Eᴴ := by
  have h1 : e * (Eᴴ * E) * e = e := by rw [Matrix.mul_assoc, hE, hee]
  calc E * x * Eᴴ * (E * y * Eᴴ) = E * (x * e) * Eᴴ * (E * (e * y) * Eᴴ) := by rw [hx, hy]
    _ = E * x * (e * (Eᴴ * E) * e) * y * Eᴴ := by simp only [Matrix.mul_assoc]
    _ = E * (x * e * y) * Eᴴ := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = E * (x * y) * Eᴴ := by rw [hx]

/-- **The finite group bound with field representatives through an embedding** (Lemma 42.3 and Theorem 44.4): a
multiplicative family of complex matrices with a two-sided self-adjoint identity `e` in it and right inverses
relative to `e`, fixing a nonzero matrix `V` and lying on finitely many rays, whose members, and `V`, have
representatives over a number field `K₀` of degree `b` after a fixed matrix `E` isometric on the range of `e`, has
at most `3 ^ (b t²)` members, `t` the size of the matrices: `x ↦ E x Eᴴ` is multiplicative and
injective on the family, and keeps the rank of `e`. -/
theorem card_le_of_fixed_rays_emb (φ : K₀ →+* ℂ) {S : Set (Matrix n n ℂ)} {e : Matrix n n ℂ} (he : e ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, x * y = e) (hfin : (projectiveRay ℂ '' S).Finite)
    {V : Matrix n m ℂ} (hV : V ≠ 0) (hfix : ∀ x ∈ S, x * V = V)
    (E : Matrix N n ℂ) (hE : Eᴴ * E * e = e) (heh : eᴴ = e)
    (hrep : ∀ x ∈ S, ∃ (y : Matrix N N K₀) (c : ℂ), E * x * Eᴴ = c • y.map φ)
    {W : Matrix N m K₀} {μ : ℂ} (hVW : E * V = μ • W.map φ) :
    Nat.card S ≤ 3 ^ (finrank ℚ K₀ * Fintype.card n ^ 2) := by
  classical
  have hee : e * e = e := hleft e he
  have hsupp : ∀ x ∈ S, x = e * x * e := fun x hx => by rw [hleft x hx, hright x hx]
  set f : Matrix n n ℂ → Matrix N N ℂ := fun x => E * x * Eᴴ with hf
  have finj : Set.InjOn f S := fun x hx y hy h => conj_injOn hE heh (hsupp x hx) (hsupp y hy) h
  set S' : Set (Matrix N N ℂ) := f '' S with hS'
  have hcard : Nat.card S = Nat.card S' := (Nat.card_image_of_injOn finj).symm
  rw [hcard]
  -- the linear map of the conjugation
  let fL : Matrix n n ℂ →ₗ[ℂ] Matrix N N ℂ :=
    { toFun := f
      map_add' := fun x y => by simp only [hf, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp only [hf, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hray : ∀ x, projectiveRay ℂ (f x) = Submodule.map fL (projectiveRay ℂ x) := by
    intro x
    change ℂ ∙ f x = Submodule.map fL (ℂ ∙ x)
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hrays : projectiveRay ℂ '' S' = (Submodule.map fL) '' (projectiveRay ℂ '' S) := by
    ext L
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨projectiveRay ℂ x, ⟨x, hx, rfl⟩, (hray x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, hray x⟩
  have hfin' : (projectiveRay ℂ '' S').Finite := by
    rw [hrays]
    exact hfin.image _
  have heV : e * V = V := hfix e he
  have hEEV : Eᴴ * E * V = V := by rw [← heV, ← Matrix.mul_assoc, hE]
  have hV' : E * V ≠ 0 := by
    intro h0
    apply hV
    rw [← hEEV, Matrix.mul_assoc, h0, Matrix.mul_zero]
  have hmulS : ∀ x ∈ S, ∀ y ∈ S, f x * f y = f (x * y) := fun x hx y hy =>
    conj_mul_of hE hee (hright x hx) (hleft y hy)
  refine card_le_of_fixed_rays_rank φ (S := S') (e := f e) ⟨e, he, rfl⟩ ?_ ?_ ?_ ?_ hfin' hV' ?_ ?_ hVW ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, hmul x hx y hy, (hmulS x hx y hy).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hmulS e he x hx, hleft x hx]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hmulS x hx e he, hright x hx]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hinv x hx
    exact ⟨f y, ⟨y, hy, rfl⟩, by rw [hmulS x hx y hy, hxy]⟩
  · rintro _ ⟨x, hx, rfl⟩
    change E * x * Eᴴ * (E * V) = E * V
    rw [Matrix.mul_assoc (E * x), ← Matrix.mul_assoc Eᴴ, hEEV, Matrix.mul_assoc, hfix x hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact hrep x hx
  · calc (f e).rank = (E * e * Eᴴ).rank := rfl
      _ ≤ (E * e).rank := Matrix.rank_mul_le_left _ _
      _ ≤ e.rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card n := Matrix.rank_le_card_width e

end SymPlGH.Decision.GroupBound

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Module SymPlGH.Decision.GroupBound
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Module SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd (Structure.Passage)
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

namespace WordPassages

variable {Ξ : Type} {T : LineData (BimCat F)} {Xs : Ξ → WordPassages (BimCat.bimMonoidalDagger (F := F)) T}

end WordPassages

end SymPlGH.Decision.Spaces.Pair
