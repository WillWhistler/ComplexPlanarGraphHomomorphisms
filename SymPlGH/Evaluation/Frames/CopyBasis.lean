module

public import SymPlGH.Core.SupportedRegularCoefficientMatrixUnits
public import SymPlGH.Core.HermitianProjectionCoordinates

/-!
# A commutative special dagger Frobenius algebra is COPY on a copyable orthonormal basis

See Lemma 13.19: a nonzero special dagger Frobenius algebra may also serve as a code, provided the
commutativity condition holds, and then a named point means a norm-one copied state with counit one. The coordinate
rule works with the COPY algebra of a finite set; this file supplies the set.

For a special dagger Frobenius algebra supported on the range of a projection `P` (a matrix product
`m` with unit `η`, `SupportedUnitalProduct`, `SpecialDaggerFrobeniusMatrix`) whose product is
commutative, there is a family `e : Fin k → (X → ℂ)` of orthonormal copyable idempotents,
`m (e_a ⊗ e_b) = [a = b] e_a`, summing to `η` and spanning the range of `P` (`exists_copyBasis`).

The matrix units of `exists_embeddedRegularMatrixUnits` have width one for a
commutative product. The units `e_a` are then orthogonal idempotents. The Frobenius law makes the
coproduct of `e_a` a multiple `λ e_a ⊗ e_a`, specialness gives `λ = 1`, and then
`⟨e_a, e_b⟩ = ⟨e_a ⊗ e_a, e_b ⊗ e_b⟩ = ⟨e_a, e_b⟩²`, which forces orthonormality.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Matrix units of a commutative supported product have width one. -/
theorem width_eq_one_of_comm {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (U : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) P m η)
    (comm : ∀ x y : Matrix X Unit ℂ, m * columnTensor x y = m * columnTensor y x) (a : Fin U.blocks) :
    U.width a = 1 := by
  have pos := U.positive a
  by_contra h
  have two : 1 < U.width a := by omega
  let i₀ : Fin (U.width a) := ⟨0, pos⟩
  let i₁ : Fin (U.width a) := ⟨1, two⟩
  have ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let f := fun i j => (U.column a i j).map (algebraMap ℂ ℂ)
  have h01 : m * columnTensor (f i₀ i₁) (f i₁ i₀) = f i₀ i₀ := by
    have := U.same a i₀ i₁ i₁ i₀; simpa [f] using this
  have h10 : m * columnTensor (f i₁ i₀) (f i₀ i₁) = f i₁ i₁ := by
    have := U.same a i₁ i₀ i₀ i₁; simpa [f] using this
  have eq : f i₀ i₀ = f i₁ i₁ := by rw [← h01, ← h10, comm]
  have h00 : m * columnTensor (f i₀ i₀) (f i₀ i₀) = f i₀ i₀ := by
    have := U.same a i₀ i₀ i₀ i₀; simpa [f] using this
  have hz : m * columnTensor (f i₀ i₀) (f i₁ i₁) = 0 := by
    have := U.same a i₀ i₀ i₁ i₁; simpa [f, ne] using this
  rw [← eq, h00] at hz
  exact U.nonzero a i₀ i₀ hz

section Copyable

variable {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {k : ℕ}
  {e : Fin k → Matrix X Unit ℂ}

/-- Step A: multiplication by an idempotent of the family is rank one. -/
theorem mul_columnTensor_eq_smul (idem : P * P = P) (supp : SupportedUnitalProduct P m η)
    (prod : ∀ a b, m * columnTensor (e a) (e b) = if a = b then e a else 0)
    (span : Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints P) (a : Fin k)
    (v : Matrix X Unit ℂ) : ∃ c : ℂ, m * columnTensor (e a) v = c • e a := by
  have mem : P * v ∈ Submodule.span ℂ (Set.range e) := by
    rw [span]; change P * (P * v) = P * v; rw [← Matrix.mul_assoc, idem]
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp mem
  refine ⟨c a, ?_⟩
  have h1 : m * columnTensor (e a) v = m * columnTensor (e a) (P * v) := by
    conv_lhs => rw [← supp.right_input]
    rw [Matrix.mul_assoc, kronecker_mul_columnTensor, Matrix.one_mul]
  rw [h1, ← hc]
  have lin : columnTensor (e a) (∑ b, c b • e b) = ∑ b, c b • columnTensor (e a) (e b) := by
    ext ⟨i, j⟩ u
    simp only [columnTensor_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [lin, Matrix.mul_sum]
  simp only [Matrix.mul_smul, prod]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Steps B–D: each idempotent of the family is copied by the coproduct. -/
theorem adjoint_mul_eq_columnTensor (idem : P * P = P) (supp : SupportedUnitalProduct P m η)
    (dagger : SpecialDaggerFrobeniusMatrix m η P) (comm : ∀ x y z, m x (y, z) = m x (z, y))
    (prod : ∀ a b, m * columnTensor (e a) (e b) = if a = b then e a else 0)
    (span : Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints P)
    (nonzero : ∀ a, e a ≠ 0) (a : Fin k) :
    mᴴ * e a = columnTensor (e a) (e a) := by
  have frob : mᴴ * e a = (multiplyFirstPair m) * columnTensor (e a) (mᴴ * e a) := by
    calc mᴴ * e a = mᴴ * (m * columnTensor (e a) (e a)) := by simp only [prod, ↓reduceIte]
      _ = (mᴴ * m) * columnTensor (e a) (e a) := by rw [Matrix.mul_assoc]
      _ = _ := by
        rw [dagger.frobenius, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          kronecker_mul_columnTensor, Matrix.one_mul]
  set w := mᴴ * e a with hw
  have key : ∀ y z, w (y, z) () = (m * columnTensor (e a) (fun x _ => w (x, z) ())) y () := by
    intro y z
    conv_lhs => rw [frob]
    simp only [multiplyFirstPair, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
      Matrix.kronecker_apply, columnTensor_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl
  have slice : ∀ z, ∃ c : ℂ, ∀ y, w (y, z) () = c * e a y () := by
    intro z
    obtain ⟨c, hc⟩ := mul_columnTensor_eq_smul idem supp prod span a (fun x _ => w (x, z) ())
    refine ⟨c, fun y => ?_⟩
    rw [key, hc]; rfl
  choose c hc using slice
  -- C: symmetry of the coproduct
  have symm : ∀ y z, w (y, z) () = w (z, y) () := by
    intro y z
    simp only [hw, Matrix.mul_apply, Matrix.conjTranspose_apply, comm]
  obtain ⟨y₀, u, hy₀⟩ : ∃ y₀ u, e a y₀ u ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact nonzero a (Matrix.ext fun y u => hall y u)
  cases u
  set lam := c y₀ / e a y₀ () with hlam
  have form : ∀ y z, w (y, z) () = lam * (e a y () * e a z ()) := by
    intro y z
    have h1 := hc z y
    have h2 : w (y₀, z) () = w (z, y₀) () := symm y₀ z
    rw [hc z y₀, hc y₀ z] at h2
    -- c z * e a y₀ = c y₀ * e a z
    have cz : c z = lam * e a z () := by
      rw [hlam]; field_simp; linear_combination h2
    rw [h1, cz]; ring
  -- D: specialness fixes the scalar
  have wcol : w = lam • columnTensor (e a) (e a) := by
    ext ⟨y, z⟩ u; cases u
    rw [form]; simp [columnTensor_apply]
  have fixed : P * e a = e a := by
    have : e a ∈ frobeniusSupportedPoints P := span ▸ Submodule.subset_span ⟨a, rfl⟩
    exact this
  have mw : m * w = e a := by rw [hw, ← Matrix.mul_assoc, dagger.special, fixed]
  simp only [wcol, Matrix.mul_smul, prod, ↓reduceIte] at mw
  have lam1 : lam = 1 := by
    have := congrFun (congrFun mw y₀) ()
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact (mul_eq_right₀ hy₀).mp this
  rw [wcol, lam1, one_smul]

/-- The inner product of two column tensors of a column with itself. -/
theorem columnTensor_inner (x y : Matrix X Unit ℂ) :
    ((columnTensor x x)ᴴ * columnTensor y y) () () = (xᴴ * y) () () * (xᴴ * y) () () := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columnTensor_apply, Fintype.sum_prod_type,
    star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Step E: copied orthogonal idempotents are orthonormal. -/
theorem orthonormal_of_copied
    (prod : ∀ a b, m * columnTensor (e a) (e b) = if a = b then e a else 0)
    (copy : ∀ a, mᴴ * e a = columnTensor (e a) (e a)) (nonzero : ∀ a, e a ≠ 0) (a b : Fin k) :
    ((e a)ᴴ * e b) () () = if a = b then 1 else 0 := by
  have sq : ∀ a b, ((e a)ᴴ * e b) () () = ((e a)ᴴ * e b) () () * ((e a)ᴴ * e b) () () := by
    intro a b
    have h : (e a)ᴴ * e b = (e a)ᴴ * (m * columnTensor (e b) (e b)) := by
      simp only [prod, ↓reduceIte]
    have adjm : (e a)ᴴ * m = (mᴴ * e a)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    conv_lhs => rw [h, ← Matrix.mul_assoc, adjm, copy, columnTensor_inner]
  have norm_ne : ∀ a, ((e a)ᴴ * e a) () () ≠ 0 := by
    intro a h
    apply nonzero a
    have : star (fun i => e a i ()) ⬝ᵥ (fun i => e a i ()) = 0 := by
      simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using h
    rw [dotProduct_star_self_eq_zero] at this
    ext i u; cases u; exact congrFun this i
  have zero_or_one : ∀ a b, ((e a)ᴴ * e b) () () = 0 ∨ ((e a)ᴴ * e b) () () = 1 := by
    intro a b
    have h := sq a b
    have : ((e a)ᴴ * e b) () () * (((e a)ᴴ * e b) () () - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    exact (zero_or_one a a).resolve_left (norm_ne a)
  · simp only [hab, ↓reduceIte]
    refine (zero_or_one a b).resolve_right fun h1 => nonzero a ?_
    have one_a := (zero_or_one a a).resolve_left (norm_ne a)
    have one_b := (zero_or_one b b).resolve_left (norm_ne b)
    have h1' : ((e b)ᴴ * e a) () () = 1 := by
      have : ((e b)ᴴ * e a) () () = star (((e a)ᴴ * e b) () ()) := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      rw [this, h1, star_one]
    -- `e a = e b`, since their difference has norm zero
    have diff : star (fun i => (e a - e b) i ()) ⬝ᵥ (fun i => (e a - e b) i ()) = 0 := by
      have expand : star (fun i => (e a - e b) i ()) ⬝ᵥ (fun i => (e a - e b) i ()) =
          ((e a)ᴴ * e a) () () - ((e a)ᴴ * e b) () () - ((e b)ᴴ * e a) () () + ((e b)ᴴ * e b) () () := by
        simp only [dotProduct, Pi.star_apply, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, star_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [expand, one_a, one_b, h1, h1']; ring
    rw [dotProduct_star_self_eq_zero] at diff
    have eq : e a = e b := by
      ext i u; cases u
      have := congrFun diff i
      simpa [sub_eq_zero] using this
    have p1 := prod a b
    simp only [hab, ↓reduceIte] at p1
    have p2 := prod a a
    simp only [↓reduceIte] at p2
    rw [← eq] at p1
    rw [p2] at p1
    exact p1

end Copyable

/-- **A commutative special dagger Frobenius algebra on the range of a projection has an
orthonormal basis of copyable idempotents** (Lemma 13.19, codes given as Frobenius algebras):
`m (e_a ⊗ e_b) = [a = b] e_a`, `m† e_a = e_a ⊗ e_a`, `∑ e_a = η`, orthonormal, spanning the range
of `P`. -/
theorem exists_copyBasis (P : Matrix X X ℂ) (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (idem : P * P = P) (adj : Pᴴ = P) (supp : SupportedUnitalProduct P m η)
    (dagger : SpecialDaggerFrobeniusMatrix m η P) (comm : ∀ x y z, m x (y, z) = m x (z, y)) :
    ∃ (k : ℕ) (e : Fin k → Matrix X Unit ℂ),
      (∀ a b, m * columnTensor (e a) (e b) = if a = b then e a else 0) ∧
      (∑ a, e a = η) ∧
      (∀ a b, ((e a)ᴴ * e b) () () = if a = b then 1 else 0) ∧
      Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints P ∧
      (∀ a, mᴴ * e a = columnTensor (e a) (e a)) := by
  obtain ⟨d, E, iso, range⟩ := hermitianProjection_coordinates P idem adj
  have readId : ∀ {I J : Type} (M : Matrix I J ℂ), M.map (algebraMap ℂ ℂ) = M := by
    intro I J M; ext i j; simp
  obtain ⟨U⟩ := exists_embeddedRegularMatrixUnits (K := ℂ) supp E iso range m (readId m) η (readId η)
    P (readId P) dagger (starRingEnd ℂ) (fun c => by simp)
  have commCol : ∀ x y : Matrix X Unit ℂ, m * columnTensor x y = m * columnTensor y x := by
    intro x y
    ext i u
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [comm]; ring
  have w1 := width_eq_one_of_comm U commCol
  have only : ∀ a (i : Fin (U.width a)), i = ⟨0, U.positive a⟩ := fun a i =>
    Fin.ext (by have h := lt_of_lt_of_eq i.isLt (w1 a); simp only; omega)
  let e : Fin U.blocks → Matrix X Unit ℂ := fun a =>
    (U.column a ⟨0, U.positive a⟩ ⟨0, U.positive a⟩).map (algebraMap ℂ ℂ)
  have prod : ∀ a b, m * columnTensor (e a) (e b) = if a = b then e a else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have := U.same a ⟨0, U.positive a⟩ ⟨0, U.positive a⟩ ⟨0, U.positive a⟩ ⟨0, U.positive a⟩
      simpa [e] using this
    · have := U.different a b hab ⟨0, U.positive a⟩ ⟨0, U.positive a⟩ ⟨0, U.positive b⟩
        ⟨0, U.positive b⟩
      simpa [e, hab] using this
  have sum : ∑ a, e a = η := by
    refine Eq.trans ?_ U.resolves
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single ⟨0, U.positive a⟩]
    · intro i _ hi; exact absurd (only a i) hi
    · simp
  have span : Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints P := by
    rw [← U.span]
    congr 1
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a, (⟨0, U.positive a⟩, ⟨0, U.positive a⟩)⟩, rfl⟩
    · rintro ⟨⟨a, i, j⟩, rfl⟩
      refine ⟨a, ?_⟩
      simp only [e]
      rw [only a i, only a j]
  have nonzero : ∀ a, e a ≠ 0 := fun a => U.nonzero a _ _
  have copy := adjoint_mul_eq_columnTensor idem supp dagger comm prod span nonzero
  exact ⟨U.blocks, e, prod, sum, orthonormal_of_copied prod copy nonzero, span, copy⟩

end SymPlGH.Evaluation.Frames
