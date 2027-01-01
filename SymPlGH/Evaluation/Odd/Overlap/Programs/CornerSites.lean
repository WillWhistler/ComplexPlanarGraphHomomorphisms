module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The site structure of corner sites

Theorem 15.22.

The embedding `φ_c(X) = V_c X V_c^*` of a corner site is a homomorphism of graded algebras: it
intertwines the products (`mul_intertwine`), the graded exchanges (`swap_intertwine`) and the parity
operators (`parity_intertwine`); with `Φ^* Φ = 1` the compressions of the product, unit, trace and
exchange of the base sites are those of the corner sites.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Corner

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet} {D : CornerData L S S'}
  {conj : L.K →+* L.K}

/-- The corner columns are orthonormal. -/
theorem orth' (laws : CornerLaws D conj) (c : Fin S'.types) (a b : Fin (S'.spin c)) :
    ∑ s, D.V c s a * conj (D.V c s b) = if a = b then 1 else 0 := by
  rw [show (∑ s, D.V c s a * conj (D.V c s b)) = ∑ s, conj (D.V c s b) * D.V c s a from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, laws.orth]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- The compression of a tensor that `Φ` intertwines with a corner tensor is that tensor. -/
theorem compress_of_intertwine (laws : CornerLaws D conj) {X Y : List (Fin S'.types)}
    (f : SiteTensor L S (baseWord D.base X) (baseWord D.base Y)) (f' : SiteTensor L S' X Y)
    (h : toM f * Φ D conj X = Φ D conj Y * toM f') : compress D conj f = f' := by
  unfold compress
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Φ_orth laws, Matrix.one_mul]
  rfl

/-- Compression to corner sites sends the identity to the identity. -/
theorem compress_one (laws : CornerLaws D conj) (X : List (Fin S'.types)) :
    compress D conj (1 : SiteTensor L S (baseWord D.base X) (baseWord D.base X)) = 1 := by
  apply compress_of_intertwine laws
  change (1 : Matrix _ _ L.K) * Φ D conj X = Φ D conj X * 1
  rw [Matrix.one_mul, Matrix.mul_one]

/-- Compression of a product inserts the corner projection between the factors. -/
theorem compress_mul {X Y Z : List (Fin S'.types)}
    (g : SiteTensor L S (baseWord D.base Y) (baseWord D.base Z))
    (f : SiteTensor L S (baseWord D.base X) (baseWord D.base Y)) :
    compress D conj g * compress D conj f =
      compress D conj (g * toS (Φ D conj Y * adjM conj (Φ D conj Y)) * f) := by
  change (adjM conj (Φ D conj Z) * toM g * Φ D conj Y) * (adjM conj (Φ D conj Y) * toM f * Φ D conj X) =
    adjM conj (Φ D conj Z) * (toM g * (Φ D conj Y * adjM conj (Φ D conj Y)) * toM f) * Φ D conj X
  simp only [Matrix.mul_assoc]

/-- Compression is homogeneous. -/
theorem compress_smul {X Y : List (Fin S'.types)} (k : L.K)
    (f : SiteTensor L S (baseWord D.base X) (baseWord D.base Y)) :
    compress D conj (k • f) = k • compress D conj f := by
  unfold compress
  change adjM conj (Φ D conj Y) * (k • toM f) * Φ D conj X = _
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Compression commutes with adjoints. -/
theorem compress_adj (laws : CornerLaws D conj) {X Y : List (Fin S'.types)}
    (f : SiteTensor L S (baseWord D.base X) (baseWord D.base Y)) :
    compress D conj (siteAdj conj f) = siteAdj conj (compress D conj f) := by
  unfold compress
  change adjM conj (Φ D conj X) * adjM conj (toM f) * Φ D conj Y =
    adjM conj (adjM conj (Φ D conj Y) * toM f * Φ D conj X)
  rw [adjM_mul, adjM_mul]
  have : adjM conj (adjM conj (Φ D conj Y)) = Φ D conj Y := by
    ext; simp [adjM, laws.involutive]
  rw [this, Matrix.mul_assoc]

/-- The corner isometry intertwines the site multiplications. -/
theorem mul_intertwine (laws : CornerLaws D conj) (c : Fin S'.types) :
    toM (siteMul (S := S) (D.base c) : SiteTensor L S [D.base c, D.base c] [D.base c]) *
        Φ D conj [c, c] =
      Φ D conj [c] * toM (siteMul (S := S') c : SiteTensor L S' [c, c] [c]) := by
  ext ⟨⟨y1, y2⟩, ⟨⟩⟩ ⟨⟨a1, b1⟩, ⟨⟨a2, b2⟩, ⟨⟩⟩⟩
  simp only [toM, Matrix.mul_apply, Fintype.sum_prod_type, siteMul, Matrix.of_apply, Φ, φ,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.one_apply_eq, mul_one, ite_mul, one_mul, zero_mul]
  simp only [ite_and]
  have lhs : ∀ x : Fin (S.spin (D.base c)), (∑ x_1, ∑ x_2, ∑ x_3,
      if x_1 = x_2 then if y1 = x then if y2 = x_3 then
        D.V c x a1 * conj (D.V c x_1 b1) * (D.V c x_2 a2 * conj (D.V c x_3 b2)) else 0 else 0 else 0) =
      if y1 = x then D.V c x a1 * conj (D.V c y2 b2) * (if b1 = a2 then 1 else 0) else 0 := by
    intro x
    by_cases hx : y1 = x
    · subst hx
      simp only [ite_true]
      rw [← laws.orth c b1 a2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single y2]
        · simp only [ite_true]
          ring
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hx]
  simp only [lhs]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  by_cases hb : b1 = a2
  · simp [hb]
  · simp [hb]

/-- Compression sends the site unit to the corner site unit. -/
theorem compress_unit (laws : CornerLaws D conj) (c : Fin S'.types) :
    compress D conj (siteUnit (S := S) (D.base c) : SiteTensor L S [] [D.base c]) =
      (siteUnit (S := S') c : SiteTensor L S' [] [c]) := by
  ext ⟨⟨a, b⟩, ⟨⟩⟩ ⟨⟩
  simp only [compress, toM, Matrix.mul_apply, adjM, Matrix.transpose_apply, Matrix.map_apply,
    Φ, φ, Matrix.of_apply, siteUnit, Fintype.sum_prod_type, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.one_apply_eq, mul_one, map_mul, laws.involutive, mul_ite,
    mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [laws.orth]

/-- Compression sends the site trace to the corner site trace. -/
theorem compress_trace (laws : CornerLaws D conj) (c : Fin S'.types) :
    compress D conj (siteTrace (S := S) (D.base c) : SiteTensor L S [D.base c] []) =
      (siteTrace (S := S') c : SiteTensor L S' [c] []) := by
  ext ⟨⟩ ⟨⟨a, b⟩, ⟨⟩⟩
  simp only [compress, toM, Matrix.mul_apply, adjM, Matrix.transpose_apply, Matrix.map_apply,
    Φ, φ, Matrix.of_apply, siteTrace, Fintype.sum_prod_type, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.one_apply_eq, mul_one, one_mul, map_one, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [orth' laws]

/-- Under the corner laws, the site corner map only connects indices of equal parity. -/
theorem φ_parity (laws : CornerLaws D conj) (c : Fin S'.types) (y : SiteIdx S (D.base c))
    (x : SiteIdx S' c) (h : φ D conj c y x ≠ 0) : siteParity S y = siteParity S' x := by
  simp only [φ, Matrix.of_apply] at h
  have h1 : D.V c y.1 x.1 ≠ 0 := left_ne_zero_of_mul h
  have h2 : D.V c y.2 x.2 ≠ 0 := fun z => right_ne_zero_of_mul h (by rw [z, map_zero])
  simp only [siteParity, laws.homog c _ _ h1, laws.homog c _ _ h2]

/-- The corner isometry preserves parity. -/
theorem Φ_parity (laws : CornerLaws D conj) : ∀ (X : List (Fin S'.types))
    (y : WordSiteIdx S (baseWord D.base X)) (x : WordSiteIdx S' X),
    Φ D conj X y x ≠ 0 → wordParity S y = wordParity S' x
  | [], _, _, _ => rfl
  | c :: X, y, x, h => by
    simp only [Φ, Matrix.of_apply] at h
    change siteParity S y.1 + wordParity S y.2 = siteParity S' x.1 + wordParity S' x.2
    rw [φ_parity laws c _ _ (left_ne_zero_of_mul h), Φ_parity laws X _ _ (right_ne_zero_of_mul h)]

/-- The corner isometry intertwines the parity operators. -/
theorem parity_intertwine (laws : CornerLaws D conj) (X : List (Fin S'.types)) :
    toM (parityOp (baseWord D.base X) : SiteTensor L S _ _) * Φ D conj X =
      Φ D conj X * toM (parityOp X : SiteTensor L S' X X) := by
  ext y x
  simp only [toM, parityOp, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : Φ D conj X y x = 0
  · simp [h]
  · rw [Φ_parity laws X y x h, mul_comm]

/-- The corner isometry intertwines the site swaps. -/
theorem swap_intertwine (laws : CornerLaws D conj) (c c' : Fin S'.types) :
    toM (siteSwap (S := S) (D.base c) (D.base c') : SiteTensor L S _ _) * Φ D conj [c, c'] =
      Φ D conj [c', c] * toM (siteSwap (S := S') c c' : SiteTensor L S' [c, c'] [c', c]) := by
  ext ⟨y1, ⟨y2, ⟨⟩⟩⟩ ⟨x1, ⟨x2, ⟨⟩⟩⟩
  have lhs : (toM (siteSwap (S := S) (D.base c) (D.base c') : SiteTensor L S _ _) * Φ D conj [c, c'])
      (y1, (y2, ())) (x1, (x2, ())) =
      sgn L.K (siteParity S y2 * siteParity S y1) * (φ D conj c y2 x1 * φ D conj c' y1 x2) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (y2, (y1, ()))]
    · simp [toM, siteSwap, Φ]
    · rintro ⟨v1, ⟨v2, ⟨⟩⟩⟩ _ hv
      have : ¬ (y1 = v2 ∧ y2 = v1) := fun h => hv (by rw [h.1, h.2])
      simp [toM, siteSwap, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have rhs : (Φ D conj [c', c] * toM (siteSwap (S := S') c c' : SiteTensor L S' [c, c'] [c', c]))
      (y1, (y2, ())) (x1, (x2, ())) =
      (φ D conj c' y1 x2 * φ D conj c y2 x1) * sgn L.K (siteParity S' x1 * siteParity S' x2) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x2, (x1, ()))]
    · simp [toM, siteSwap, Φ]
    · rintro ⟨w1, ⟨w2, ⟨⟩⟩⟩ _ hw
      have : ¬ (w1 = x2 ∧ w2 = x1) := fun h => hw (by rw [h.1, h.2])
      simp [toM, siteSwap, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [lhs, rhs]
  by_cases h1 : φ D conj c y2 x1 = 0
  · simp [h1]
  by_cases h2 : φ D conj c' y1 x2 = 0
  · simp [h2]
  rw [φ_parity laws c _ _ h1, φ_parity laws c' _ _ h2]
  ring

end Corner

end SymPlGH.Evaluation.Odd.Overlap
