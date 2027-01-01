module

public import SymPlGH.Paper.Section15StepsBundlesObject

/-!
# Section 15.11, Lemma 15.56 (v): balancing beside a Frobenius algebra

The balancing projection of the proof of Lemma 15.56, (v), in coordinates. A wire `H` with a contraction
`β : H ⊗ E → H`, a wire `N` with a map `K : N → E ⊗ N` (for the lift, `N = X ⊗ M` and `K` the insertion into `M`
followed by the passage of `X` through the host), the projection `Π = (β ⊗ 1)(1 ⊗ K)`. Beside a Frobenius algebra `ℛ`
(product `m`) that passes `E` and `N` (passages `Φ_E`, `Φ_N`) and for which `K` is natural, the same construction with
`ℛ` beside every wire — the contraction multiplying the two factors `ℛ` after the first has passed `E`, the map `K`
splitting `ℛ` by the coproduct and carrying one factor back through `N` — is `J (Π ⊗ 1) J^*`, for the isometry `J`
that splits `ℛ` and carries one factor back through `N` to sit beside `H`.

* `absPi`, `absBetaT`, `absKT`, `absPiT`, `absJ`: the constructions in coordinates;
* `absJ_pi_absJ`: `J (Π ⊗ 1) J^* = Π~`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Abstract

variable {H E N R : Type} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype N] [DecidableEq N]
  [Fintype R] [DecidableEq R]

/-- `Π = (β ⊗ 1)(1 ⊗ K)` on `H ⊗ N`. -/
def absPi (β : Matrix H (H × E) ℂ) (K : Matrix (E × N) N ℂ) : Matrix (H × N) (H × N) ℂ :=
  Matrix.of fun p q => ∑ e, β p.1 (q.1, e) * K (e, p.2) q.2

/-- The contraction beside `ℛ`: the factor `ℛ` of `H` passes `E`, then the two factors are multiplied. -/
def absBetaT (β : Matrix H (H × E) ℂ) (ΦE : Matrix (E × R) (R × E) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix (H × R) ((H × R) × (E × R)) ℂ :=
  Matrix.of fun p q => ∑ e', ∑ r₁', β p.1 (q.1.1, e') * m p.2 (r₁', q.2.2) * ΦE (e', r₁') (q.1.2, q.2.1)

/-- The map `K` beside `ℛ`: `ℛ` splits by the coproduct and its first factor passes back through `N`. -/
def absKT (K : Matrix (E × N) N ℂ) (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix ((E × R) × (N × R)) (N × R) ℂ :=
  Matrix.of fun p q => ∑ n', ∑ z, K (p.1.1, n') q.1 * star (ΦN (n', z) (p.1.2, p.2.1)) * star (m q.2 (z, p.2.2))

/-- The projection beside `ℛ`: `(β~ ⊗ 1)(1 ⊗ K~)`. -/
def absPiT (β : Matrix H (H × E) ℂ) (K : Matrix (E × N) N ℂ) (ΦE : Matrix (E × R) (R × E) ℂ)
    (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) : Matrix ((H × R) × (N × R)) ((H × R) × (N × R)) ℂ :=
  Matrix.of fun p q => ∑ e, ∑ ra, absBetaT β ΦE m p.1 (q.1, (e, ra)) * absKT K ΦN m ((e, ra), p.2) q.2

/-- The isometry `J`: `ℛ` splits by the coproduct and its first factor passes back through `N`. -/
def absJ (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ) : Matrix ((H × R) × (N × R)) ((H × N) × R) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then ∑ x, star (ΦN (q.1.2, x) (p.1.2, p.2.1)) * star (m q.2 (x, p.2.2)) else 0

/-- Five sums with the last three first. -/
theorem sum_perm5_front {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e = ∑ p : C × D × F × A × B, f p.2.2.2.1 p.2.2.2.2 p.1 p.2.1 p.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Six sums with the fourth moved last. -/
theorem sum_perm6b {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ d, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g =
      ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ d, f a b c d e g =
      ∑ p : A × B × C × F × G × D, f p.1 p.2.1 p.2.2.1 p.2.2.2.2.2 p.2.2.2.1 p.2.2.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.2.1)
      invFun := fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.2.2, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Eight sums in the order `1 5 6 7 8 3 4 2`. -/
theorem sum_perm8 {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    [Fintype I] [Fintype L] (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l =
      ∑ a, ∑ e, ∑ g, ∑ i, ∑ l, ∑ c, ∑ d, ∑ b, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l =
      ∑ p : A × B × C × D × F × G × I × L,
        f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ e, ∑ g, ∑ i, ∑ l, ∑ c, ∑ d, ∑ b, f a b c d e g i l =
      ∑ p : A × F × G × I × L × C × D × B,
        f p.1 p.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Six sums in the order `5 1 4 6 3 2`. -/
theorem sum_perm6d {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ e, ∑ a, ∑ d, ∑ g, ∑ c, ∑ b, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ a, ∑ d, ∑ g, ∑ c, ∑ b, f a b c d e g = ∑ p : F × A × D × G × C × B, f p.2.1 p.2.2.2.2.2 p.2.2.2.2.1 p.2.2.1 p.1 p.2.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.1, p.1, p.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.1)
      invFun := fun p => (p.2.1, p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.1, p.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Six sums in the order `6 4 5 2 1 3`. -/
theorem sum_perm6e {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ g, ∑ d, ∑ e, ∑ b, ∑ a, ∑ c, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ g, ∑ d, ∑ e, ∑ b, ∑ a, ∑ c, f a b c d e g = ∑ p : G × D × F × B × A × C, f p.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2 p.2.1 p.2.2.1 p.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.2, p.2.2.2.1, p.2.2.2.2.1, p.2.1, p.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2, p.2.1, p.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

variable (β : Matrix H (H × E) ℂ) (K : Matrix (E × N) N ℂ) (ΦE : Matrix (E × R) (R × E) ℂ)
  (ΦN : Matrix (N × R) (R × N) ℂ) (m : Matrix R (R × R) ℂ)

/-- **Balancing beside a Frobenius algebra**: `J (Π ⊗ 1) J^* = Π~`, for `ℛ` with the Frobenius law, passing `N`
unitarily with the product law, and `K` natural for the passages. -/
theorem absJ_pi_absJ
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hP : ∀ (ra : R) (n n₂ : N) (y z : R), ∑ x, star (ΦN (n₂, x) (ra, n)) * m x (y, z) =
      ∑ a, ∑ b, ∑ n₄, m ra (a, b) * star (ΦN (n₂, y) (a, n₄)) * star (ΦN (n₄, z) (b, n)))
    (hU : ΦNᴴ * ΦN = 1)
    (hK : ∀ (e : E) (n₂ : N) (y r₁ : R) (n₁ : N), ∑ n₃, K (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) =
      ∑ e', ∑ n₄, ∑ k, ΦE (e, k) (r₁, e') * ΦN (n₂, y) (k, n₄) * K (e', n₄) n₁) :
    absJ (H := H) ΦN m * (absPi β K ⊗ₖ (1 : Matrix R R ℂ)) * (absJ (H := H) ΦN m)ᴴ = absPiT β K ΦE ΦN m := by
  have hUe : ∀ (a k : R) (n₄ n₄' : N), ∑ n₂, ∑ y, star (ΦN (n₂, y) (a, n₄)) * ΦN (n₂, y) (k, n₄') =
      if (a, n₄) = (k, n₄') then 1 else 0 := by
    intro a k n₄ n₄'
    have := congrFun (congrFun hU (a, n₄)) (k, n₄')
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hKU : ∀ (e : E) (a : R) (n₄ : N) (r₁ : R) (n₁ : N),
      ∑ n₂, ∑ y, ∑ n₃, star (ΦN (n₂, y) (a, n₄)) * K (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) =
        ∑ e', ΦE (e, a) (r₁, e') * K (e', n₄) n₁ := by
    intro e a n₄ r₁ n₁
    have s1 : ∀ n₂ y, ∑ n₃, star (ΦN (n₂, y) (a, n₄)) * K (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) =
        ∑ e', ∑ n₄', ∑ k, ΦE (e, k) (r₁, e') * K (e', n₄') n₁ *
          (star (ΦN (n₂, y) (a, n₄)) * ΦN (n₂, y) (k, n₄')) := by
      intro n₂ y
      calc ∑ n₃, star (ΦN (n₂, y) (a, n₄)) * K (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁)
          = star (ΦN (n₂, y) (a, n₄)) * ∑ n₃, K (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = star (ΦN (n₂, y) (a, n₄)) * ∑ e', ∑ n₄', ∑ k, ΦE (e, k) (r₁, e') * ΦN (n₂, y) (k, n₄') * K (e', n₄') n₁ := by
            rw [hK]
        _ = _ := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              ring
    simp only [s1]
    rw [sum_perm5_front]
    calc (∑ e', ∑ n₄', ∑ k, ∑ n₂, ∑ y, ΦE (e, k) (r₁, e') * K (e', n₄') n₁ *
          (star (ΦN (n₂, y) (a, n₄)) * ΦN (n₂, y) (k, n₄')))
        = ∑ e', ∑ n₄', ∑ k, ΦE (e, k) (r₁, e') * K (e', n₄') n₁ *
            (∑ n₂, ∑ y, star (ΦN (n₂, y) (a, n₄)) * ΦN (n₂, y) (k, n₄')) := by
          simp only [Finset.mul_sum]
      _ = _ := by
          simp only [hUe, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [Finset.sum_comm, Fintype.sum_eq_single a (fun k hk => by simp [Ne.symm hk]),
            Fintype.sum_eq_single n₄ (fun n hn => by simp [Ne.symm hn])]
          simp
  ext ⟨⟨h, ra⟩, ⟨n, rb⟩⟩ ⟨⟨h₁, r₁⟩, ⟨n₁, r₂⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, absJ, absPi, of_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, apply_ite star, star_sum, star_mul', star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_one]
  simp only [absPiT, absBetaT, absKT, of_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm6d]
  have e1 : ∀ (e : E) (n₃ n₂ : N) (x y : R), ∑ r, star (ΦN (n₂, x) (ra, n)) * star (m r (x, rb)) *
      (β h (h₁, e) * K (e, n₂) n₃) * (ΦN (n₃, y) (r₁, n₁) * m r (y, r₂)) =
      ∑ z, star (ΦN (n₂, x) (ra, n)) * (β h (h₁, e) * K (e, n₂) n₃) * ΦN (n₃, y) (r₁, n₁) *
        (m x (y, z) * star (m r₂ (z, rb))) := by
    intro e n₃ n₂ x y
    calc _ = star (ΦN (n₂, x) (ra, n)) * (β h (h₁, e) * K (e, n₂) n₃) * ΦN (n₃, y) (r₁, n₁) *
          ∑ r, star (m r (x, rb)) * m r (y, r₂) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← hF x rb y r₂, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₂ _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e1 e n₃ n₂ x y).trans ?_
  rw [sum_perm6b]
  have e2 : ∀ (e : E) (n₃ n₂ : N) (y z : R), ∑ x, star (ΦN (n₂, x) (ra, n)) * (β h (h₁, e) * K (e, n₂) n₃) *
      ΦN (n₃, y) (r₁, n₁) * (m x (y, z) * star (m r₂ (z, rb))) =
      ∑ a, ∑ b, ∑ n₄, (β h (h₁, e) * K (e, n₂) n₃) * ΦN (n₃, y) (r₁, n₁) * star (m r₂ (z, rb)) *
        (m ra (a, b) * star (ΦN (n₂, y) (a, n₄)) * star (ΦN (n₄, z) (b, n))) := by
    intro e n₃ n₂ y z
    calc _ = (β h (h₁, e) * K (e, n₂) n₃) * ΦN (n₃, y) (r₁, n₁) * star (m r₂ (z, rb)) *
          ∑ x, star (ΦN (n₂, x) (ra, n)) * m x (y, z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hP ra n n₂ y z]; simp only [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₂ _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => e2 e n₃ n₂ y z).trans ?_
  rw [sum_perm8]
  have e3 : ∀ (e : E) (z a b : R) (n₄ : N), ∑ n₂, ∑ y, ∑ n₃, (β h (h₁, e) * K (e, n₂) n₃) * ΦN (n₃, y) (r₁, n₁) *
      star (m r₂ (z, rb)) * (m ra (a, b) * star (ΦN (n₂, y) (a, n₄)) * star (ΦN (n₄, z) (b, n))) =
      ∑ e', β h (h₁, e) * m ra (a, b) * star (ΦN (n₄, z) (b, n)) * star (m r₂ (z, rb)) *
        (ΦE (e, a) (r₁, e') * K (e', n₄) n₁) := by
    intro e z a b n₄
    calc _ = β h (h₁, e) * m ra (a, b) * star (ΦN (n₄, z) (b, n)) * star (m r₂ (z, rb)) *
          ∑ n₂, ∑ y, ∑ n₃, star (ΦN (n₂, y) (a, n₄)) * K (e, n₂) n₃ * ΦN (n₃, y) (r₁, n₁) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            ring
      _ = _ := by rw [hKU e a n₄ r₁ n₁, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n₄ _ => e3 e z a b n₄).trans ?_
  rw [sum_perm6e]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Abstract

section Tilde

variable {A B C R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype R] [DecidableEq R]

/-- **A map of two wires beside `ℛ`**: the factor `ℛ` of the first wire passes the second, then the two factors are
multiplied (the concatenation over `𝒩 ⊗ ℛ` read through `Γ`, Lemma 15.56, (i)). -/
def tilde2 (f : Matrix C (A × B) ℂ) (ΦB : Matrix (B × R) (R × B) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix (C × R) ((A × R) × (B × R)) ℂ :=
  Matrix.of fun p q => ∑ b', ∑ r, f p.1 (q.1.1, b') * m p.2 (r, q.2.2) * ΦB (b', r) (q.1.2, q.2.1)

end Tilde

section Reorder

/-- Sums in the order `1 4 5 7 8 9 10 11 12 6 3 2`. -/
theorem sum_perm12a {A B C D F G I L O Q S U : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O] [Fintype Q] [Fintype S] [Fintype U]
    (f : A → B → C → D → F → G → I → L → O → Q → S → U → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, f a b c d e g i l o u v w = ∑ a, ∑ d, ∑ e, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, ∑ g, ∑ c, ∑ b, f a b c d e g i l o u v w := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, f a b c d e g i l o u v w = ∑ p : A × B × C × D × F × G × I × L × O × Q × S × U, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ d, ∑ e, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, ∑ g, ∑ c, ∑ b, f a b c d e g i l o u v w = ∑ p : A × D × F × I × L × O × Q × S × U × G × C × B, f p.1 p.2.2.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.2.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.1, p.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `1 3 4 6 7 8 10 5 2 9`. -/
theorem sum_perm10a {A B C D F G I L O Q : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O] [Fintype Q]
    (f : A → B → C → D → F → G → I → L → O → Q → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, f a b c d e g i l o u = ∑ a, ∑ c, ∑ d, ∑ g, ∑ i, ∑ l, ∑ u, ∑ e, ∑ b, ∑ o, f a b c d e g i l o u := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, f a b c d e g i l o u = ∑ p : A × B × C × D × F × G × I × L × O × Q, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ c, ∑ d, ∑ g, ∑ i, ∑ l, ∑ u, ∑ e, ∑ b, ∑ o, f a b c d e g i l o u = ∑ p : A × C × D × G × I × L × Q × F × B × O, f p.1 p.2.2.2.2.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `1 4 6 7 2 3 5`. -/
theorem sum_perm7a {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ a, ∑ d, ∑ g, ∑ i, ∑ b, ∑ c, ∑ e, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ d, ∑ g, ∑ i, ∑ b, ∑ c, ∑ e, f a b c d e g i = ∑ p : A × D × G × I × B × C × F, f p.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.1 p.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `5 4 1 2 3`. -/
theorem sum_perm5a {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e = ∑ p : F × D × A × B × C, f p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `3 1 2`. -/
theorem sum_perm3a {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ a, ∑ b, f a b c = ∑ p : C × A × B, f p.2.1 p.2.2 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.1, p.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `1 4 6 7 8 9 10 11 12 2 5 3`. -/
theorem sum_perm12b {A B C D F G I L O Q S U : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O] [Fintype Q] [Fintype S] [Fintype U]
    (f : A → B → C → D → F → G → I → L → O → Q → S → U → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, f a b c d e g i l o u v w = ∑ a, ∑ d, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, ∑ b, ∑ e, ∑ c, f a b c d e g i l o u v w := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, f a b c d e g i l o u v w = ∑ p : A × B × C × D × F × G × I × L × O × Q × S × U, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ d, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, ∑ v, ∑ w, ∑ b, ∑ e, ∑ c, f a b c d e g i l o u v w = ∑ p : A × D × G × I × L × O × Q × S × U × B × F × C, f p.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2 p.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2, p.2.1, p.2.2.2.2.1, p.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2, p.2.1, p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `1 3 4 5 7 8 10 9 2 6`. -/
theorem sum_perm10b {A B C D F G I L O Q : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L] [Fintype O] [Fintype Q]
    (f : A → B → C → D → F → G → I → L → O → Q → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, f a b c d e g i l o u = ∑ a, ∑ c, ∑ d, ∑ e, ∑ i, ∑ l, ∑ u, ∑ o, ∑ b, ∑ g, f a b c d e g i l o u := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ o, ∑ u, f a b c d e g i l o u = ∑ p : A × B × C × D × F × G × I × L × O × Q, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ c, ∑ d, ∑ e, ∑ i, ∑ l, ∑ u, ∑ o, ∑ b, ∑ g, f a b c d e g i l o u = ∑ p : A × C × D × F × I × L × Q × O × B × G, f p.1 p.2.2.2.2.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.2.2.2 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `1 3 6 7 8 2 4 5`. -/
theorem sum_perm8b {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ a, ∑ c, ∑ g, ∑ i, ∑ l, ∑ b, ∑ d, ∑ e, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ c, ∑ g, ∑ i, ∑ l, ∑ b, ∑ d, ∑ e, f a b c d e g i l = ∑ p : A × C × G × I × L × B × D × F, f p.1 p.2.2.2.2.2.1 p.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.2.1, p.2.2.2.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2.1, p.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `4 5 1 2 3`. -/
theorem sum_perm5b {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, f a b c d e = ∑ p : D × F × A × B × C, f p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `2 3 1`. -/
theorem sum_perm3b {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ a, f a b c = ∑ p : B × C × A, f p.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

end Reorder

section ContractionBeside

variable {Hh Mm Ee G0 R : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype Ee]
  [DecidableEq Ee] [Fintype G0] [DecidableEq G0] [Fintype R] [DecidableEq R]
  (lc : Matrix Hh (G0 × Hh) ℂ) (aN : Matrix G0 (Hh × Mm) ℂ) (εE : Matrix Ee (Mm × Hh) ℂ)
  (ΦH : Matrix (Hh × R) (R × Hh) ℂ) (ΦM : Matrix (Mm × R) (R × Mm) ℂ) (ΦE : Matrix (Ee × R) (R × Ee) ℂ)
  (m : Matrix R (R × R) ℂ)

/-- The contraction `β = l (a ⊗ 1)(1 ⊗ ε^*) : H ⊗ E → H`. -/
def absContract : Matrix Hh (Hh × Ee) ℂ :=
  Matrix.of fun h q => ∑ n, ∑ m₀, ∑ h₂, lc h (n, h₂) * aN n (q.1, m₀) * star (εE q.2 (m₀, h₂))

/-- **The contraction beside `ℛ`** (Lemma 15.56, (iii)): built from the maps beside `ℛ`, it is the contraction beside
the product of `ℛ`, after the factor `ℛ` of `H` has passed the host. -/
theorem contract_tilde
    (hPL : ∀ (h₃ h₂ : Hh) (k k' u : R), ∑ s, ΦH (h₃, k) (s, h₂) * m s (k', u) =
      ∑ a, ∑ b, ∑ h₅, m k (a, b) * ΦH (h₃, a) (k', h₅) * ΦH (h₅, b) (u, h₂))
    (hCo : ΦH * ΦHᴴ = 1)
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1)
    (hNat : successiveCarrierPassage ΦM ΦH * ((1 : Matrix R R ℂ) ⊗ₖ εEᴴ) = (εEᴴ ⊗ₖ (1 : Matrix R R ℂ)) * ΦE) :
    Matrix.of (fun p (q : (Hh × R) × (Ee × R)) => ∑ ns : G0 × R, ∑ ht : Hh × R,
      tilde2 lc ΦH m p (ns, ht) * ∑ mu : Mm × R, tilde2 aN ΦM m ns (q.1, mu) * star (tilde2 εE ΦH m q.2 (mu, ht))) =
    absBetaT (absContract lc aN εE) ΦE m := by
  ext ⟨h, r⟩ ⟨⟨h₁, r₁⟩, ⟨e, r₂⟩⟩
  simp only [of_apply, tilde2, absBetaT, absContract, Fintype.sum_prod_type, star_sum, star_mul']
  simp (config := { maxSteps := 4000000 }) only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm12a]
  have hCe : ∀ (h₅ h₄ : Hh) (b k₂ : R), ∑ u, ∑ h₂, ΦH (h₅, b) (u, h₂) * star (ΦH (h₄, k₂) (u, h₂)) =
      if (h₅, b) = (h₄, k₂) then 1 else 0 := by
    intro h₅ h₄ b k₂
    have := congrFun (congrFun hCo (h₅, b)) (h₄, k₂)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hPC : ∀ (h₃ : Hh) (k k₁ : R) (h₄ : Hh) (k₂ : R),
      ∑ u, ∑ h₂, ∑ s, ΦH (h₃, k) (s, h₂) * m s (k₁, u) * star (ΦH (h₄, k₂) (u, h₂)) =
        ∑ a, m k (a, k₂) * ΦH (h₃, a) (k₁, h₄) := by
    intro h₃ k k₁ h₄ k₂
    have s1 : ∀ u h₂, ∑ s, ΦH (h₃, k) (s, h₂) * m s (k₁, u) * star (ΦH (h₄, k₂) (u, h₂)) =
        ∑ a, ∑ b, ∑ h₅, m k (a, b) * ΦH (h₃, a) (k₁, h₅) * (ΦH (h₅, b) (u, h₂) * star (ΦH (h₄, k₂) (u, h₂))) := by
      intro u h₂
      rw [← Finset.sum_mul, hPL, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [s1]
    rw [sum_perm5_front]
    simp only [← Finset.mul_sum, hCe, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single k₂ (fun x hx => by simp [hx]), Fintype.sum_eq_single h₄ (fun x hx => by simp [hx])]
    simp
  have e12 : ∀ (n : G0) (t₂ : R) (m₀ : Mm) (h₄ : Hh) (k₂ : R) (m₃ : Mm) (k₁ : R) (h₃ : Hh) (k : R),
      ∑ u, ∑ h₂, ∑ s, lc h (n, h₃) * m r (k, t₂) * ΦH (h₃, k) (s, h₂) * (aN n (h₁, m₃) * m s (k₁, u) *
        ΦM (m₃, k₁) (r₁, m₀) * (star (εE e (m₀, h₄)) * star (m r₂ (k₂, t₂)) * star (ΦH (h₄, k₂) (u, h₂)))) =
      ∑ a, lc h (n, h₃) * m r (k, t₂) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) *
        star (m r₂ (k₂, t₂)) * (m k (a, k₂) * ΦH (h₃, a) (k₁, h₄)) := by
    intro n t₂ m₀ h₄ k₂ m₃ k₁ h₃ k
    calc _ = lc h (n, h₃) * m r (k, t₂) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) *
          star (m r₂ (k₂, t₂)) * ∑ u, ∑ h₂, ∑ s, ΦH (h₃, k) (s, h₂) * m s (k₁, u) * star (ΦH (h₄, k₂) (u, h₂)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hPC, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => e12 _ _ _ _ _ _ _ _ _).trans ?_
  rw [sum_perm10a]
  have hSe : ∀ j r' : R, ∑ k₂, ∑ t₂, m j (k₂, t₂) * star (m r' (k₂, t₂)) = if j = r' then 1 else 0 := by
    intro j r'
    have := congrFun (congrFun hSp j) r'
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have e3 : ∀ (n : G0) (m₀ : Mm) (h₄ : Hh) (m₃ : Mm) (k₁ : R) (h₃ : Hh) (a : R),
      ∑ k₂, ∑ t₂, ∑ k, lc h (n, h₃) * m r (k, t₂) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) *
        star (m r₂ (k₂, t₂)) * (m k (a, k₂) * ΦH (h₃, a) (k₁, h₄)) =
      lc h (n, h₃) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) * ΦH (h₃, a) (k₁, h₄) *
        m r (a, r₂) := by
    intro n m₀ h₄ m₃ k₁ h₃ a
    have : ∀ k₂ t₂, ∑ k, lc h (n, h₃) * m r (k, t₂) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) *
        star (m r₂ (k₂, t₂)) * (m k (a, k₂) * ΦH (h₃, a) (k₁, h₄)) =
        ∑ j, lc h (n, h₃) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) * ΦH (h₃, a) (k₁, h₄) *
          m r (a, j) * (m j (k₂, t₂) * star (m r₂ (k₂, t₂))) := by
      intro k₂ t₂
      calc _ = lc h (n, h₃) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) * ΦH (h₃, a) (k₁, h₄) *
            star (m r₂ (k₂, t₂)) * ∑ k, m r (k, t₂) * m k (a, k₂) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [hAs, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [sum_perm3a]
    have : ∀ j, ∑ k₂, ∑ t₂, lc h (n, h₃) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) *
        ΦH (h₃, a) (k₁, h₄) * m r (a, j) * (m j (k₂, t₂) * star (m r₂ (k₂, t₂))) =
        lc h (n, h₃) * aN n (h₁, m₃) * ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) * ΦH (h₃, a) (k₁, h₄) *
          m r (a, j) * (if j = r₂ then 1 else 0) := by
      intro j
      rw [← hSe, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => e3 _ _ _ _ _ _ _).trans ?_
  rw [sum_perm7a]
  have hNe : ∀ (m₃ : Mm) (h₃ : Hh) (a : R), ∑ m₀, ∑ h₄, (∑ k, ΦM (m₃, k) (r₁, m₀) * ΦH (h₃, a) (k, h₄)) *
      star (εE e (m₀, h₄)) = ∑ e', star (εE e' (m₃, h₃)) * ΦE (e', a) (r₁, e) := by
    intro m₃ h₃ a
    have := congrFun (congrFun hNat ((m₃, h₃), a)) (r₁, e)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
      successiveCarrierPassage_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using this
  have e4 : ∀ (n : G0) (m₃ : Mm) (h₃ : Hh) (a : R), ∑ m₀, ∑ h₄, ∑ k₁, lc h (n, h₃) * aN n (h₁, m₃) *
      ΦM (m₃, k₁) (r₁, m₀) * star (εE e (m₀, h₄)) * ΦH (h₃, a) (k₁, h₄) * m r (a, r₂) =
      ∑ e', lc h (n, h₃) * aN n (h₁, m₃) * m r (a, r₂) * (star (εE e' (m₃, h₃)) * ΦE (e', a) (r₁, e)) := by
    intro n m₃ h₃ a
    calc _ = lc h (n, h₃) * aN n (h₁, m₃) * m r (a, r₂) * ∑ m₀, ∑ h₄, (∑ k, ΦM (m₃, k) (r₁, m₀) * ΦH (h₃, a) (k, h₄)) *
          star (εE e (m₀, h₄)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hNe, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => e4 _ _ _ _).trans ?_
  rw [sum_perm5a]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ContractionBeside

section InsertionBeside

variable {Hh Mm Ee G0 R : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm] [Fintype Ee]
  [DecidableEq Ee] [Fintype G0] [DecidableEq G0] [Fintype R] [DecidableEq R]
  (rc : Matrix Mm (Mm × G0) ℂ) (aN : Matrix G0 (Hh × Mm) ℂ) (εE : Matrix Ee (Mm × Hh) ℂ)
  (ΦH : Matrix (Hh × R) (R × Hh) ℂ) (ΦM : Matrix (Mm × R) (R × Mm) ℂ) (Φ0 : Matrix (G0 × R) (R × G0) ℂ)
  (m : Matrix R (R × R) ℂ)

/-- The insertion `ι = (ε ⊗ 1)(1 ⊗ a^*) ρ^* : M → E ⊗ M`. -/
def absInsert : Matrix (Ee × Mm) Mm ℂ :=
  Matrix.of fun p m₁ => ∑ m₀, ∑ n, ∑ h, εE p.1 (m₀, h) * star (aN n (h, p.2)) * star (rc m₁ (m₀, n))

/-- **The insertion beside `ℛ`** (Lemma 15.56, (iii)): built from the maps beside `ℛ`, it is the insertion beside the
coproduct of `ℛ`, the first factor carried back through `M`. -/
theorem insert_tilde
    (hNat : successiveCarrierPassage ΦH ΦM * ((1 : Matrix R R ℂ) ⊗ₖ aNᴴ) = (aNᴴ ⊗ₖ (1 : Matrix R R ℂ)) * Φ0)
    (hCo0 : Φ0 * Φ0ᴴ = 1) (hUM : ΦMᴴ * ΦM = 1)
    (hPM : ∀ (ra : R) (n n₂ : Mm) (y z : R), ∑ x, star (ΦM (n₂, x) (ra, n)) * m x (y, z) =
      ∑ a, ∑ b, ∑ n₄, m ra (a, b) * star (ΦM (n₂, y) (a, n₄)) * star (ΦM (n₄, z) (b, n)))
    (hAs : ∀ r a b t : R, ∑ k, m r (k, t) * m k (a, b) = ∑ j, m r (a, j) * m j (b, t))
    (hSp : m * mᴴ = 1) :
    Matrix.of (fun (p : (Ee × R) × (Mm × R)) (q : Mm × R) => ∑ mu : Mm × R, ∑ hv : Hh × R,
      tilde2 εE ΦH m p.1 (mu, hv) * ∑ nw : G0 × R, star (tilde2 aN ΦM m nw (hv, p.2)) *
        star (tilde2 rc Φ0 m q (mu, nw))) =
    absKT (absInsert rc aN εE) ΦM m := by
  ext ⟨⟨e, ra⟩, ⟨m₂, rb⟩⟩ ⟨m₁, r⟩
  have hN : ∀ (h' : Hh) (m'' : Mm) (k₀ u : R) (n : G0), ∑ h, ∑ m', (∑ v, ΦH (h', v) (u, h) * ΦM (m'', k₀) (v, m')) *
      star (aN n (h, m')) = ∑ n'', star (aN n'' (h', m'')) * Φ0 (n'', k₀) (u, n) := by
    intro h' m'' k₀ u n
    have := congrFun (congrFun hNat ((h', m''), k₀)) (u, n)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
      successiveCarrierPassage_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using this
  have hC0 : ∀ (n'' n' : G0) (k₀ k'' : R), ∑ u, ∑ n, Φ0 (n'', k₀) (u, n) * star (Φ0 (n', k'') (u, n)) =
      if (n'', k₀) = (n', k'') then 1 else 0 := by
    intro n'' n' k₀ k''
    have := congrFun (congrFun hCo0 (n'', k₀)) (n', k'')
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hUe : ∀ (k v : R) (m' m₁' : Mm), ∑ m'', ∑ k₀, star (ΦM (m'', k₀) (k, m')) * ΦM (m'', k₀) (v, m₁') =
      if (k, m') = (v, m₁') then 1 else 0 := by
    intro k v m' m₁'
    have := congrFun (congrFun hUM (k, m')) (v, m₁')
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hI : ∀ (n' : G0) (k'' : R) (h' : Hh) (k : R) (m' : Mm),
      ∑ u, ∑ n, ∑ h, star (Φ0 (n', k'') (u, n)) * ΦH (h', k) (u, h) * star (aN n (h, m')) =
        ∑ m'', star (aN n' (h', m'')) * star (ΦM (m'', k'') (k, m')) := by
    intro n' k'' h' k m'
    have inner : ∀ u n, ∑ h, ΦH (h', k) (u, h) * star (aN n (h, m')) =
        ∑ m'', ∑ k₀, ∑ n'', star (ΦM (m'', k₀) (k, m')) * star (aN n'' (h', m'')) * Φ0 (n'', k₀) (u, n) := by
      intro u n
      symm
      calc _ = ∑ m'', ∑ k₀, star (ΦM (m'', k₀) (k, m')) * ∑ n'', star (aN n'' (h', m'')) * Φ0 (n'', k₀) (u, n) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              ring
        _ = ∑ m'', ∑ k₀, ∑ h, ∑ m₁', ∑ v, ΦH (h', v) (u, h) * star (aN n (h, m₁')) *
              (star (ΦM (m'', k₀) (k, m')) * ΦM (m'', k₀) (v, m₁')) := by
            simp only [← hN, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ h, ∑ m₁', ∑ v, ΦH (h', v) (u, h) * star (aN n (h, m₁')) *
              ∑ m'', ∑ k₀, star (ΦM (m'', k₀) (k, m')) * ΦM (m'', k₀) (v, m₁') := by
            rw [sum_perm5_front]; simp only [Finset.mul_sum]
        _ = _ := by
            simp only [hUe, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm, Fintype.sum_eq_single k (fun x hx => by simp [Ne.symm hx]),
              Fintype.sum_eq_single m' (fun x hx => by simp [Ne.symm hx])]
            simp
    calc _ = ∑ u, ∑ n, ∑ m'', ∑ k₀, ∑ n'', star (ΦM (m'', k₀) (k, m')) * star (aN n'' (h', m'')) *
          (Φ0 (n'', k₀) (u, n) * star (Φ0 (n', k'') (u, n))) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n _ => ?_
          calc _ = star (Φ0 (n', k'') (u, n)) * ∑ h, ΦH (h', k) (u, h) * star (aN n (h, m')) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by
                rw [inner, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ m'', ∑ k₀, ∑ n'', star (ΦM (m'', k₀) (k, m')) * star (aN n'' (h', m'')) *
            ∑ u, ∑ n, Φ0 (n'', k₀) (u, n) * star (Φ0 (n', k'') (u, n)) := by
          rw [sum_perm5_front]; simp only [Finset.mul_sum]
      _ = _ := by
          simp only [hC0, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
          refine Finset.sum_congr rfl fun m'' _ => ?_
          rw [Finset.sum_comm, Fintype.sum_eq_single n' (fun x hx => by simp [hx]),
            Fintype.sum_eq_single k'' (fun x hx => by simp [hx])]
          simp only [ite_true]; ring
  simp only [of_apply, tilde2, absKT, absInsert, Fintype.sum_prod_type, star_sum, star_mul']
  simp (config := { maxSteps := 4000000 }) only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm12b]
  have ea : ∀ (m₀ : Mm) (v w : R) (n' : G0) (k'' : R) (m' : Mm) (k' : R) (h' : Hh) (k : R),
      ∑ u, ∑ n, ∑ h, εE e (m₀, h') * m ra (k, v) * ΦH (h', k) (u, h) * (star (aN n (h, m')) * star (m w (k', rb)) *
        star (ΦM (m', k') (v, m₂)) * (star (rc m₁ (m₀, n')) * star (m r (k'', w)) * star (Φ0 (n', k'') (u, n)))) =
      ∑ m'', εE e (m₀, h') * m ra (k, v) * star (m w (k', rb)) * star (ΦM (m', k') (v, m₂)) * star (rc m₁ (m₀, n')) *
        star (m r (k'', w)) * (star (aN n' (h', m'')) * star (ΦM (m'', k'') (k, m'))) := by
    intro m₀ v w n' k'' m' k' h' k
    calc _ = εE e (m₀, h') * m ra (k, v) * star (m w (k', rb)) * star (ΦM (m', k') (v, m₂)) * star (rc m₁ (m₀, n')) *
          star (m r (k'', w)) * ∑ u, ∑ n, ∑ h, star (Φ0 (n', k'') (u, n)) * ΦH (h', k) (u, h) * star (aN n (h, m')) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hI, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ea _ _ _ _ _ _ _ _ _).trans ?_
  rw [sum_perm10b]
  have eb : ∀ (m₀ : Mm) (w : R) (n' : G0) (k'' k' : R) (h' : Hh) (m'' : Mm),
      ∑ k, ∑ v, ∑ m', εE e (m₀, h') * m ra (k, v) * star (m w (k', rb)) * star (ΦM (m', k') (v, m₂)) *
        star (rc m₁ (m₀, n')) * star (m r (k'', w)) * (star (aN n' (h', m'')) * star (ΦM (m'', k'') (k, m'))) =
      ∑ x, εE e (m₀, h') * star (m w (k', rb)) * star (rc m₁ (m₀, n')) * star (m r (k'', w)) *
        star (aN n' (h', m'')) * (star (ΦM (m'', x) (ra, m₂)) * m x (k'', k')) := by
    intro m₀ w n' k'' k' h' m''
    calc _ = εE e (m₀, h') * star (m w (k', rb)) * star (rc m₁ (m₀, n')) * star (m r (k'', w)) *
          star (aN n' (h', m'')) * ∑ k, ∑ v, ∑ m', m ra (k, v) * star (ΦM (m'', k'') (k, m')) *
            star (ΦM (m', k') (v, m₂)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← hPM, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => eb _ _ _ _ _ _ _).trans ?_
  rw [sum_perm8b]
  have hSe : ∀ j r' : R, ∑ k₂, ∑ t₂, m j (k₂, t₂) * star (m r' (k₂, t₂)) = if j = r' then 1 else 0 := by
    intro j r'
    have := congrFun (congrFun hSp j) r'
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hRc : ∀ x : R, ∑ w, ∑ k'', ∑ k', star (m w (k', rb)) * star (m r (k'', w)) * m x (k'', k') =
      star (m r (x, rb)) := by
    intro x
    rw [sum_perm3b]
    calc _ = ∑ k'', ∑ k', m x (k'', k') * star (∑ w, m r (k'', w) * m w (k', rb)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [star_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring
      _ = ∑ k'', ∑ k', m x (k'', k') * star (∑ j, m r (j, rb) * m j (k'', k')) := by
          simp only [← hAs]
      _ = ∑ j, star (m r (j, rb)) * ∑ k'', ∑ k', m x (k'', k') * star (m j (k'', k')) := by
          simp only [star_sum, star_mul', Finset.mul_sum]
          rw [sum_perm3a]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [hSe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have ec : ∀ (m₀ : Mm) (n' : G0) (h' : Hh) (m'' : Mm) (x : R),
      ∑ w, ∑ k'', ∑ k', εE e (m₀, h') * star (m w (k', rb)) * star (rc m₁ (m₀, n')) * star (m r (k'', w)) *
        star (aN n' (h', m'')) * (star (ΦM (m'', x) (ra, m₂)) * m x (k'', k')) =
      εE e (m₀, h') * star (rc m₁ (m₀, n')) * star (aN n' (h', m'')) * star (ΦM (m'', x) (ra, m₂)) *
        star (m r (x, rb)) := by
    intro m₀ n' h' m'' x
    rw [← hRc x]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ec _ _ _ _ _).trans ?_
  rw [sum_perm5b]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end InsertionBeside

end SymPlGH.Paper.Section15Steps
