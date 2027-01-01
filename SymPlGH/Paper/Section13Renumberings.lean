module

public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage

/-!
# An edge of the renumbering tree is a sum over renumberings

The algebra of numberings of a family of codes is the regular range of the frame with orthonormal
coordinates `ι` (`CodeFamily.SlotResolution`): a special dagger Frobenius algebra (product `m`,
unit `e`) with a unitary action `α` of the renumberings by algebra automorphisms fixing the unit.
On the edge `N ⊗ N` the maps `π_g = m (1 ⊗ α_g)` resolve the identity (`pi_orth`, `pi_complete`).

The first part of this file works for any such algebra, in entry form:

* `pi_leftAction`, `pi_rightProduct`: `π_g` commutes with the left action and
  `π_g (η ⊗ η' η'') = π_g (η ⊗ η') α_g(η'')`;
* `branch_eq`: at a branching renumberings multiply, `(π_g ⊗ π_h) δ = π_g^* π_{gh}` for the
  splitting `δ (η ⊗ η') = η ⊗ m^* e ⊗ η'`; hence `branch_component`: `(π_g ⊗ π_h) δ` vanishes on
  the component of `k` unless `k = g h`.

The second part reads these for a slot resolution (`renumbering_leftAction`,
`renumbering_rightProduct`, `renumbering_passage`, `renumbering_branch`,
`renumbering_branch_component`), and proves `π_g (1 ⊗ γ_j) = β_{g(j)}` for the maps
`β_i (η ⊗ v) = η γ_i(v)` built from the slot images (`renumbering_slotImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Renumberings

open Matrix
open scoped Matrix Kronecker

section Abstract

variable {K G : Type} [Fintype K] [DecidableEq K] [Group G]
  (m : Matrix K (K × K) ℂ) (e : K → ℂ) (α : G → Matrix K K ℂ)

/-- `π_g = m (1 ⊗ α_g)`: the product preceded by the automorphism `α_g` on the second factor. -/
def pi (g : G) : Matrix K (K × K) ℂ := Matrix.of fun i ab => ∑ t, m i (ab.1, t) * α g t ab.2
omit [DecidableEq K] in
theorem pi_eq_mul [DecidableEq K] (g : G) : pi m α g = m * ((1 : Matrix K K ℂ) ⊗ₖ α g) := by
  ext i ⟨a, b⟩
  simp only [pi, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The cup `m^* e` of the algebra. -/
def cup : K → K → ℂ := fun c₁ c₂ => ∑ u, star (m u (c₁, c₂)) * e u

variable {m e α}
variable (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
  (unitL : ∀ i b, ∑ a, e a * m i (a, b) = if i = b then 1 else 0)
  (frob : ∀ i j a b, ∑ t, m i (a, t) * star (m b (t, j)) = ∑ t, star (m t (i, j)) * m t (a, b))
  (α_one : α 1 = 1) (α_mul : ∀ g h, α (g * h) = α g * α h) (α_unitary : ∀ g, α g * (α g)ᴴ = 1)
  (α_hom : ∀ g i a b, ∑ t, α g i t * m t (a, b) = ∑ s, ∑ s', m i (s, s') * α g s a * α g s' b)
  (α_unit : ∀ g, α g *ᵥ e = e)

include α_one α_mul α_unitary in
/-- A unitary representation sends inverses to adjoints. -/
theorem alpha_inv (g : G) : α g⁻¹ = (α g)ᴴ := by
  have left : (α g)ᴴ * α g = 1 := mul_eq_one_comm.mp (α_unitary g)
  calc α g⁻¹ = ((α g)ᴴ * α g) * α g⁻¹ := by rw [left, Matrix.one_mul]
    _ = (α g)ᴴ * (α g * α g⁻¹) := Matrix.mul_assoc _ _ _
    _ = (α g)ᴴ := by rw [← α_mul, mul_inv_cancel, α_one, Matrix.mul_one]

include α_one α_mul α_unitary α_hom in
/-- The adjoint form of the automorphism law. -/
theorem alpha_hom_adjoint (g : G) (u t t' : K) :
    ∑ c₁, ∑ c₂, α g t c₁ * α g t' c₂ * star (m u (c₁, c₂)) = ∑ v, star (m v (t, t')) * α g v u := by
  have h := congrArg star (α_hom g⁻¹ u t t')
  rw [alpha_inv α_one α_mul α_unitary] at h
  simp only [star_sum, star_mul', Matrix.conjTranspose_apply, star_star] at h
  calc ∑ c₁, ∑ c₂, α g t c₁ * α g t' c₂ * star (m u (c₁, c₂))
      = ∑ s, ∑ s', star (m u (s, s')) * α g t s * α g t' s' := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ v, star (m v (t, t')) * α g v u := by
        rw [← h]; exact Finset.sum_congr rfl fun _ _ => by ring

include α_one α_mul α_unitary α_hom α_unit in
/-- The cup is invariant under each automorphism. -/
theorem cup_invariant (g : G) (t t' : K) :
    ∑ c₁, ∑ c₂, α g t c₁ * α g t' c₂ * cup m e c₁ c₂ = cup m e t t' := by
  have hu : ∀ v, ∑ u, α g v u * e u = e v := fun v => congrFun (α_unit g) v
  calc ∑ c₁, ∑ c₂, α g t c₁ * α g t' c₂ * cup m e c₁ c₂
      = ∑ u, (∑ c₁, ∑ c₂, α g t c₁ * α g t' c₂ * star (m u (c₁, c₂))) * e u := by
        simp only [cup, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, (∑ v, star (m v (t, t')) * α g v u) * e u := by
        simp only [alpha_hom_adjoint α_one α_mul α_unitary α_hom]
    _ = ∑ v, star (m v (t, t')) * ∑ u, α g v u * e u := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = cup m e t t' := by simp only [hu, cup]

include α_one α_mul α_unitary α_hom α_unit in
/-- An automorphism on the first leg of the cup is its inverse on the second. -/
theorem cup_move (g : G) (t c₂ : K) :
    ∑ c₁, α g t c₁ * cup m e c₁ c₂ = ∑ c, α g⁻¹ c₂ c * cup m e t c := by
  have back : ∀ c₂ y, ∑ c, α g⁻¹ c₂ c * α g c y = if c₂ = y then 1 else 0 := by
    intro c₂ y
    have h := congrFun (congrFun (α_mul g⁻¹ g) c₂) y
    rw [inv_mul_cancel, α_one] at h
    rw [← Matrix.one_apply, h, Matrix.mul_apply]
  calc ∑ c₁, α g t c₁ * cup m e c₁ c₂
      = ∑ x, α g t x * ∑ y, (∑ c, α g⁻¹ c₂ c * α g c y) * cup m e x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [back, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ c, α g⁻¹ c₂ c * ∑ x, ∑ y, α g t x * α g c y * cup m e x y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, x]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, α g⁻¹ c₂ c * cup m e t c := by
        simp only [cup_invariant α_one α_mul α_unitary α_hom α_unit]

include frob in
/-- The Frobenius law in its second form. -/
theorem frob_star (u t t' r : K) :
    ∑ c, star (m u (t, c)) * m t' (c, r) = ∑ v, m v (u, r) * star (m v (t, t')) := by
  have h := congrArg star (frob u r t t')
  simp only [star_sum, star_mul', star_star] at h
  exact h

include frob unitL in
/-- The cup followed by the product is the adjoint of the product. -/
theorem cup_mul (t t' r : K) : ∑ c, cup m e t c * m t' (c, r) = star (m r (t, t')) := by
  calc ∑ c, cup m e t c * m t' (c, r)
      = ∑ u, e u * ∑ c, star (m u (t, c)) * m t' (c, r) := by
        simp only [cup, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, e u * ∑ v, m v (u, r) * star (m v (t, t')) := by
        simp only [frob_star frob]
    _ = ∑ v, star (m v (t, t')) * ∑ u, e u * m v (u, r) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = star (m r (t, t')) := by
        simp only [unitL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A reordering of iterated sums. -/
theorem sum3_rot {M : Type} [AddCommMonoid M] (f : K → K → K → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- A reordering of iterated sums. -/
theorem sum4_swap14 {M : Type} [AddCommMonoid M] (f : K → K → K → K → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A reordering of iterated sums. -/
theorem sum4_pairs {M : Type} [AddCommMonoid M] (f : K → K → K → K → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (m e α) in
/-- The splitting of an edge at a branching followed by `π_g ⊗ π_h`. -/
def branch (g h : G) : Matrix (K × K) (K × K) ℂ :=
  Matrix.of fun ij ab => ∑ c₁, ∑ c₂, pi m α g ij.1 (ab.1, c₁) * cup m e c₁ c₂ * pi m α h ij.2 (c₂, ab.2)

include assoc unitL frob α_one α_mul α_unitary α_hom α_unit in
/-- **At a branching renumberings multiply**: `(π_g ⊗ π_h) δ = π_g^* π_{gh}`. -/
theorem branch_eq (g h : G) : branch m e α g h = (pi m α g)ᴴ * pi m α (g * h) := by
  ext ⟨i, j⟩ ⟨a, b⟩
  have hαh : ∀ s, α h s b = ∑ r, α g⁻¹ s r * α (g * h) r b := by
    intro s
    have e₁ : α h = α g⁻¹ * α (g * h) := by rw [← α_mul, inv_mul_cancel_left]
    rw [e₁, Matrix.mul_apply]
  have inner : ∀ c, ∑ c₂, ∑ s, α g⁻¹ c₂ c * m j (c₂, s) * α h s b =
      ∑ r, α (g * h) r b * ∑ t', α g⁻¹ j t' * m t' (c, r) := by
    intro c
    calc ∑ c₂, ∑ s, α g⁻¹ c₂ c * m j (c₂, s) * α h s b
        = ∑ r, α (g * h) r b * ∑ c₂, ∑ s, m j (c₂, s) * α g⁻¹ c₂ c * α g⁻¹ s r := by
          simp only [hαh, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ r, α (g * h) r b * ∑ t', α g⁻¹ j t' * m t' (c, r) := by
          simp only [α_hom]
  have starπ : ∀ u, star (pi m α g u (i, j)) = ∑ t', star (m u (i, t')) * α g⁻¹ j t' := by
    intro u
    simp only [pi, Matrix.of_apply, star_sum, star_mul', alpha_inv α_one α_mul α_unitary,
      Matrix.conjTranspose_apply]
  have s1 : branch m e α g h (i, j) (a, b)
      = ∑ t, m i (a, t) * ∑ c₂, (∑ c₁, α g t c₁ * cup m e c₁ c₂) *
          ∑ s, m j (c₂, s) * α h s b := by
    simp only [branch, pi, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum4_swap14]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∀ t, ∑ c₂, (∑ c₁, α g t c₁ * cup m e c₁ c₂) * ∑ s, m j (c₂, s) * α h s b =
      ∑ c, cup m e t c * ∑ c₂, ∑ s, α g⁻¹ c₂ c * m j (c₂, s) * α h s b := by
    intro t
    simp only [cup_move α_one α_mul α_unitary α_hom α_unit, Finset.mul_sum, Finset.sum_mul]
    rw [sum3_rot]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have s3 : ∑ t, m i (a, t) * ∑ c, cup m e t c * ∑ r, α (g * h) r b * ∑ t', α g⁻¹ j t' * m t' (c, r) =
      ∑ r, ∑ t', α (g * h) r b * α g⁻¹ j t' * ∑ t, m i (a, t) * ∑ c, cup m e t c * m t' (c, r) := by
    simp only [Finset.mul_sum]
    rw [sum4_pairs]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s4 : ∑ r, ∑ t', α (g * h) r b * α g⁻¹ j t' * ∑ u, star (m u (i, t')) * m u (a, r) =
      ∑ u, star (pi m α g u (i, j)) * pi m α (g * h) u (a, b) := by
    simp only [starπ]
    simp only [pi, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum3_rot]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  calc branch m e α g h (i, j) (a, b)
      = ∑ t, m i (a, t) * ∑ c₂, (∑ c₁, α g t c₁ * cup m e c₁ c₂) *
          ∑ s, m j (c₂, s) * α h s b := s1
    _ = ∑ t, m i (a, t) * ∑ c, cup m e t c * ∑ c₂, ∑ s, α g⁻¹ c₂ c * m j (c₂, s) * α h s b := by
        simp only [s2]
    _ = ∑ t, m i (a, t) * ∑ c, cup m e t c * ∑ r, α (g * h) r b * ∑ t', α g⁻¹ j t' * m t' (c, r) := by
        simp only [inner]
    _ = ∑ r, ∑ t', α (g * h) r b * α g⁻¹ j t' * ∑ t, m i (a, t) * ∑ c, cup m e t c * m t' (c, r) := s3
    _ = ∑ r, ∑ t', α (g * h) r b * α g⁻¹ j t' * ∑ u, star (m u (i, t')) * m u (a, r) := by
        simp only [cup_mul unitL frob, frob]
    _ = ∑ u, star (pi m α g u (i, j)) * pi m α (g * h) u (a, b) := s4
    _ = ((pi m α g)ᴴ * pi m α (g * h)) (i, j) (a, b) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

include assoc in
/-- **`π_g` commutes with the left action**: `π_g (η'' η ⊗ η') = η'' π_g (η ⊗ η')`. -/
theorem pi_leftAction (g : G) (i a b c : K) :
    ∑ t, pi m α g i (t, c) * m t (a, b) = ∑ t, m i (a, t) * pi m α g t (b, c) := by
  calc ∑ t, pi m α g i (t, c) * m t (a, b)
      = ∑ s, α g s c * ∑ t, m i (t, s) * m t (a, b) := by
        simp only [pi, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, α g s c * ∑ t, m i (a, t) * m t (b, s) := by simp only [assoc]
    _ = ∑ t, m i (a, t) * pi m α g t (b, c) := by
        simp only [pi, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A reordering of iterated sums. -/
theorem sum3_swap13 {M : Type} [AddCommMonoid M] (f : K → K → K → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include assoc α_hom in
/-- **`π_g` and products on the second factor**: `π_g (η ⊗ η' η'') = π_g (η ⊗ η') α_g (η'')`. -/
theorem pi_rightProduct (g : G) (i a b c : K) :
    ∑ t, pi m α g i (a, t) * m t (b, c) = ∑ t, ∑ s, m i (t, s) * pi m α g t (a, b) * α g s c := by
  calc ∑ t, pi m α g i (a, t) * m t (b, c)
      = ∑ x, m i (a, x) * ∑ t, α g x t * m t (b, c) := by
        simp only [pi, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x, m i (a, x) * ∑ s, ∑ s', m x (s, s') * α g s b * α g s' c := by simp only [α_hom]
    _ = ∑ s', ∑ s, α g s' c * α g s b * ∑ x, m i (a, x) * m x (s, s') := by
        simp only [Finset.mul_sum]
        rw [sum3_swap13]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s', ∑ s, α g s' c * α g s b * ∑ t, m i (t, s') * m t (a, s) := by simp only [assoc]
    _ = ∑ t, ∑ s, m i (t, s) * pi m α g t (a, b) * α g s c := by
        simp only [pi, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        rw [sum3_rot]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

include assoc unitL frob α_one α_mul α_unitary α_hom α_unit in
/-- **The splitting of an edge is zero on the components of the other renumberings**: if the maps
`π` resolve the edge (`π_x π_y^* = [x = y]`), then `(π_g ⊗ π_h) δ π_k^* = 0` unless `k = g h`. -/
theorem branch_component [DecidableEq G] (pi_orth : ∀ x y, pi m α x * (pi m α y)ᴴ = if x = y then 1 else 0)
    (g h k : G) (hk : k ≠ g * h) : branch m e α g h * (pi m α k)ᴴ = 0 := by
  rw [branch_eq assoc unitL frob α_one α_mul α_unitary α_hom α_unit, Matrix.mul_assoc, pi_orth]
  simp only [Ne.symm hk, ↓reduceIte, Matrix.mul_zero]

end Abstract

section SlotResolution

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

theorem compPi_eq (g : SlotPerm (F.slotCount sort)) :
    F.compPi sort R.ι R.α g = pi (F.compMulOf sort R.ι) R.α g := by
  ext i ab
  simp only [compPi, pi, Matrix.of_apply, compMul_eq_compMulOf]

theorem resolution_frob (i j a b : Fin k) :
    ∑ t, F.compMulOf sort R.ι i (a, t) * star (F.compMulOf sort R.ι b (t, j)) =
      ∑ t, star (F.compMulOf sort R.ι t (i, j)) * F.compMulOf sort R.ι t (a, b) := by
  simpa only [Matrix.conjTranspose_apply] using R.compMulOf_frobenius i j a b

theorem resolution_hom (g : SlotPerm (F.slotCount sort)) (i a b : Fin k) :
    ∑ t, R.α g i t * F.compMulOf sort R.ι t (a, b) =
      ∑ s, ∑ s', F.compMulOf sort R.ι i (s, s') * R.α g s a * R.α g s' b := by
  simpa only [compMul_eq_compMulOf] using R.α_mul_hom g i a b

theorem resolution_unit (g : SlotPerm (F.slotCount sort)) :
    R.α g *ᵥ (R.ιᴴ *ᵥ F.frameUnit sort) = R.ιᴴ *ᵥ F.frameUnit sort := R.α_unit g

/-- **`π_g` commutes with the left action** of the algebra of numberings on the edge. -/
theorem renumbering_leftAction (g : SlotPerm (F.slotCount sort)) (i a b c : Fin k) :
    ∑ t, F.compPi sort R.ι R.α g i (t, c) * F.compMulOf sort R.ι t (a, b) =
      ∑ t, F.compMulOf sort R.ι i (a, t) * F.compPi sort R.ι R.α g t (b, c) := by
  simp only [compPi_eq]
  exact pi_leftAction R.compMulOf_assoc g i a b c

/-- **`π_g (η ⊗ η' η'') = π_g (η ⊗ η') α_g(η'')`.** -/
theorem renumbering_rightProduct (g : SlotPerm (F.slotCount sort)) (i a b c : Fin k) :
    ∑ t, F.compPi sort R.ι R.α g i (a, t) * F.compMulOf sort R.ι t (b, c) =
      ∑ t, ∑ s, F.compMulOf sort R.ι i (t, s) * F.compPi sort R.ι R.α g t (a, b) * R.α g s c := by
  simp only [compPi_eq]
  exact pi_rightProduct R.compMulOf_assoc (resolution_hom R) g i a b c

/-- **The renumberings pass every carrier**: the compressed passage through a carrier intertwines
`α_g`, `P (α_g ⊗ 1) = (1 ⊗ α_g) P`. -/
theorem renumbering_passage {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (g : SlotPerm (F.slotCount sort)) :
    F.compPass P sort R.ι * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * F.compPass P sort R.ι := by
  ext ⟨y', v⟩ ⟨u, y⟩
  have h := R.passage_slotAction P g y' v u y
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h

/-- **At a branching renumberings multiply**: `(π_g ⊗ π_h) δ = π_g^* π_{gh}`, with the splitting
`δ (η ⊗ η') = η ⊗ m^* e ⊗ η'` of an edge. -/
theorem renumbering_branch (g h : SlotPerm (F.slotCount sort)) :
    branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h =
      (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α (g * h) := by
  rw [compPi_eq, compPi_eq]
  exact branch_eq R.compMulOf_assoc R.compMulOf_unit_mul (resolution_frob R) R.α_one R.α_mul
    R.α_unitary (resolution_hom R) (resolution_unit R) g h

/-- **The splitting is zero on the component of `k` unless `k = g h`.** -/
theorem renumbering_branch_component (g h k' : SlotPerm (F.slotCount sort)) (hk : k' ≠ g * h) :
    branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h *
      (F.compPi sort R.ι R.α k')ᴴ = 0 := by
  rw [compPi_eq]
  refine branch_component R.compMulOf_assoc R.compMulOf_unit_mul (resolution_frob R) R.α_one
    R.α_mul R.α_unitary (resolution_hom R) (resolution_unit R) ?_ g h k' hk
  intro x y
  rw [← compPi_eq, ← compPi_eq]
  exact R.pi_orth x y

variable (F sort) in
/-- The slot images at slot `j`, one column for each point. -/
def slotMat (j : Fin (n + 2)) : Matrix (Fin k) F.Pt ℂ :=
  Matrix.of fun b c => F.compSlotImage sort R c j b ()

variable (F sort) in
/-- `β_i (η ⊗ v) = η γ_i(v)`: the product with the image at slot `i`. -/
def slotBeta (i : Fin (n + 2)) : Matrix (Fin k) (Fin k × F.Pt) ℂ :=
  F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ slotMat F sort R i)

/-- **`π_g (1 ⊗ γ_j) = β_{g(j)}`**: across an edge in the component of `g` the label at slot `j`
on the far side is the label at slot `g(j)` on the near side. -/
theorem renumbering_slotImage (g : SlotPerm (F.slotCount sort)) (j : Fin (n + 2)) :
    F.compPi sort R.ι R.α g * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ slotMat F sort R j) =
      slotBeta F sort R (slotPerm sort g j) := by
  have moves : R.α g * slotMat F sort R j = slotMat F sort R (slotPerm sort g j) := by
    ext s c
    have h := congrFun (congrFun (R.compSlotImage_moves g c j) s) ()
    simpa only [slotMat, Matrix.mul_apply, Matrix.of_apply] using h
  rw [compPi_eq, pi_eq_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, moves]
  rfl

end SlotResolution

end SymPlGH.Paper.Renumberings
