module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotReorder

/-!
# Operators of a word with two front positions

Theorem 15.22 (the density is, up to order and a positive scalar, the
product of pure pair densities on these pairs and of a pure density on the factors with lines;
all spin spaces are reordered once, first the retained spaces of the pairs and then the
remaining ones).

On the word `f :: g :: v` an operator acts

* on the two front positions alone: `Fr X` for `X` an operator of the pair of front spaces;
* on the tail alone, ungraded: `Tl Y = 1 ⊗ 1 ⊗ Y`;
* on the tail, graded: `Θ Y = D (Tl Y) D` with `D = (-1)^{(p_f + p_g) · |tail|}`, an algebra map that
  is `Γ_f^e ⊗ Γ_g^e ⊗ Y` on homogeneous `Y` of parity `e` (`Θ_hom`); it carries the graded
  embeddings of the tail to those of the word (`embedH_two`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow gradPow_mul gradPow_zero)

variable {S : SiteAlphabet} {f g : Fin S.types} {v : List (Fin S.types)}

/-- The index pairs of the two front spaces. -/
abbrev FrontIdx (S : SiteAlphabet) (f g : Fin S.types) := Fin (S.spin f) × Fin (S.spin g)

/-- The parity of the tail of a word. -/
def totP (v : List (Fin S.types)) : SpinIdx S v → ZMod 2 := fun a => tot a

/-- An operator of the two front spaces acting on the word. -/
def Fr (v : List (Fin S.types)) (X : Matrix (FrontIdx S f g) (FrontIdx S f g) ℂ) :
    Matrix (SpinIdx S (f :: g :: v)) (SpinIdx S (f :: g :: v)) ℂ :=
  fun a b => X (a.1, a.2.1) (b.1, b.2.1) * (if a.2.2 = b.2.2 then 1 else 0)

/-- An operator of the tail acting on the word, ungraded. -/
def Tl (f g : Fin S.types) (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) :
    Matrix (SpinIdx S (f :: g :: v)) (SpinIdx S (f :: g :: v)) ℂ :=
  (1 : Matrix (Fin (S.spin f)) (Fin (S.spin f)) ℂ) ⊗ₖ
    ((1 : Matrix (Fin (S.spin g)) (Fin (S.spin g)) ℂ) ⊗ₖ Y)

/-- The entry of the tail operator of `Y` at `(a, b)` is the entry of `Y` at the tails when the two
    front indices of `a` and `b` agree, and `0` otherwise. -/
theorem Tl_apply (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) (a b : SpinIdx S (f :: g :: v)) :
    Tl f g Y a b = (if a.1 = b.1 then 1 else 0) * ((if a.2.1 = b.2.1 then 1 else 0) * Y a.2.2 b.2.2) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp [Tl, Matrix.one_apply]

/-- The front operator is multiplicative. -/
theorem Fr_mul (X X' : Matrix (FrontIdx S f g) (FrontIdx S f g) ℂ) :
    Fr v X * Fr v X' = Fr v (X * X') := by
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp only [Fr, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  rw [Finset.sum_eq_single a3]
  · by_cases h : a3 = b3 <;> simp [h]
  · intro c3 _ hc; simp [Ne.symm hc]
  · simp

/-- The front operator is additive. -/
theorem Fr_add (X X' : Matrix (FrontIdx S f g) (FrontIdx S f g) ℂ) :
    Fr v (X + X') = Fr v X + Fr v X' := by
  ext a b; simp only [Fr, Matrix.add_apply]; ring

/-- The front operator is homogeneous. -/
theorem Fr_smul (c : ℂ) (X : Matrix (FrontIdx S f g) (FrontIdx S f g) ℂ) :
    Fr v (c • X) = c • Fr v X := by
  ext a b; simp only [Fr, Matrix.smul_apply, smul_eq_mul]; ring

/-- The front operator of the identity is the identity. -/
theorem Fr_one : Fr v (1 : Matrix (FrontIdx S f g) (FrontIdx S f g) ℂ) = 1 := by
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp only [Fr, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3]

/-- The front embedding of a Kronecker product is the Kronecker product with the identity on the
    rest. -/
theorem Fr_kron (A : Matrix (Fin (S.spin f)) (Fin (S.spin f)) ℂ)
    (B : Matrix (Fin (S.spin g)) (Fin (S.spin g)) ℂ) :
    Fr v (A ⊗ₖ B) = A ⊗ₖ (B ⊗ₖ (1 : Matrix (SpinIdx S v) (SpinIdx S v) ℂ)) := by
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp [Fr, Matrix.one_apply]

/-- The tail operator is multiplicative. -/
theorem Tl_mul (Y Y' : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) : Tl f g Y * Tl f g Y' = Tl f g (Y * Y') := by
  rw [Tl, Tl, Tl, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- The tail embedding is additive. -/
theorem Tl_add (Y Y' : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) : Tl f g (Y + Y') = Tl f g Y + Tl f g Y' := by
  rw [Tl, Tl, Tl, kronecker_add, kronecker_add]

/-- The tail operator is homogeneous. -/
theorem Tl_smul (c : ℂ) (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) : Tl f g (c • Y) = c • Tl f g Y := by
  rw [Tl, Tl, kronecker_smul, kronecker_smul]

/-- The tail operator of the identity is the identity. -/
theorem Tl_one : Tl f g (1 : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) = 1 := by
  rw [Tl, one_kronecker_one, one_kronecker_one]

/-- Front and tail operators commute. -/
theorem Fr_Tl_comm (X : Matrix (FrontIdx S f g) (FrontIdx S f g) ℂ) (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) :
    Fr v X * Tl f g Y = Tl f g Y * Fr v X := by
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Tl_apply, Fr]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- The tail embedding is injective when both front spins are positive. -/
theorem Tl_injective {Y Y' : Matrix (SpinIdx S v) (SpinIdx S v) ℂ} (hf : 0 < S.spin f) (hg : 0 < S.spin g)
    (h : Tl f g Y = Tl f g Y') : Y = Y' := by
  ext a b
  have := congrFun (congrFun h (⟨0, hf⟩, ⟨0, hg⟩, a)) (⟨0, hf⟩, ⟨0, hg⟩, b)
  simpa [Tl_apply] using this

/-- The sign `(-1)^{(p_f + p_g) |tail|}`. -/
def Dsg (f g : Fin S.types) (v : List (Fin S.types)) :
    Matrix (SpinIdx S (f :: g :: v)) (SpinIdx S (f :: g :: v)) ℂ :=
  diagonal fun a => Algebra.Super.sgn ((S.parity f a.1.val + S.parity g a.2.1.val) * tot a.2.2)

/-- The front sign operator squares to the identity. -/
theorem Dsg_mul_self : Dsg f g v * Dsg f g v = 1 := by
  rw [Dsg, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext a; exact Algebra.Super.sgn_mul_self _

/-- The graded action of an operator of the tail on the word. -/
def Θ (f g : Fin S.types) (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) :
    Matrix (SpinIdx S (f :: g :: v)) (SpinIdx S (f :: g :: v)) ℂ :=
  Dsg f g v * Tl f g Y * Dsg f g v

/-- The twisted tail operator is multiplicative. -/
theorem Θ_mul (Y Y' : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) : Θ f g Y * Θ f g Y' = Θ f g (Y * Y') := by
  unfold Θ
  rw [show Dsg f g v * Tl f g Y * Dsg f g v * (Dsg f g v * Tl f g Y' * Dsg f g v) =
      Dsg f g v * Tl f g Y * (Dsg f g v * Dsg f g v) * Tl f g Y' * Dsg f g v by
    simp only [Matrix.mul_assoc], Dsg_mul_self, Matrix.mul_one, Matrix.mul_assoc (Dsg f g v),
    Tl_mul, Matrix.mul_assoc]

/-- `Θ` as an algebra map. -/
def ΘAlg (f g : Fin S.types) (v : List (Fin S.types)) :
    Matrix (SpinIdx S v) (SpinIdx S v) ℂ →ₐ[ℂ] Matrix (SpinIdx S (f :: g :: v)) (SpinIdx S (f :: g :: v)) ℂ where
  toFun := Θ f g
  map_one' := by rw [Θ, Tl_one, Matrix.mul_one, Dsg_mul_self]
  map_mul' Y Y' := (Θ_mul Y Y').symm
  map_zero' := by
    rw [Θ, show Tl f g (0 : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) = 0 by
      rw [Tl, kronecker_zero, kronecker_zero], Matrix.mul_zero, Matrix.zero_mul]
  map_add' Y Y' := by rw [Θ, Θ, Θ, Tl_add, Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Θ, Tl_smul, Tl_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Dsg_mul_self]

/-- Entries of the twisted tail embedding `Θ`: the tail entries multiplied by Koszul signs on both
    sides. -/
theorem Θ_apply (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) (a b : SpinIdx S (f :: g :: v)) :
    Θ f g Y a b = Algebra.Super.sgn ((S.parity f a.1.val + S.parity g a.2.1.val) * tot a.2.2) *
      Tl f g Y a b * Algebra.Super.sgn ((S.parity f b.1.val + S.parity g b.2.1.val) * tot b.2.2) := by
  simp [Θ, Dsg, mul_diagonal, diagonal_mul]

/-- On a homogeneous operator of parity `e`, `Θ` is `Γ_f^e ⊗ Γ_g^e ⊗ Y`. -/
theorem Θ_hom {e : ZMod 2} {Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ}
    (hY : Algebra.Super.IsHom (totP v) e Y) :
    Θ f g Y = gradPow f e ⊗ₖ (gradPow g e ⊗ₖ Y) := by
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  rw [Θ_apply, Tl_apply, kronecker_apply, kronecker_apply]
  simp only [gradPow, diagonal_apply]
  by_cases h1 : a1 = b1
  · by_cases h2 : a2 = b2
    · subst h1; subst h2
      simp only [ite_true, one_mul]
      by_cases hy : Y a3 b3 = 0
      · simp [hy]
      · have hp := hY a3 b3 hy
        simp only [totP] at hp
        have : tot b3 = e + tot a3 := by
          have two : ∀ z : ZMod 2, z + z = 0 := by decide
          rw [← hp, add_comm (tot a3), add_assoc, two, add_zero]
        rw [this, mul_add, Algebra.Super.sgn_add]
        have e1 : Algebra.Super.sgn (e * S.parity f a1.val) * Algebra.Super.sgn (e * S.parity g a2.val) =
            Algebra.Super.sgn ((S.parity f a1.val + S.parity g a2.val) * e) := by
          rw [← Algebra.Super.sgn_add]; congr 1; ring
        rw [← e1]
        have s2 := Algebra.Super.sgn_mul_self ((S.parity f a1.val + S.parity g a2.val) * tot a3)
        linear_combination (Algebra.Super.sgn (e * S.parity f a1.val) *
          Algebra.Super.sgn (e * S.parity g a2.val) * Y a3 b3) * s2
    · simp [h2]
  · simp [h1]

/-- On even operators the twisted tail is the tail. -/
theorem Θ_even {Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ} (hY : Algebra.Super.IsHom (totP v) 0 Y) :
    Θ f g Y = Tl f g Y := by
  rw [Θ_hom hY, gradPow_zero, gradPow_zero, Tl]

/-- The twisted tail is injective when both front sites are nonempty. -/
theorem Θ_injective {Y Y' : Matrix (SpinIdx S v) (SpinIdx S v) ℂ} (hf : 0 < S.spin f) (hg : 0 < S.spin g)
    (h : Θ f g Y = Θ f g Y') : Y = Y' := by
  apply Tl_injective hf hg
  have := congrArg (fun M => Dsg f g v * M * Dsg f g v) h
  simp only [Θ] at this
  rwa [show Dsg f g v * (Dsg f g v * Tl f g Y * Dsg f g v) * Dsg f g v =
      (Dsg f g v * Dsg f g v) * Tl f g Y * (Dsg f g v * Dsg f g v) by simp only [Matrix.mul_assoc],
    show Dsg f g v * (Dsg f g v * Tl f g Y' * Dsg f g v) * Dsg f g v =
      (Dsg f g v * Dsg f g v) * Tl f g Y' * (Dsg f g v * Dsg f g v) by simp only [Matrix.mul_assoc],
    Dsg_mul_self, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this

/-! ### Homogeneity of graded embeddings and the gradings -/

/-- The sign map on `ZMod 2` is injective. -/
theorem sgn_injective {a b : ZMod 2} (h : Algebra.Super.sgn a = Algebra.Super.sgn b) : a = b := by
  rcases Algebra.Super.zmod2_cases a with rfl | rfl <;> rcases Algebra.Super.zmod2_cases b with rfl | rfl
  · rfl
  · rw [Algebra.Super.sgn_zero, Algebra.Super.sgn_one] at h; norm_num at h
  · rw [Algebra.Super.sgn_zero, Algebra.Super.sgn_one] at h; norm_num at h
  · rfl

/-- An operator supercommuting with the word grading up to `sgn e` is homogeneous of degree `e`. -/
theorem isHom_of_grading {u : List (Fin S.types)} {e : ZMod 2} {M : Matrix (SpinIdx S u) (SpinIdx S u) ℂ}
    (h : wordGrading u * M = Algebra.Super.sgn e • (M * wordGrading u)) :
    Algebra.Super.IsHom (totP u) e M := by
  intro a b hab
  have := congrFun (congrFun h a) b
  simp only [wordGrading, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  have h2 : Algebra.Super.sgn (tot a) = Algebra.Super.sgn (e + tot b) := by
    rw [Algebra.Super.sgn_add]
    apply mul_right_cancel₀ hab
    linear_combination this
  have h3 := sgn_injective h2
  simp only [totP]
  rw [h3, add_assoc]
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [two, add_zero]

/-- A homogeneous graded embedding is homogeneous for the parity of the word. -/
theorem isHom_embedH {u : List (Fin S.types)} {k : ℕ} (hk : k < u.length) {e : ZMod 2}
    {y : ℕ → ℕ → ℂ} (hy : SlotHom u[k] e y) : Algebra.Super.IsHom (totP u) e (embedH u k e y) :=
  isHom_of_grading (grading_embedH u k hk hy)

/-- **A graded embedding at a tail position** is `Θ` of the graded embedding in the tail. -/
theorem embedH_two {k : ℕ} (hk : k < v.length) {e : ZMod 2} {y : ℕ → ℕ → ℂ} (hy : SlotHom v[k] e y) :
    embedH (f :: g :: v) (k + 2) e y = Θ f g (embedH v k e y) := by
  rw [Θ_hom (isHom_embedH hk hy), embedH_cons_succ', embedH_cons_succ']

/-- The graded embedding at the first front site is a front operator. -/
theorem embedH_zero_Fr (e : ZMod 2) (x : ℕ → ℕ → ℂ) :
    embedH (f :: g :: v) 0 e x = Fr v (sm f x ⊗ₖ (1 : Matrix (Fin (S.spin g)) (Fin (S.spin g)) ℂ)) := by
  rw [Fr_kron, embedH_cons_zero', one_kronecker_one]

/-- The graded embedding at the second front site is a front operator with a parity factor. -/
theorem embedH_one_Fr (e : ZMod 2) (y : ℕ → ℕ → ℂ) :
    embedH (f :: g :: v) 1 e y = Fr v (gradPow f e ⊗ₖ sm g y) := by
  rw [Fr_kron, embedH_cons_succ', embedH_cons_zero']

/-- The grading of `f :: g :: v` is the front parity times the tail of the grading of `v`. -/
theorem wordGrading_two :
    wordGrading (f :: g :: v) = Fr v (gradPow f 1 ⊗ₖ gradPow g 1) * Tl f g (wordGrading v) := by
  rw [wordGrading_cons, wordGrading_cons, Fr_kron, Tl, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- On an odd operator, `Θ` is the front grading times `Tl`. -/
theorem Θ_odd {Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ} (hY : Algebra.Super.IsHom (totP v) 1 Y) :
    Θ f g Y = Fr v (gradPow f 1 ⊗ₖ gradPow g 1) * Tl f g Y := by
  rw [Θ_hom hY, Fr_kron, Tl, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- The front parity operator squares to one. -/
theorem gradPow_kron_sq :
    Fr v (gradPow f 1 ⊗ₖ gradPow g 1) * Fr v (gradPow f 1 ⊗ₖ gradPow g 1) = 1 := by
  rw [Fr_mul, ← mul_kronecker_mul, gradPow_mul_self, gradPow_mul_self, one_kronecker_one, Fr_one]

/-- The grading of the word conjugates `Θ Y` as the grading of the tail conjugates `Y`. -/
theorem grading_Θ (Y : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) :
    wordGrading (f :: g :: v) * Θ f g Y * wordGrading (f :: g :: v) =
      Θ f g (wordGrading v * Y * wordGrading v) := by
  have key : ∀ (pf pg ta tb : ZMod 2) (y : ℂ),
      Algebra.Super.sgn (pf + (pg + ta)) * (Algebra.Super.sgn ((pf + pg) * ta) * y *
        Algebra.Super.sgn ((pf + pg) * tb)) * Algebra.Super.sgn (pf + (pg + tb)) =
      Algebra.Super.sgn ((pf + pg) * ta) * (Algebra.Super.sgn ta * y * Algebra.Super.sgn tb) *
        Algebra.Super.sgn ((pf + pg) * tb) := by
    intro pf pg ta tb y
    rw [← add_assoc, ← add_assoc, Algebra.Super.sgn_add (pf + pg) ta,
      Algebra.Super.sgn_add (pf + pg) tb]
    linear_combination (Algebra.Super.sgn ((pf + pg) * ta) * Algebra.Super.sgn ta * y *
      Algebra.Super.sgn tb * Algebra.Super.sgn ((pf + pg) * tb)) *
        Algebra.Super.sgn_mul_self (pf + pg)
  ext ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp only [wordGrading, diagonal_mul, mul_diagonal, Θ_apply, Tl_apply]
  by_cases h1 : a1 = b1
  · by_cases h2 : a2 = b2
    · subst h1; subst h2
      simp only [ite_true, one_mul]
      exact key _ _ _ _ _
    · simp [h2]
  · simp [h1]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
