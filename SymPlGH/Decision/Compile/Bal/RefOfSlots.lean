module

public import SymPlGH.Decision.Compile.Bal.ActionIff
public import SymPlGH.Decision.Compile.Bal.BalModel

/-!
# The reference and the letters read from passing action slots

Section 43: faithfulness gives the involution and the C*-algebra structure. When the
action checks pass, the span `K` of the left regular matrices `L_i` is a star subalgebra of the
matrices (`Shape.refAlg`), the `L_i` form a self-adjoint basis orthonormal for the matrix trace with
`Σ L_i² = 1` (`Shape.refFrob`, a special dagger Frobenius normalization of `K`), and the action
matrices of every letter extend linearly to commuting star representations of `K` on the left and of
`Kᵐᵒᵖ` on the right (`Shape.letBim`). These letters over the reference form a `BalData`
(`Shape.slotData`) whose flat actions on the reference and on every letter are the listed slots
(`Shape.slotData_fL`, `Shape.slotData_fR`); the balanced word category on them is a model of the
shape (`Shape.slotModel`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MulOpposite SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile
open scoped Matrix

namespace Shape

variable (s : Shape) (A : ℕ → FM)

/-- The span of the left regular matrices. -/
def regSpan : Submodule ℂ (Matrix (Fin s.kdim) (Fin s.kdim) ℂ) := Submodule.span ℂ (Set.range (s.regL A))

variable {s A}

/-- Every left regular action lies in the span of the left regular actions. -/
theorem regL_mem (i : Fin s.kdim) : s.regL A i ∈ s.regSpan A := Submodule.subset_span ⟨i, rfl⟩

/-- When the action checks pass, every element of the span of the left regular actions is `∑ᵢ tr(Lᵢ
    x) Lᵢ`. -/
theorem expand_mem (h : s.ActionChecks A) {x : Matrix (Fin s.kdim) (Fin s.kdim) ℂ} (hx : x ∈ s.regSpan A) :
    ∑ i, Matrix.trace (s.regL A i * x) • s.regL A i = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp only [h.orth, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    conv_rhs => rw [← hx]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- When the action checks pass, the product of two left regular actions lies in their span. -/
theorem mul_regL_mem (h : s.ActionChecks A) (i j : Fin s.kdim) : s.regL A i * s.regL A j ∈ s.regSpan A := by
  rw [h.mul i j]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (regL_mem l)

/-- Under the action checks the span of the left regular actions is closed under products. -/
theorem mul_mem_regSpan (h : s.ActionChecks A) {x y : Matrix (Fin s.kdim) (Fin s.kdim) ℂ}
    (hx : x ∈ s.regSpan A) (hy : y ∈ s.regSpan A) : x * y ∈ s.regSpan A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact mul_regL_mem h i j
    | zero => simp
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

/-- Under the action checks the identity lies in the span of the left regular actions. -/
theorem one_mem_regSpan (h : s.ActionChecks A) : (1 : Matrix (Fin s.kdim) (Fin s.kdim) ℂ) ∈ s.regSpan A := by
  rw [← h.sumSq]
  exact Submodule.sum_mem _ fun i _ => mul_regL_mem h i i

/-- Under the action checks the span of the left regular actions is closed under adjoints. -/
theorem star_mem_regSpan (h : s.ActionChecks A) {x : Matrix (Fin s.kdim) (Fin s.kdim) ℂ}
    (hx : x ∈ s.regSpan A) : star x ∈ s.regSpan A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Matrix.star_eq_conjTranspose, h.sa i]
    exact regL_mem i
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- **The reference**: the span of the left regular matrices, a star subalgebra. -/
def refAlg (h : s.ActionChecks A) : StarSubalgebra ℂ (Matrix (Fin s.kdim) (Fin s.kdim) ℂ) where
  carrier := s.regSpan A
  mul_mem' hx hy := mul_mem_regSpan h hx hy
  one_mem' := one_mem_regSpan h
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_regSpan h)
  star_mem' hx := star_mem_regSpan h hx

variable (h : s.ActionChecks A)

/-- The basis of the reference. -/
def refB (i : Fin s.kdim) : s.refAlg h := ⟨s.regL A i, regL_mem i⟩

/-- The trace of the reference. -/
def refTau : s.refAlg h →ₗ[ℂ] ℂ where
  toFun x := Matrix.trace (x : Matrix (Fin s.kdim) (Fin s.kdim) ℂ)
  map_add' _ _ := Matrix.trace_add _ _
  map_smul' _ _ := Matrix.trace_smul _ _

/-- The matrix of a finite sum in the reference algebra is the sum of the matrices. -/
theorem coe_sum_ref {ι : Type*} (t : Finset ι) (f : ι → s.refAlg h) :
    ((∑ i ∈ t, f i : s.refAlg h) : Matrix (Fin s.kdim) (Fin s.kdim) ℂ) = ∑ i ∈ t, (f i : Matrix _ _ ℂ) :=
  AddSubmonoidClass.coe_finsetSum _ _

/-- **The special dagger Frobenius normalization of the reference.** -/
@[reducible] def refFrob : RefFrobenius (s.refAlg h) where
  k := s.kdim
  b := s.refB h
  τ := s.refTau h
  trace_comm x y := Matrix.trace_mul_comm x.1 y.1
  trace_star x := by
    show Matrix.trace (star x.1) = star (Matrix.trace x.1)
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  sa i := Subtype.ext (by
    show star (s.regL A i) = s.regL A i
    rw [Matrix.star_eq_conjTranspose, h.sa i])
  orthonormal i j := h.orth i j
  expand a := Subtype.ext (by
    rw [coe_sum_ref]
    exact expand_mem h a.2)
  sum_sq := Subtype.ext (by
    rw [coe_sum_ref]
    exact h.sumSq)

/-! ### The letters -/

variable (g : ℕ)

/-- The linear extension of the left actions on the letter `g`. -/
def leftLin : s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ where
  toFun a := ∑ i, s.refTau h (s.refB h i * a) • s.letL A g i
  map_add' a b := by simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The linear extension of the right actions on the letter `g`. -/
def rightLin : s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ where
  toFun a := ∑ i, s.refTau h (s.refB h i * a) • s.letR A g i
  map_add' a b := by simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The basis of the reference read from the slots is orthonormal for its trace. -/
theorem tau_bb (i j : Fin s.kdim) :
    s.refTau h (s.refB h i * s.refB h j) = if i = j then 1 else 0 := h.orth i j

/-- The left action of letter `g` on the `j`-th basis element is its `j`-th left action slot. -/
theorem leftLin_b (j : Fin s.kdim) : s.leftLin h g (s.refB h j) = s.letL A g j := by
  show ∑ i, s.refTau h (s.refB h i * s.refB h j) • s.letL A g i = _
  simp only [tau_bb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The right action of letter `g` on the `j`-th basis element is its `j`-th right action slot. -/
theorem rightLin_b (j : Fin s.kdim) : s.rightLin h g (s.refB h j) = s.letR A g j := by
  show ∑ i, s.refTau h (s.refB h i * s.refB h j) • s.letR A g i = _
  simp only [tau_bb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The trace of a product of three basis elements of the reference is the structure constant. -/
theorem tau_bbb (l i j : Fin s.kdim) :
    s.refTau h (s.refB h l * (s.refB h i * s.refB h j)) = s.cst A l i j := by
  show Matrix.trace (s.regL A l * (s.regL A i * s.regL A j)) = _
  rw [← Matrix.mul_assoc]; rfl

/-- The coefficients of an element of the reference. -/
theorem expand_ref (a : s.refAlg h) : ∑ i : Fin s.kdim, s.refTau h (s.refB h i * a) • s.refB h i = a :=
  (s.refFrob h).expand a

/-- A linear map on the reference expands over the basis with coefficients `τ(b_i a)`. -/
theorem lin_expand (f : s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ) (a : s.refAlg h) :
    f a = ∑ i, s.refTau h (s.refB h i * a) • f (s.refB h i) := by
  conv_lhs => rw [← expand_ref h a]
  simp only [map_sum, map_smul]

/-- Bilinear identities on the reference follow from the basis. -/
theorem bilin_ext (f₁ f₂ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ)
    (hb : ∀ i j, f₁ (s.refB h i) (s.refB h j) = f₂ (s.refB h i) (s.refB h j))
    (a c : s.refAlg h) : f₁ a c = f₂ a c := by
  rw [← expand_ref h a, ← expand_ref h c]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb]

/-- When the letter checks pass, the left action of letter `g` is multiplicative. -/
theorem leftLin_mul (h' : s.LetterChecks A g) (a c : s.refAlg h) :
    s.leftLin h g (a * c) = s.leftLin h g a * s.leftLin h g c := by
  let f₁ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
    (LinearMap.mul ℂ (s.refAlg h)).compr₂ (s.leftLin h g)
  let f₂ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
    (LinearMap.mul ℂ (Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ)).compl₁₂ (s.leftLin h g) (s.leftLin h g)
  refine bilin_ext h g f₁ f₂ (fun i j => ?_) a c
  show s.leftLin h g (s.refB h i * s.refB h j) =
    s.leftLin h g (s.refB h i) * s.leftLin h g (s.refB h j)
  rw [leftLin_b, leftLin_b, h'.mulL i j, lin_expand h g (s.leftLin h g)]
  simp only [leftLin_b, tau_bbb]

/-- The right action of a letter reverses products. -/
theorem rightLin_mul (h' : s.LetterChecks A g) (a c : s.refAlg h) :
    s.rightLin h g (c * a) = s.rightLin h g a * s.rightLin h g c := by
  let f₁ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
    ((LinearMap.mul ℂ (s.refAlg h)).flip).compr₂ (s.rightLin h g)
  let f₂ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
    (LinearMap.mul ℂ (Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ)).compl₁₂ (s.rightLin h g) (s.rightLin h g)
  refine bilin_ext h g f₁ f₂ (fun i j => ?_) a c
  show s.rightLin h g (s.refB h j * s.refB h i) =
    s.rightLin h g (s.refB h i) * s.rightLin h g (s.refB h j)
  rw [rightLin_b, rightLin_b, h'.mulR i j, lin_expand h g (s.rightLin h g)]
  simp only [rightLin_b, tau_bbb]

/-- When the letter checks pass, the left action of letter `g` is unital. -/
theorem leftLin_one (h' : s.LetterChecks A g) : s.leftLin h g 1 = 1 := by
  show ∑ i, s.refTau h (s.refB h i * 1) • s.letL A g i = 1
  simp only [mul_one]
  exact h'.unitL

/-- The right action of a letter sends one to the identity. -/
theorem rightLin_one (h' : s.LetterChecks A g) : s.rightLin h g 1 = 1 := by
  show ∑ i, s.refTau h (s.refB h i * 1) • s.letR A g i = 1
  simp only [mul_one]
  exact h'.unitR

/-- `τ(b_i a*)` is the conjugate of `τ(b_i a)`. -/
theorem tau_b_star (i : Fin s.kdim) (a : s.refAlg h) :
    s.refTau h (s.refB h i * star a) = star (s.refTau h (s.refB h i * a)) := by
  show Matrix.trace (s.regL A i * star a.1) = star (Matrix.trace (s.regL A i * a.1))
  rw [Matrix.star_eq_conjTranspose, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h.sa i,
    Matrix.trace_mul_comm]

/-- The left action of a letter sends adjoints to adjoints. -/
theorem leftLin_star (h' : s.LetterChecks A g) (a : s.refAlg h) :
    s.leftLin h g (star a) = (s.leftLin h g a)ᴴ := by
  show ∑ i, s.refTau h (s.refB h i * star a) • s.letL A g i =
    (∑ i, s.refTau h (s.refB h i * a) • s.letL A g i)ᴴ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, h'.saL i, tau_b_star]

/-- The right action of a letter sends adjoints to adjoints. -/
theorem rightLin_star (h' : s.LetterChecks A g) (a : s.refAlg h) :
    s.rightLin h g (star a) = (s.rightLin h g a)ᴴ := by
  show ∑ i, s.refTau h (s.refB h i * star a) • s.letR A g i =
    (∑ i, s.refTau h (s.refB h i * a) • s.letR A g i)ᴴ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, h'.saR i, tau_b_star]

/-- The left and right actions of a letter commute. -/
theorem left_right_comm (h' : s.LetterChecks A g) (a c : s.refAlg h) :
    s.leftLin h g a * s.rightLin h g c = s.rightLin h g c * s.leftLin h g a := by
  let f₁ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
    (LinearMap.mul ℂ (Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ)).compl₁₂ (s.leftLin h g) (s.rightLin h g)
  let f₂ : s.refAlg h →ₗ[ℂ] s.refAlg h →ₗ[ℂ] Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
    (LinearMap.mul ℂ (Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ)).flip.compl₁₂ (s.leftLin h g) (s.rightLin h g)
  refine bilin_ext h g f₁ f₂ (fun i j => ?_) a c
  show s.leftLin h g (s.refB h i) * s.rightLin h g (s.refB h j) =
    s.rightLin h g (s.refB h j) * s.leftLin h g (s.refB h i)
  rw [leftLin_b, rightLin_b, h'.comm i j]

include h in
/-- The checks of every letter; they hold vacuously for letters of size `0`. -/
theorem letterChecks_of : s.LetterChecks A g := by
  by_cases hg : g < s.dims.length
  · exact h.letters g hg
  · have h0 : s.dim g = 0 := by
      rw [Shape.dim, List.getD_eq_default _ _ (by omega)]
    have hs : ∀ M N : Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ, M = N := fun M N => by
      ext i; exact absurd i.isLt (by omega)
    exact ⟨fun _ _ => hs _ _, hs _ _, fun _ => hs _ _, fun _ _ => hs _ _, hs _ _, fun _ => hs _ _,
      fun _ _ => hs _ _⟩

/-- **The letter `g` over the reference.** -/
def letBim : RefBimodule (s.refAlg h) where
  ι := Fin (s.dim g)
  left := AlgHom.ofLinearMap (s.leftLin h g) (leftLin_one h g (letterChecks_of h g))
    (leftLin_mul h g (letterChecks_of h g))
  right := AlgHom.ofLinearMap ((s.rightLin h g).comp (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap)
    (rightLin_one h g (letterChecks_of h g))
    (fun a c => rightLin_mul h g (letterChecks_of h g) (unop a) (unop c))
  left_star a := leftLin_star h g (letterChecks_of h g) a
  right_star a := rightLin_star h g (letterChecks_of h g) a
  commute a c := left_right_comm h g (letterChecks_of h g) a c

/-- **The letters over the reference read from the slots.** -/
@[reducible] def slotData : BalData where
  K := s.refAlg h
  F := s.refFrob h
  A g := ⟨s.letBim h g⟩
  dim g := s.dim g
  enum _ := Equiv.refl _

end Shape

end SymPlGH.Decision.Compile.Bal
