module

public import SymPlGH.Evaluation.Ordinary.FibreActFaith
public import SymPlGH.Evaluation.Ordinary.FibreLeftAct
public import SymPlGH.Algebra.SuperStar.Basic

/-!
# Lemma 17.20: from the coordinates to the calculus; Lemma 17.18

In a regular fibre a map is determined by its coordinates (CR4), and the coordinates of a
juxtaposition are joined through `J` (CR2). The two displays of the edge lemma say the same thing,
the second in the coordinates; this file derives the first from the second.

* `unit_of_coords`: if the coordinates of `φ` fix the unit vector at every face label, then
  `φ η = η` (both maps carry the unit to the unit);
* `mul_of_coords`: let `Q` be a map of `N` whose coordinates vanish between different face labels and
  whose range at a face label is read through a coordinate superalgebra `A`; if the coordinates of a
  passage `P` of `N` through itself are the signed exchange on homogeneous elements and the
  coordinates of `φ` reverse the products of homogeneous elements with the sign
  `(-1)^(|x||y|)`, then `φ ∇ = ∇ (φ ⊗ φ) P` on the range of `Q ⊗ Q`.

Lemma 17.18 (`adjoint_of_A0`): `x†` is the image of the cup `∇* u` under the
functional `⟨x, ·⟩` on one factor (`cupDagger`, `cupDaggerR`; the two agree and are the star of the
algebra, `cupDagger_eq_sstar`); it is an involution reversing products, `⟨u, x y⟩ = ⟨u, y x⟩`, `⟨x, y⟩ = ⟨u, x† y⟩`, the left and the right
multiplications by `x` have as adjoints the left and the right multiplications by `x†`, and the
trace `y ↦ ⟨u, y⟩` is positive on `x† x` for `x ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeCalculus

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Algebra.SuperStar
open scoped Kronecker

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

theorem map_sub' {X Y : Word L} (f g : F.homSpan X Y) (a b : Lab) : R.map (f - g) a b = R.map f a b - R.map g a b := by
  rw [sub_eq_add_neg, R.map_add, ← neg_one_smul ℂ g, R.map_smul, neg_one_smul, sub_eq_add_neg]

theorem entry_eq_mulVec {m n : Type} [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) (i : m) (j : n) :
    M i j = (M *ᵥ Pi.single j 1) i := by
  simp

theorem relTensorVec_add_l {I₁ I₂ : Lab → Type} (b : Lab) (x x' : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (x + x') y = relTensorVec b x y + relTensorVec b x' y := by
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs with h
  · subst h; ring
  · simp

theorem relTensorVec_add_r {I₁ I₂ : Lab → Type} (b : Lab) (x : I₁ b → ℂ) (y y' : I₂ b → ℂ) :
    relTensorVec b x (y + y') = relTensorVec b x y + relTensorVec b x y' := by
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs with h
  · subst h; ring
  · simp

theorem relTensorVec_neg_l {I₁ I₂ : Lab → Type} (b : Lab) (x : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (-x) y = -relTensorVec b x y := by
  funext p
  simp only [relTensorVec, Pi.neg_apply]
  split_ifs with h
  · subst h; ring
  · simp

theorem relTensorVec_zero_l {I₁ I₂ : Lab → Type} (b : Lab) (y : I₂ b → ℂ) :
    relTensorVec (I₁ := I₁) b 0 y = 0 := by
  funext p; simp [relTensorVec]

theorem relTensorVec_zero_r {I₁ I₂ : Lab → Type} (b : Lab) (x : I₁ b → ℂ) :
    relTensorVec (I₂ := I₂) b x 0 = 0 := by
  funext p; simp [relTensorVec]

/-- A matrix on the coordinate space of a juxtaposition is determined by its values on the joined
vectors `J (x ⊗ y)` (CR2). -/
theorem matrix_ext_J {X Y Z : Word L} {a c : Lab} (M M' : Matrix (R.Idx Z a c) (R.Idx (.tensor X Y) a c) ℂ)
    (h : ∀ b (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ),
      M *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) = M' *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y)) : M = M' := by
  have hv : ∀ w, M *ᵥ w = M' *ᵥ w := by
    intro w
    have hw : w = R.J X Y a c *ᵥ ((R.J X Y a c)ᴴ *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, (R.j_unitary X Y a c).2, Matrix.one_mulVec]
    rw [hw, eq_sum_relTensorVec_single ((R.J X Y a c)ᴴ *ᵥ w)]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h b]
  ext i j
  rw [entry_eq_mulVec M, entry_eq_mulVec M', hv]

/-- **The unit, from the coordinates**: if the coordinates of `φ` fix the unit vector of `η` at
every face label, then `φ η = η`. -/
theorem unit_of_coords {N : Word L} (φ : F.homSpan N N) (η : F.homSpan .empty N)
    (h : ∀ a, R.map φ a a *ᵥ R.unitVec η a = R.unitVec η a) : φ.1 * η.1 = η.1 := by
  have key : (⟨φ.1 * η.1, F.comp_mem η.2 φ.2⟩ : F.homSpan .empty N) - η = 0 := by
    refine R.faithful _ fun a b => ?_
    rw [map_sub', show R.map (⟨φ.1 * η.1, F.comp_mem η.2 φ.2⟩ : F.homSpan .empty N) a b =
      R.map φ a b * R.map η a b from R.map_comp η φ a b]
    ext i j
    by_cases hab : a = b
    · subst hab
      have hj : j = R.unitPt a := by
        have hc : Fintype.card (R.Idx .empty a a) = 1 := by simpa using R.unit_dim a a
        exact Fintype.card_le_one_iff_subsingleton.mp hc.le |>.elim j _
      subst hj
      rw [Matrix.sub_apply, entry_eq_mulVec (R.map φ a a * R.map η a a), entry_eq_mulVec (R.map η a a),
        ← Matrix.mulVec_mulVec]
      have hu := h a
      unfold RegularFibre.unitVec at hu
      rw [hu, sub_self, Matrix.zero_apply]
    · have hc : Fintype.card (R.Idx .empty a b) = 0 := by simpa [hab] using R.unit_dim a b
      exact (Fintype.card_eq_zero_iff.mp hc).elim j
  have := congrArg Subtype.val (sub_eq_zero.mp key)
  exact this

variable {N : Word L} (μ : F.homSpan (.tensor N N) N) (φ Q : F.homSpan N N) (Pc : F.homSpan (.tensor N N) (.tensor N N))
  {A : FinSuperStarAlgebra} (sc : ∀ a : Lab, (Fin A.N → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ))

/-- **The product, from the coordinates**: `φ ∇ = ∇ (φ ⊗ φ) P` on the range of `Q ⊗ Q`, when the
coordinates of `Q` vanish between different face labels and have their range at a face label read
through `A`, the coordinates of `P` are the signed exchange on homogeneous elements, and the
coordinates of `φ` reverse products of homogeneous elements with the sign `(-1)^(|x||y|)`. -/
theorem mul_of_coords (hoff : ∀ a b, a ≠ b → R.map Q a b = 0)
    (hrange : ∀ a (v : R.Idx N a a → ℂ), ∃ x, R.map Q a a *ᵥ v = sc a x)
    (hpass : ∀ a x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
      R.map Pc a a *ᵥ (R.J N N a a *ᵥ relTensorVec a (sc a x) (sc a y)) =
        (if bx && by' then -1 else 1 : ℂ) • (R.J N N a a *ᵥ relTensorVec a (sc a y) (sc a x)))
    (hanti : ∀ a x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
      R.map φ a a *ᵥ R.leftMul μ (sc a x) a (sc a y) =
        (if bx && by' then -1 else 1 : ℂ) • R.leftMul μ (R.map φ a a *ᵥ sc a y) a (R.map φ a a *ᵥ sc a x)) :
    φ.1 * μ.1 * (Q.1 ⊗ₖ Q.1) = μ.1 * (φ.1 ⊗ₖ φ.1) * Pc.1 * (Q.1 ⊗ₖ Q.1) := by
  set QQ : F.homSpan (.tensor N N) (.tensor N N) := ⟨Q.1 ⊗ₖ Q.1, F.tensor_mem Q.2 Q.2⟩
  set ΦΦ : F.homSpan (.tensor N N) (.tensor N N) := ⟨φ.1 ⊗ₖ φ.1, F.tensor_mem φ.2 φ.2⟩
  set φμ : F.homSpan (.tensor N N) N := ⟨φ.1 * μ.1, F.comp_mem μ.2 φ.2⟩
  set μΦ : F.homSpan (.tensor N N) N := ⟨μ.1 * ΦΦ.1, F.comp_mem ΦΦ.2 μ.2⟩
  set μΦP : F.homSpan (.tensor N N) N := ⟨μΦ.1 * Pc.1, F.comp_mem Pc.2 μΦ.2⟩
  set lhs : F.homSpan (.tensor N N) N := ⟨φμ.1 * QQ.1, F.comp_mem QQ.2 φμ.2⟩
  set rhs : F.homSpan (.tensor N N) N := ⟨μΦP.1 * QQ.1, F.comp_mem QQ.2 μΦP.2⟩
  suffices hlr : lhs - rhs = 0 from congrArg Subtype.val (sub_eq_zero.mp hlr)
  refine R.faithful _ fun a c => ?_
  have e1 : R.map lhs a c = R.map φ a c * R.map μ a c * R.map QQ a c := by
    rw [show R.map lhs a c = R.map φμ a c * R.map QQ a c from R.map_comp QQ φμ a c,
      show R.map φμ a c = R.map φ a c * R.map μ a c from R.map_comp μ φ a c]
  have e2 : R.map rhs a c = R.map μ a c * R.map ΦΦ a c * R.map Pc a c * R.map QQ a c := by
    rw [show R.map rhs a c = R.map μΦP a c * R.map QQ a c from R.map_comp QQ μΦP a c,
      show R.map μΦP a c = R.map μΦ a c * R.map Pc a c from R.map_comp Pc μΦ a c,
      show R.map μΦ a c = R.map μ a c * R.map ΦΦ a c from R.map_comp ΦΦ μ a c]
  rw [map_sub', e1, e2, sub_eq_zero]
  refine matrix_ext_J R _ _ fun b x y => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [show R.map QQ a c *ᵥ (R.J N N a c *ᵥ relTensorVec b x y) =
    R.J N N a c *ᵥ relTensorVec b (R.map Q a b *ᵥ x) (R.map Q b c *ᵥ y) from R.j_natural Q Q a c b x y]
  by_cases hab : a = b
  · subst hab
    by_cases hbc : a = c
    · subst hbc
      obtain ⟨x', hx'⟩ := hrange a x
      obtain ⟨y', hy'⟩ := hrange a y
      rw [hx', hy']
      have hom : ∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
          R.map φ a a *ᵥ (R.map μ a a *ᵥ (R.J N N a a *ᵥ relTensorVec a (sc a x) (sc a y))) =
            R.map μ a a *ᵥ (R.map ΦΦ a a *ᵥ (R.map Pc a a *ᵥ (R.J N N a a *ᵥ relTensorVec a (sc a x) (sc a y)))) := by
        intro x y bx by' hx hy
        rw [hpass a x y bx by' hx hy, Matrix.mulVec_smul, Matrix.mulVec_smul,
          show R.map ΦΦ a a *ᵥ (R.J N N a a *ᵥ relTensorVec a (sc a y) (sc a x)) =
            R.J N N a a *ᵥ relTensorVec a (R.map φ a a *ᵥ sc a y) (R.map φ a a *ᵥ sc a x) from
            R.j_natural φ φ a a a (sc a y) (sc a x)]
        exact hanti a x y bx by' hx hy
      have split : ∀ z : Fin A.N → ℂ, ∃ ze zo, z = ze + zo ∧ A.γ *ᵥ ze = ze ∧ A.γ *ᵥ zo = -zo := by
        intro z
        refine ⟨(1 / 2 : ℂ) • (z + A.γ *ᵥ z), (1 / 2 : ℂ) • (z - A.γ *ᵥ z), ?_, ?_, ?_⟩
        · funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        · rw [Matrix.mulVec_smul, Matrix.mulVec_add, FinSuperStarAlgebra.γ_γ, add_comm]
        · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, FinSuperStarAlgebra.γ_γ]
          funext i; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      obtain ⟨xe, xo, rfl, hxe, hxo⟩ := split x'
      obtain ⟨ye, yo, rfl, hye, hyo⟩ := split y'
      have hxe' : A.γ *ᵥ xe = if false then -xe else xe := hxe
      have hxo' : A.γ *ᵥ xo = if true then -xo else xo := hxo
      have hye' : A.γ *ᵥ ye = if false then -ye else ye := hye
      have hyo' : A.γ *ᵥ yo = if true then -yo else yo := hyo
      simp only [map_add, relTensorVec_add_l, relTensorVec_add_r, Matrix.mulVec_add]
      rw [hom xe ye false false hxe' hye', hom xe yo false true hxe' hyo', hom xo ye true false hxo' hye',
        hom xo yo true true hxo' hyo']
    · rw [hoff a c hbc, Matrix.zero_mulVec, relTensorVec_zero_r, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [hoff a b hab, Matrix.zero_mulVec, relTensorVec_zero_l, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

end Fibre

/-! ## Lemma 17.18 -/

section Adjoint

variable (A : FinSuperStarAlgebra)

/-- **The cup of `A₀`**: `∇* u`, a vector of `A₀ ⊗ A₀`. -/
def cupA : Fin A.N × Fin A.N → ℂ := A.mᴴ *ᵥ A.u

/-- **The adjoint from the cup, on the first factor**: `x†` is the image of `∇* u` under the
functional `⟨x, ·⟩` on its first factor. -/
def cupDagger (x : Fin A.N → ℂ) : Fin A.N → ℂ := fun j => ∑ i, star (x i) * cupA A (i, j)

/-- **The adjoint from the cup, on the second factor**: the image of `∇* u` under the functional
`⟨x, ·⟩` on its second factor. -/
def cupDaggerR (x : Fin A.N → ℂ) : Fin A.N → ℂ := fun i => ∑ j, star (x j) * cupA A (i, j)

theorem star_τ_mul_single (x : Fin A.N → ℂ) (j : Fin A.N) :
    star (A.τ (A.mul x (Pi.single j 1))) = ∑ i, star (x i) * cupA A (i, j) := by
  simp only [FinSuperStarAlgebra.τ, FinSuperStarAlgebra.mul, cupA, dotProduct, Matrix.mulVec,
    SymPlGH.Algebra.SuperStar.vecTensor, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Pi.single_apply,
    star_sum, star_mul', star_star, Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The cup is symmetric**, by `⟨u, x y⟩ = ⟨u, y x⟩`. -/
theorem cupA_symm (i j : Fin A.N) : cupA A (i, j) = cupA A (j, i) := by
  have e : ∀ i j, star (A.τ (A.mul (Pi.single i 1) (Pi.single j 1))) = cupA A (i, j) := fun i j => by
    rw [star_τ_mul_single]
    simp [Pi.single_apply]
  rw [← e, ← e, A.τ_mul_comm]

/-- **The adjoint built from the cup is the star of the algebra**, on the first factor. -/
theorem cupDagger_eq_sstar (x : Fin A.N → ℂ) : cupDagger A x = A.sstar x := by
  funext j
  have h := A.τ_form (A.sstar x) (Pi.single j 1)
  rw [A.sstar_sstar] at h
  have h2 : FinSuperStarAlgebra.inner (A.sstar x) (Pi.single j 1) = star (A.sstar x j) := by
    simp [FinSuperStarAlgebra.inner, dotProduct, Pi.single_apply]
  rw [h2] at h
  rw [cupDagger, ← star_τ_mul_single, h, star_star]

/-- **The two factors give the same adjoint** (the cup is symmetric, by `⟨u, x y⟩ = ⟨u, y x⟩`). -/
theorem cupDaggerR_eq_sstar (x : Fin A.N → ℂ) : cupDaggerR A x = A.sstar x := by
  rw [← cupDagger_eq_sstar]
  funext i
  simp only [cupDaggerR, cupDagger, cupA_symm A i]

/-- **The adjoint of `A₀`**: the adjoint `x† = cupDagger x` built from the cup `∇* u` (equally on
either factor) is an involution that reverses products; the functional `τ = ⟨u, ·⟩` is a trace,
`⟨u, x y⟩ = ⟨u, y x⟩`; `⟨x, y⟩ = ⟨u, x† y⟩`; the left and the right multiplication by `x` have as
adjoints the left and the right multiplication by `x†`; and `τ` is positive on `x† x` for `x ≠ 0`. -/
theorem adjoint_of_A0 :
    (∀ x, cupDaggerR A x = cupDagger A x) ∧
    (∀ x y, A.τ (A.mul x y) = A.τ (A.mul y x)) ∧
    (∀ x, cupDagger A (cupDagger A x) = x) ∧
    (∀ x y, cupDagger A (A.mul x y) = A.mul (cupDagger A y) (cupDagger A x)) ∧
    (∀ x y, FinSuperStarAlgebra.inner x y = A.τ (A.mul (cupDagger A x) y)) ∧
    (∀ x y z, FinSuperStarAlgebra.inner (A.mul x y) z = FinSuperStarAlgebra.inner y (A.mul (cupDagger A x) z)) ∧
    (∀ x y z, FinSuperStarAlgebra.inner (A.mul y x) z = FinSuperStarAlgebra.inner y (A.mul z (cupDagger A x))) ∧
    (∀ x, x ≠ 0 → 0 < (A.τ (A.mul (cupDagger A x) x)).re) := by
  simp only [cupDagger_eq_sstar, cupDaggerR_eq_sstar]
  refine ⟨fun _ => trivial, A.τ_mul_comm, A.sstar_sstar, A.sstar_mul, fun x y => (A.τ_form x y).symm,
    fun x y z => ?_, fun x y z => ?_, fun x hx => ?_⟩
  · rw [← A.τ_form, ← A.τ_form, A.sstar_mul, A.mul_assoc']
  · rw [← A.τ_form, ← A.τ_form, A.sstar_mul, A.mul_assoc', A.τ_mul_comm (A.sstar x), A.mul_assoc']
  · rw [A.τ_form]
    unfold FinSuperStarAlgebra.inner
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [show star (x j) * x j = ((Complex.normSq (x j) : ℝ) : ℂ) by
        rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    · rw [show star (x i) * x i = ((Complex.normSq (x i) : ℝ) : ℂ) by
        rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.ofReal_re]
      exact Complex.normSq_pos.mpr hi

end Adjoint

end SymPlGH.Paper.EdgeCalculus
