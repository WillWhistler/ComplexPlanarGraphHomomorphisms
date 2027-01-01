module

public import SymPlGH.Paper.ComponentGrades.DoubledWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The parts of the doubled wire are invertible bimodules over the grade-zero algebra

For a graded algebra of matrices with coisometric products (`MatchingCutAlgebra`), with parts `C_g`
indexed by a finite abelian group, let `B = C_0` be the grade-zero algebra. Every part `C_g` is a
`B`-bimodule, `B` acting by multiplication on the left and on the right. Following Mathlib's
convention (`Mathlib/Algebra/Module/Bimodule.lean`), a `B`-bimodule is a module over
`B ⊗[ℂ] Bᵐᵒᵖ`, `(b ⊗ op b') • x = b * x * b'`.

Mathlib has no tensor product over a noncommutative ring, so the balanced tensor product
`C_g ⊗_B C_h` is defined here as the quotient of `C_g ⊗[ℂ] C_h` by the balancing relations
`(x b) ⊗ y = x ⊗ (b y)`, `b ∈ B` (`MatchingCutAlgebra.BalancedTensor`); it is a `B`-bimodule by the
left action on the first factor and the right action on the second.

* `MatchingCutAlgebra.mulEquiv`: the multiplication `C_g ⊗_B C_h → C_(g+h)`, `x ⊗ y ↦ x y`, is an
  isomorphism of `B`-bimodules; for every split of the unit `1 = ∑_i a_i a'_i` with `a_i ∈ C_g`,
  `a'_i ∈ C_(-g)`, its inverse is `z ↦ ∑_i a_i ⊗ a'_i z` (`MatchingCutAlgebra.mulEquiv_symm_apply`);
* `MatchingCutAlgebra.part_invertible`: every part is an invertible `B`-bimodule:
  `C_g ⊗_B C_(-g) ≅ B` and `C_(-g) ⊗_B C_g ≅ B` as `B`-bimodules, both by the multiplication;
* `MatchingCutAlgebra.star_image_part`: the adjoint carries `C_g` onto `C_(-g)`;
* `FineCut.doubledWire_invertible`: all of this for the doubled wire at a component of the fine
  opening (Section 15, Step 2 of the pieces).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ComponentGrades

open Matrix TensorProduct MulOpposite

namespace MatchingCutAlgebra

variable (A : SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra)

/-- **The grade-zero algebra** `B = C_0`, as a subalgebra of the matrices. -/
def gradeZero : Subalgebra ℂ (Matrix A.ι A.ι ℂ) where
  carrier := A.part 0
  mul_mem' {a b} ha hb := by
    have h := A.mul_mem ha hb
    rwa [add_zero] at h
  one_mem' := A.one_mem
  add_mem' := (A.part 0).add_mem
  zero_mem' := (A.part 0).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (A.part 0).smul_mem c A.one_mem

theorem mem_gradeZero {a : Matrix A.ι A.ι ℂ} : a ∈ gradeZero A ↔ a ∈ A.part 0 := Iff.rfl

/-- The ring `B ⊗[ℂ] Bᵐᵒᵖ` over which a `B`-bimodule is a module. -/
abbrev Env : Type := gradeZero A ⊗[ℂ] (gradeZero A)ᵐᵒᵖ

variable {A}

theorem mul_mem_of_zero_left {g : A.G} {b x : Matrix A.ι A.ι ℂ} (hb : b ∈ A.part 0)
    (hx : x ∈ A.part g) : b * x ∈ A.part g := by
  have h := A.mul_mem hb hx
  rwa [zero_add] at h

theorem mul_mem_of_zero_right {g : A.G} {b x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g)
    (hb : b ∈ A.part 0) : x * b ∈ A.part g := by
  have h := A.mul_mem hx hb
  rwa [add_zero] at h

variable (A)

/-! ### The bimodule structure of a part -/

/-- Left multiplication by an element of `B` on the part `C_g`. -/
def lmul (g : A.G) (b : gradeZero A) : Module.End ℂ (A.part g) where
  toFun x := ⟨(b : Matrix A.ι A.ι ℂ) * x, mul_mem_of_zero_left b.2 x.2⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

/-- Right multiplication by an element of `B` on the part `C_g`. -/
def rmul (g : A.G) (b : gradeZero A) : Module.End ℂ (A.part g) where
  toFun x := ⟨(x : Matrix A.ι A.ι ℂ) * b, mul_mem_of_zero_right x.2 b.2⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

@[simp] theorem lmul_coe (g : A.G) (b : gradeZero A) (x : A.part g) :
    ((lmul A g b x : A.part g) : Matrix A.ι A.ι ℂ) = b * x := rfl

@[simp] theorem rmul_coe (g : A.G) (b : gradeZero A) (x : A.part g) :
    ((rmul A g b x : A.part g) : Matrix A.ι A.ι ℂ) = x * b := rfl

/-- The left action of `B` on `C_g`, an algebra map. -/
def leftAct (g : A.G) : gradeZero A →ₐ[ℂ] Module.End ℂ (A.part g) where
  toFun := lmul A g
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' b b' := LinearMap.ext fun x => Subtype.ext (by simp [Matrix.mul_assoc])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' b b' := LinearMap.ext fun x => Subtype.ext (by simp [Matrix.add_mul])
  commutes' c := LinearMap.ext fun x => Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one])

/-- The right action of `B` on `C_g`, an algebra map from `Bᵐᵒᵖ`. -/
def rightAct (g : A.G) : (gradeZero A)ᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (A.part g) where
  toFun b := rmul A g (unop b)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' b b' := LinearMap.ext fun x => Subtype.ext (by simp [Matrix.mul_assoc])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' b b' := LinearMap.ext fun x => Subtype.ext (by simp [Matrix.mul_add])
  commutes' c := LinearMap.ext fun x => Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one])

theorem leftAct_apply (g : A.G) (b : gradeZero A) (x : A.part g) :
    leftAct A g b x = lmul A g b x := rfl

theorem rightAct_apply (g : A.G) (b : (gradeZero A)ᵐᵒᵖ) (x : A.part g) :
    rightAct A g b x = rmul A g (unop b) x := rfl

theorem act_commute (g : A.G) (b : gradeZero A) (b' : (gradeZero A)ᵐᵒᵖ) :
    Commute (leftAct A g b) (rightAct A g b') :=
  LinearMap.ext fun x => Subtype.ext (by
    simp [Module.End.mul_apply, leftAct_apply, rightAct_apply, Matrix.mul_assoc])

/-- **Every part `C_g` is a `B`-bimodule**: `(b ⊗ op b') • x = b * x * b'`. -/
instance partBimodule (g : A.G) : Module (Env A) (A.part g) :=
  Module.compHom _ (Algebra.TensorProduct.lift (leftAct A g) (rightAct A g)
    (act_commute A g)).toRingHom

theorem part_smul_def (g : A.G) (s : Env A) (x : A.part g) :
    s • x = Algebra.TensorProduct.lift (leftAct A g) (rightAct A g) (act_commute A g) s x := rfl

/-- The bimodule action on a part is two-sided multiplication. -/
@[simp] theorem part_tmul_smul_coe (g : A.G) (b : gradeZero A) (b' : (gradeZero A)ᵐᵒᵖ)
    (x : A.part g) :
    (((b ⊗ₜ[ℂ] b' : Env A) • x : A.part g) : Matrix A.ι A.ι ℂ) =
      (b : Matrix A.ι A.ι ℂ) * x * (unop b' : gradeZero A) := by
  rw [part_smul_def, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
  simp [leftAct_apply, rightAct_apply, Matrix.mul_assoc]

/-! ### The balanced tensor product -/

/-- The tensor product `C_g ⊗[ℂ] C_h` is an additive group (named, so that quotients by its
submodules are found). -/
instance partTensorAddCommGroup (g h : A.G) : AddCommGroup (A.part g ⊗[ℂ] A.part h) :=
  TensorProduct.addCommGroup

/-- The balancing relations `(x b) ⊗ y - x ⊗ (b y)` in `C_g ⊗[ℂ] C_h`, `b ∈ B`. -/
def balancing (g h : A.G) : Submodule ℂ (A.part g ⊗[ℂ] A.part h) :=
  Submodule.span ℂ {t | ∃ (x : A.part g) (b : gradeZero A) (y : A.part h),
    t = rmul A g b x ⊗ₜ y - x ⊗ₜ lmul A h b y}

/-- **The balanced tensor product** `C_g ⊗_B C_h` over the grade-zero algebra. -/
abbrev BalancedTensor (g h : A.G) : Type := (A.part g ⊗[ℂ] A.part h) ⧸ balancing A g h

/-- The class of `x ⊗ y` in `C_g ⊗_B C_h`. -/
def btmk {g h : A.G} (x : A.part g) (y : A.part h) : BalancedTensor A g h :=
  Submodule.Quotient.mk (x ⊗ₜ y)

variable {A}

theorem btmk_balance {g h : A.G} (x : A.part g) (b : gradeZero A) (y : A.part h) :
    btmk A (rmul A g b x) y = btmk A x (lmul A h b y) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨x, b, y, rfl⟩)

theorem btmk_add_left {g h : A.G} (x x' : A.part g) (y : A.part h) :
    btmk A (x + x') y = btmk A x y + btmk A x' y := by
  simp [btmk, TensorProduct.add_tmul]

theorem btmk_sum_left {g h : A.G} {κ : Type} [Fintype κ] (x : κ → A.part g) (y : A.part h) :
    btmk A (∑ i, x i) y = ∑ i, btmk A (x i) y := by
  simp only [btmk, TensorProduct.sum_tmul]
  exact map_sum (Submodule.mkQ _) _ _

/-- Two linear maps out of `C_g ⊗_B C_h` agree if they agree on every `x ⊗ y`. -/
theorem bt_ext {g h : A.G} {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {f f' : BalancedTensor A g h →ₗ[ℂ] Q} (H : ∀ x y, f (btmk A x y) = f' (btmk A x y)) :
    f = f' :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun x y => H x y)

variable (A)

/-- The left action of `b ∈ B` on `C_g ⊗_B C_h`, on the first factor. -/
def btLeft (g h : A.G) (b : gradeZero A) : Module.End ℂ (BalancedTensor A g h) :=
  (balancing A g h).mapQ (balancing A g h) (TensorProduct.map (lmul A g b) LinearMap.id) (by
    rw [balancing, Submodule.span_le]
    rintro _ ⟨x, b', y, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, TensorProduct.map_tmul,
      LinearMap.id_apply]
    have e : lmul A g b (rmul A g b' x) = rmul A g b' (lmul A g b x) :=
      Subtype.ext (by simp [Matrix.mul_assoc])
    rw [e]
    exact Submodule.subset_span ⟨_, b', y, rfl⟩)

/-- The right action of `b ∈ B` on `C_g ⊗_B C_h`, on the second factor. -/
def btRight (g h : A.G) (b : gradeZero A) : Module.End ℂ (BalancedTensor A g h) :=
  (balancing A g h).mapQ (balancing A g h) (TensorProduct.map LinearMap.id (rmul A h b)) (by
    rw [balancing, Submodule.span_le]
    rintro _ ⟨x, b', y, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, TensorProduct.map_tmul,
      LinearMap.id_apply]
    have e : rmul A h b (lmul A h b' y) = lmul A h b' (rmul A h b y) :=
      Subtype.ext (by simp [Matrix.mul_assoc])
    rw [e]
    exact Submodule.subset_span ⟨x, b', _, rfl⟩)

@[simp] theorem btLeft_btmk (g h : A.G) (b : gradeZero A) (x : A.part g) (y : A.part h) :
    btLeft A g h b (btmk A x y) = btmk A (lmul A g b x) y := rfl

@[simp] theorem btRight_btmk (g h : A.G) (b : gradeZero A) (x : A.part g) (y : A.part h) :
    btRight A g h b (btmk A x y) = btmk A x (rmul A h b y) := rfl

/-- The left action of `B` on `C_g ⊗_B C_h`, an algebra map. -/
def btLeftAct (g h : A.G) : gradeZero A →ₐ[ℂ] Module.End ℂ (BalancedTensor A g h) where
  toFun := btLeft A g h
  map_one' := bt_ext fun x y => by
    rw [btLeft_btmk, Module.End.one_apply]
    congr 1
    exact Subtype.ext (by simp)
  map_mul' b b' := bt_ext fun x y => by
    rw [btLeft_btmk, Module.End.mul_apply, btLeft_btmk, btLeft_btmk]
    congr 1
    exact Subtype.ext (by simp [Matrix.mul_assoc])
  map_zero' := bt_ext fun x y => by
    rw [btLeft_btmk, LinearMap.zero_apply]
    have e : lmul A g 0 x = 0 := Subtype.ext (by simp)
    simp [e, btmk]
  map_add' b b' := bt_ext fun x y => by
    rw [btLeft_btmk, LinearMap.add_apply, btLeft_btmk, btLeft_btmk, ← btmk_add_left]
    congr 1
    exact Subtype.ext (by simp [Matrix.add_mul])
  commutes' c := bt_ext fun x y => by
    rw [btLeft_btmk, Module.algebraMap_end_apply]
    have e : lmul A g (algebraMap ℂ (gradeZero A) c) x = c • x :=
      Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
    rw [e]
    simp only [btmk]
    rw [← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul]

/-- The right action of `B` on `C_g ⊗_B C_h`, an algebra map from `Bᵐᵒᵖ`. -/
def btRightAct (g h : A.G) : (gradeZero A)ᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (BalancedTensor A g h) where
  toFun b := btRight A g h (unop b)
  map_one' := bt_ext fun x y => by
    rw [unop_one, btRight_btmk, Module.End.one_apply]
    congr 1
    exact Subtype.ext (by simp)
  map_mul' b b' := bt_ext fun x y => by
    rw [btRight_btmk, Module.End.mul_apply, btRight_btmk, btRight_btmk]
    congr 1
    exact Subtype.ext (by simp [Matrix.mul_assoc])
  map_zero' := bt_ext fun x y => by
    rw [unop_zero, btRight_btmk, LinearMap.zero_apply]
    have e : rmul A h 0 y = 0 := Subtype.ext (by simp)
    simp [e, btmk]
  map_add' b b' := bt_ext fun x y => by
    rw [unop_add, btRight_btmk, LinearMap.add_apply, btRight_btmk, btRight_btmk]
    have e : rmul A h (unop b + unop b') y = rmul A h (unop b) y + rmul A h (unop b') y :=
      Subtype.ext (by simp [Matrix.mul_add])
    simp [e, btmk, TensorProduct.tmul_add]
  commutes' c := bt_ext fun x y => by
    rw [MulOpposite.algebraMap_apply, unop_op, btRight_btmk, Module.algebraMap_end_apply]
    have e : rmul A h (algebraMap ℂ (gradeZero A) c) y = c • y :=
      Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
    simp [e, btmk, TensorProduct.tmul_smul]

theorem btAct_commute (g h : A.G) (b : gradeZero A) (b' : (gradeZero A)ᵐᵒᵖ) :
    Commute (btLeftAct A g h b) (btRightAct A g h b') :=
  bt_ext fun _ _ => rfl

/-- **The balanced tensor product `C_g ⊗_B C_h` is a `B`-bimodule**:
`(b ⊗ op b') • (x ⊗ y) = (b x) ⊗ (y b')`. -/
instance balancedTensorBimodule (g h : A.G) : Module (Env A) (BalancedTensor A g h) :=
  Module.compHom _ (Algebra.TensorProduct.lift (btLeftAct A g h) (btRightAct A g h)
    (btAct_commute A g h)).toRingHom

theorem bt_smul_def (g h : A.G) (s : Env A) (t : BalancedTensor A g h) :
    s • t = Algebra.TensorProduct.lift (btLeftAct A g h) (btRightAct A g h)
      (btAct_commute A g h) s t := rfl

@[simp] theorem tmul_smul_btmk (g h : A.G) (b : gradeZero A) (b' : (gradeZero A)ᵐᵒᵖ)
    (x : A.part g) (y : A.part h) :
    (b ⊗ₜ[ℂ] b' : Env A) • btmk A x y = btmk A (lmul A g b x) (rmul A h (unop b') y) := rfl

variable {A}

/-- A `ℂ`-linear map between `B`-bimodules (built from commuting actions) is a bimodule map once
it commutes with the actions of the pure tensors `b ⊗ op b'`. -/
theorem env_map_smul {M N : Type} [AddCommGroup M] [Module ℂ M] [Module (Env A) M]
    [AddCommGroup N] [Module ℂ N] [Module (Env A) N] (φ : M →+ N)
    (H : ∀ (b : gradeZero A) (b' : (gradeZero A)ᵐᵒᵖ) (x : M),
      φ ((b ⊗ₜ[ℂ] b' : Env A) • x) = (b ⊗ₜ[ℂ] b' : Env A) • φ x) (s : Env A) (x : M) :
    φ (s • x) = s • φ x := by
  induction s using TensorProduct.inductionOn with
  | tmul b b' => exact H b b' x
  | add s s' hs hs' => simp [add_smul, hs, hs']

variable (A)

/-! ### The multiplication `C_g ⊗_B C_h → C_(g+h)` -/

/-- The multiplication `C_g × C_h → C_(g+h)`, bilinear over `ℂ`. -/
def mulBil (g h : A.G) : A.part g →ₗ[ℂ] A.part h →ₗ[ℂ] A.part (g + h) :=
  LinearMap.mk₂ ℂ (fun x y => ⟨(x : Matrix A.ι A.ι ℂ) * y, A.mul_mem x.2 y.2⟩)
    (fun x x' y => Subtype.ext (by simp [Matrix.add_mul]))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp [Matrix.mul_add]))
    (fun c x y => Subtype.ext (by simp))

/-- **The multiplication** `C_g ⊗_B C_h → C_(g+h)`, `x ⊗ y ↦ x y`. -/
def mulMap (g h : A.G) : BalancedTensor A g h →ₗ[ℂ] A.part (g + h) :=
  (balancing A g h).liftQ (TensorProduct.lift (mulBil A g h)) (by
    rw [balancing, Submodule.span_le]
    rintro _ ⟨x, b, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul]
    exact Subtype.ext (by simp [mulBil, Matrix.mul_assoc]))

@[simp] theorem mulMap_btmk_coe (g h : A.G) (x : A.part g) (y : A.part h) :
    ((mulMap A g h (btmk A x y) : A.part (g + h)) : Matrix A.ι A.ι ℂ) = x * y := rfl

variable {A}

/-- Left multiplication by `a ∈ C_k` as a map `C_h' → C_h`, for `k + h' = h`. -/
def lmulBy {k h' h : A.G} (a : Matrix A.ι A.ι ℂ) (ha : a ∈ A.part k) (hk : k + h' = h) :
    A.part h' →ₗ[ℂ] A.part h where
  toFun z := ⟨a * z, hk ▸ A.mul_mem ha z.2⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

/-- The map `z ↦ ∑_i a_i ⊗ a'_i z`, `C_(g+h) → C_g ⊗_B C_h`, for elements `a_i ∈ C_g` and
`a'_i ∈ C_(-g)`. -/
def splitMap {g h : A.G} {κ : Type} [Fintype κ] (a a' : κ → Matrix A.ι A.ι ℂ)
    (ha : ∀ i, a i ∈ A.part g) (ha' : ∀ i, a' i ∈ A.part (-g)) :
    A.part (g + h) →ₗ[ℂ] BalancedTensor A g h :=
  ∑ i, (balancing A g h).mkQ ∘ₗ TensorProduct.mk ℂ _ _ ⟨a i, ha i⟩ ∘ₗ
    lmulBy (a' i) (ha' i) (neg_add_cancel_left g h)

theorem splitMap_apply {g h : A.G} {κ : Type} [Fintype κ] (a a' : κ → Matrix A.ι A.ι ℂ)
    (ha : ∀ i, a i ∈ A.part g) (ha' : ∀ i, a' i ∈ A.part (-g)) (z : A.part (g + h)) :
    splitMap (h := h) a a' ha ha' z =
      ∑ i, btmk A ⟨a i, ha i⟩ (lmulBy (a' i) (ha' i) (neg_add_cancel_left g h) z) := by
  simp [splitMap, LinearMap.sum_apply, btmk]

theorem mulMap_splitMap {g h : A.G} {κ : Type} [Fintype κ] (a a' : κ → Matrix A.ι A.ι ℂ)
    (ha : ∀ i, a i ∈ A.part g) (ha' : ∀ i, a' i ∈ A.part (-g)) (hs : ∑ i, a i * a' i = 1)
    (z : A.part (g + h)) : mulMap A g h (splitMap a a' ha ha' z) = z := by
  apply Subtype.ext
  rw [splitMap_apply, map_sum, Submodule.coe_sum]
  simp only [mulMap_btmk_coe]
  change ∑ i, a i * (a' i * (z : Matrix A.ι A.ι ℂ)) = z
  simp only [← Matrix.mul_assoc, ← Finset.sum_mul, hs, Matrix.one_mul]

theorem splitMap_mulMap {g h : A.G} {κ : Type} [Fintype κ] (a a' : κ → Matrix A.ι A.ι ℂ)
    (ha : ∀ i, a i ∈ A.part g) (ha' : ∀ i, a' i ∈ A.part (-g)) (hs : ∑ i, a i * a' i = 1)
    (t : BalancedTensor A g h) : splitMap a a' ha ha' (mulMap A g h t) = t := by
  have H : (splitMap a a' ha ha') ∘ₗ mulMap A g h = LinearMap.id := bt_ext fun x y => by
    rw [LinearMap.comp_apply, splitMap_apply, LinearMap.id_apply]
    have e : ∀ i, btmk A (⟨a i, ha i⟩ : A.part g)
        (lmulBy (a' i) (ha' i) (neg_add_cancel_left g h) (mulMap A g h (btmk A x y))) =
        btmk A (⟨a i * (a' i * x), mul_mem_of_zero_right (ha i)
          (by have := A.mul_mem (ha' i) x.2; rwa [neg_add_cancel] at this)⟩ : A.part g) y := by
      intro i
      have hb : a' i * x ∈ gradeZero A := by
        have := A.mul_mem (ha' i) x.2; rwa [neg_add_cancel] at this
      have e1 : lmulBy (a' i) (ha' i) (neg_add_cancel_left g h) (mulMap A g h (btmk A x y)) =
          lmul A h ⟨a' i * x, hb⟩ y := Subtype.ext (by
        change a' i * ((x : Matrix A.ι A.ι ℂ) * y) = (a' i * x) * y
        rw [Matrix.mul_assoc])
      rw [e1, ← btmk_balance]
      rfl
    simp only [e]
    rw [← btmk_sum_left]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, a i * (a' i * (x : Matrix A.ι A.ι ℂ)) = x
    simp only [← Matrix.mul_assoc, ← Finset.sum_mul, hs, Matrix.one_mul]
  exact LinearMap.congr_fun H t

theorem mulMap_smul (g h : A.G) (s : Env A) (t : BalancedTensor A g h) :
    mulMap A g h (s • t) = s • mulMap A g h t := by
  refine env_map_smul (mulMap A g h).toAddMonoidHom (fun b b' t => ?_) s t
  change mulMap A g h ((btLeftAct A g h b * btRightAct A g h b') t) =
    (leftAct A (g + h) b * rightAct A (g + h) b') (mulMap A g h t)
  have H : mulMap A g h ∘ₗ (btLeftAct A g h b * btRightAct A g h b') =
      (leftAct A (g + h) b * rightAct A (g + h) b') ∘ₗ mulMap A g h := bt_ext fun x y => by
    apply Subtype.ext
    change (b : Matrix A.ι A.ι ℂ) * x * (y * (unop b' : gradeZero A)) =
      b * (x * y * (unop b' : gradeZero A))
    simp [Matrix.mul_assoc]
  exact LinearMap.congr_fun H t

variable (A)

/-- **The multiplication `C_g ⊗_B C_h → C_(g+h)` is an isomorphism of `B`-bimodules.** -/
def mulEquiv (g h : A.G) : BalancedTensor A g h ≃ₗ[Env A] A.part (g + h) where
  toFun := mulMap A g h
  map_add' := map_add _
  map_smul' := mulMap_smul g h
  invFun := splitMap (A.split g).x (A.split g).y (A.split g).x_mem (A.split g).y_mem
  left_inv := splitMap_mulMap _ _ _ _ (A.split g).sum
  right_inv := mulMap_splitMap _ _ _ _ (A.split g).sum

/-- The isomorphism `mulEquiv` is the multiplication: `x ⊗ y ↦ x y`. -/
@[simp] theorem mulEquiv_btmk (g h : A.G) (x : A.part g) (y : A.part h) :
    ((mulEquiv A g h (btmk A x y) : A.part (g + h)) : Matrix A.ι A.ι ℂ) = x * y := rfl

/-- **The inverse of the multiplication from a split of the unit**: for every finite family with
`a_i ∈ C_g`, `a'_i ∈ C_(-g)` and `∑_i a_i a'_i = 1`, the inverse of `C_g ⊗_B C_h → C_(g+h)` is
`z ↦ ∑_i a_i ⊗ a'_i z`. -/
theorem mulEquiv_symm_apply (g h : A.G) {κ : Type} [Fintype κ] (a a' : κ → Matrix A.ι A.ι ℂ)
    (ha : ∀ i, a i ∈ A.part g) (ha' : ∀ i, a' i ∈ A.part (-g)) (hs : ∑ i, a i * a' i = 1)
    (z : A.part (g + h)) :
    (mulEquiv A g h).symm z = splitMap a a' ha ha' z := by
  rw [LinearEquiv.symm_apply_eq]
  exact (mulMap_splitMap a a' ha ha' hs z).symm

/-- Equal grades give isomorphic bimodules, by the identity of the matrices. -/
def partCongr {g g' : A.G} (e : g = g') : A.part g ≃ₗ[Env A] A.part g' := by
  subst e
  exact LinearEquiv.refl _ _

@[simp] theorem partCongr_coe {g g' : A.G} (e : g = g') (x : A.part g) :
    ((partCongr A e x : A.part g') : Matrix A.ι A.ι ℂ) = x := by
  subst e
  rfl

/-- **Every part is an invertible bimodule over the grade-zero algebra**: the multiplications
`C_g ⊗_B C_(-g) → C_0` and `C_(-g) ⊗_B C_g → C_0` are isomorphisms of `B`-bimodules. -/
theorem part_invertible (g : A.G) :
    (∃ e : BalancedTensor A g (-g) ≃ₗ[Env A] A.part 0,
      ∀ x y, ((e (btmk A x y) : A.part 0) : Matrix A.ι A.ι ℂ) = x * y) ∧
    (∃ e : BalancedTensor A (-g) g ≃ₗ[Env A] A.part 0,
      ∀ x y, ((e (btmk A x y) : A.part 0) : Matrix A.ι A.ι ℂ) = x * y) :=
  ⟨⟨(mulEquiv A g (-g)).trans (partCongr A (add_neg_cancel g)), fun x y => by
      simp [LinearEquiv.trans_apply]⟩,
    ⟨(mulEquiv A (-g) g).trans (partCongr A (neg_add_cancel g)), fun x y => by
      simp [LinearEquiv.trans_apply]⟩⟩

/-- **The adjoint carries `C_g` onto `C_(-g)`.** -/
theorem star_image_part (g : A.G) :
    (fun a : Matrix A.ι A.ι ℂ => aᴴ) '' (A.part g : Set (Matrix A.ι A.ι ℂ)) = A.part (-g) := by
  ext a
  refine ⟨?_, fun ha => ⟨aᴴ, ?_, conjTranspose_conjTranspose a⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact A.star_mem hb
  · have h := A.star_mem ha
    rwa [neg_neg] at h

end MatchingCutAlgebra

section FineCut

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Paper.ComponentGrades.MatchingCutAlgebra
  SymPlGH.Evaluation.Odd.Selection

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The parts of the doubled wire at a component of the fine opening are invertible bimodules
over the grade-zero algebra** (Section 15, Step 2 of the pieces): with `B` the part of grade `0`,
for all grades `g`, `h` the multiplication `C_g ⊗_B C_h → C_(g+h)` is an isomorphism of
`B`-bimodules, whose inverse is `z ↦ ∑_i a_i ⊗ a'_i z` for every split `1 = ∑_i a_i a'_i` of the
unit with `a_i ∈ C_g`, `a'_i ∈ C_(-g)`, and such a split exists for every `g`; in particular
`C_g ⊗_B C_(-g) ≅ B ≅ C_(-g) ⊗_B C_g` by the multiplication; and the adjoint carries the part of
grade `g` onto the part of grade `-g`. -/
theorem FineCut.doubledWire_invertible :
    (∀ g h : c.cutAlg.G, ∃ e : BalancedTensor c.cutAlg g h ≃ₗ[Env c.cutAlg] c.cutAlg.part (g + h),
      (∀ x y, ((e (btmk c.cutAlg x y) : c.cutAlg.part (g + h)) : Matrix c.cutAlg.ι c.cutAlg.ι ℂ) =
        x * y) ∧
      ∀ {κ : Type} [Fintype κ] (a a' : κ → Matrix c.cutAlg.ι c.cutAlg.ι ℂ)
        (ha : ∀ i, a i ∈ c.cutAlg.part g) (ha' : ∀ i, a' i ∈ c.cutAlg.part (-g)),
        ∑ i, a i * a' i = 1 → ∀ z, e.symm z = MatchingCutAlgebra.splitMap a a' ha ha' z) ∧
    (∀ g : c.cutAlg.G, ∃ (κ : Type) (_ : Fintype κ) (a a' : κ → Matrix c.cutAlg.ι c.cutAlg.ι ℂ),
      (∀ i, a i ∈ c.cutAlg.part g) ∧ (∀ i, a' i ∈ c.cutAlg.part (-g)) ∧ ∑ i, a i * a' i = 1) ∧
    (∀ g : c.cutAlg.G,
      (∃ e : BalancedTensor c.cutAlg g (-g) ≃ₗ[Env c.cutAlg] c.cutAlg.part 0,
        ∀ x y, ((e (btmk c.cutAlg x y) : c.cutAlg.part 0) : Matrix c.cutAlg.ι c.cutAlg.ι ℂ) =
          x * y) ∧
      (∃ e : BalancedTensor c.cutAlg (-g) g ≃ₗ[Env c.cutAlg] c.cutAlg.part 0,
        ∀ x y, ((e (btmk c.cutAlg x y) : c.cutAlg.part 0) : Matrix c.cutAlg.ι c.cutAlg.ι ℂ) =
          x * y)) ∧
    ∀ g : c.cutAlg.G, (fun a : Matrix c.cutAlg.ι c.cutAlg.ι ℂ => aᴴ) ''
      (c.cutAlg.part g : Set (Matrix c.cutAlg.ι c.cutAlg.ι ℂ)) = c.cutAlg.part (-g) :=
  ⟨fun g h => ⟨mulEquiv c.cutAlg g h, mulEquiv_btmk c.cutAlg g h,
      fun a a' ha ha' hs z => mulEquiv_symm_apply c.cutAlg g h a a' ha ha' hs z⟩,
    MatchingCutAlgebra.exists_unit_split _, part_invertible c.cutAlg,
    star_image_part c.cutAlg⟩

end FineCut

end SymPlGH.Paper.ComponentGrades
