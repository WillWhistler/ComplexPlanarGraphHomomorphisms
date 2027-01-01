module

public import SymPlGH.Paper.Section15StepsLiftsBalance

/-!
# Section 15.11, Lemma 15.57: the product of two modules over a list algebra, through the regular modules

For a right module `X` and a left module `Y` of the list algebra `𝒜`, with vectors `ι_X : X̲ → X` and `ι_Y : Y̲ → Y`,
the maps `U_X : X̲ ⊗ 𝒜 → X`, `x ⊗ e_q ↦ r(e_q) ι_X x` and `U_Y : 𝒜 ⊗ Y̲ → Y`, `e_q ⊗ y ↦ l(e_q) ι_Y y` are maps of
modules, `𝒜` acting on itself by its product. When they are coisometries, the product `X ⊗_𝒜 Y` is carried by them
from the product of the regular modules, which is `m^* m` by the Frobenius law. With a further isometry `V` into the
range of `U_X^* U_X ⊗ U_Y^* U_Y` whose range projection is `m^* m` there, `J = (U_X ⊗ U_Y) V` is an isometry onto
`X ⊗_𝒜 Y` (proof of Lemma 15.57: the product of two lifts at places that share no number).

* `regular_frobenius_apply`, `balanceWith_regular_apply`: the product of the two regular modules, `m^* m`;
* `pairUR`, `pairUL`, `pairUR_intertwine`, `pairUL_intertwine`: the two maps of modules;
* `balanceWith_pair_transport`: `X ⊗_𝒜 Y = (U_X ⊗ U_Y) (X̲ ⊗ 𝒜 ⊗_𝒜 𝒜 ⊗ Y̲) (U_X ⊗ U_Y)^*`;
* `pairMid`, `pairJ`, `pairJ_isometry`, `pairJ_range`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Regular

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The product of the two regular modules**, in coordinates: `∑_p c(p) m(a, (a', p₁)) m(b, (p₂, b')) =
∑_c conj m(c, (a, b)) m(c, (a', b'))`. -/
theorem regular_frobenius_apply (a b a' b' : F.Tup sort) :
    ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p *
        F.frameMul sort a (a', p.1) * F.frameMul sort b (p.2, b') =
      ∑ c, star (F.frameMul sort c (a, b)) * F.frameMul sort c (a', b') := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ p2 : F.Tup sort, ∑ p1, coUnit (F.frameMul sort) (F.frameUnit sort) (p1, p2) *
      F.frameMul sort a (a', p1) * F.frameMul sort b (p2, b') =
      star (F.frameMul sort a' (a, p2)) * F.frameMul sort b (p2, b') := by
    intro p2
    rw [← Finset.sum_mul, coUnit_central_left sort a p2 a']
  simp only [h1]
  have h2 := frameMul_frobenius F sort a' b' a b
  have h3 := congrArg star h2
  simp only [star_sum, star_mul', star_star] at h3
  rw [h3]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Regular

section Pair

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)
  {X Y Lx Ly : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Lx] [DecidableEq Lx]
  [Fintype Ly] [DecidableEq Ly]

/-- **`U_X : X̲ ⊗ 𝒜 → X`**, `x ⊗ e_q ↦ r(e_q) ι x`. -/
def pairUR (r : (F.Tup sort → ℂ) → Matrix X X ℂ) (ι : Matrix X Lx ℂ) : Matrix X (Lx × F.Tup sort) ℂ :=
  Matrix.of fun p q => (r (Pi.single q.2 1) * ι) p q.1

/-- **`U_Y : 𝒜 ⊗ Y̲ → Y`**, `e_q ⊗ y ↦ l(e_q) ι y`. -/
def pairUL (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ) (ι : Matrix Y Ly ℂ) : Matrix Y (F.Tup sort × Ly) ℂ :=
  Matrix.of fun p q => (l (Pi.single q.1 1) * ι) p q.2

variable {sort}

theorem pair_frameProd_single_left (q : F.Tup sort) (c : F.Tup sort → ℂ) :
    F.frameProd sort (Pi.single q 1) c = fun z => ∑ y, F.frameMul sort z (q, y) * c y := by
  funext z
  simp [CodeFamily.frameProd, Pi.single_apply]

theorem pair_frameProd_single_right (q : F.Tup sort) (c : F.Tup sort → ℂ) :
    F.frameProd sort c (Pi.single q 1) = fun z => ∑ x, F.frameMul sort z (x, q) * c x := by
  funext z
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **`U_X` is a map of right modules**: `U_X (1 ⊗ R_c) = r(c) U_X`. -/
theorem pairUR_intertwine {r : (F.Tup sort → ℂ) → Matrix X X ℂ} (hr : IsRightActionOf sort r) (ι : Matrix X Lx ℂ)
    (c : F.Tup sort → ℂ) :
    pairUR sort r ι * ((1 : Matrix Lx Lx ℂ) ⊗ₖ listRight F sort c) = r c * pairUR sort r ι := by
  ext p ⟨x, q⟩
  have e : r c * r (Pi.single q 1) = r (F.frameProd sort (Pi.single q 1) c) := (hr.mul _ _).symm
  have hR : (r c * pairUR sort r ι) p (x, q) = ((r c * r (Pi.single q 1) : Matrix X X ℂ) * ι : Matrix X Lx ℂ) p x := by
    simp only [Matrix.mul_apply, pairUR, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hR, e, pair_frameProd_single_left, hr.expand (fun z => ∑ y, F.frameMul sort z (q, y) * c y)]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.one_apply, listRight, rightMulM,
    Matrix.of_apply, pairUR, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_pos rfl]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`U_Y` is a map of left modules**: `U_Y (L_c ⊗ 1) = l(c) U_Y`. -/
theorem pairUL_intertwine {l : (F.Tup sort → ℂ) → Matrix Y Y ℂ} (hl : IsLeftActionOf sort l) (ι : Matrix Y Ly ℂ)
    (c : F.Tup sort → ℂ) :
    pairUL sort l ι * (listLeft F sort c ⊗ₖ (1 : Matrix Ly Ly ℂ)) = l c * pairUL sort l ι := by
  ext p ⟨q, y⟩
  have e : l c * l (Pi.single q 1) = l (F.frameProd sort c (Pi.single q 1)) := (hl.mul _ _).symm
  have hR : (l c * pairUL sort l ι) p (q, y) = ((l c * l (Pi.single q 1) : Matrix Y Y ℂ) * ι : Matrix Y Ly ℂ) p y := by
    simp only [Matrix.mul_apply, pairUL, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hR, e, pair_frameProd_single_right, hl.expand (fun z => ∑ x, F.frameMul sort z (x, q) * c x)]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.one_apply, listLeft, leftMulM,
    Matrix.of_apply, pairUL, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The product of the regular modules beside `X̲` and `Y̲`**: `X̲ ⊗ 𝒜 ⊗_𝒜 𝒜 ⊗ Y̲`. -/
abbrev pairMid : Matrix ((Lx × F.Tup sort) × (F.Tup sort × Ly)) ((Lx × F.Tup sort) × (F.Tup sort × Ly)) ℂ :=
  balanceWith sort (fun c => (1 : Matrix Lx Lx ℂ) ⊗ₖ listRight F sort c)
    (fun c => listLeft F sort c ⊗ₖ (1 : Matrix Ly Ly ℂ))

/-- **The product of the regular modules is `m^* m`**, beside the identities of `X̲` and `Y̲`. -/
theorem pairMid_apply (x x' : Lx) (a a' b b' : F.Tup sort) (y y' : Ly) :
    (pairMid (F := F) (Lx := Lx) (Ly := Ly) (sort := sort)) ((x, a), (b, y)) ((x', a'), (b', y')) =
      (if x = x' ∧ y = y' then 1 else 0) *
        ∑ c, star (F.frameMul sort c (a, b)) * F.frameMul sort c (a', b') := by
  rw [← regular_frobenius_apply sort a b a' b']
  simp only [pairMid, balanceWith, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.one_apply, listRight, listLeft, rightMulM, leftMulM, Matrix.of_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy] <;> ring

/-- `U_X ⊗ U_Y`. -/
abbrev pairK (sort : Fin N → Bool) (r : (F.Tup sort → ℂ) → Matrix X X ℂ) (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ)
    (ιX : Matrix X Lx ℂ) (ιY : Matrix Y Ly ℂ) : Matrix (X × Y) ((Lx × F.Tup sort) × (F.Tup sort × Ly)) ℂ :=
  pairUR sort r ιX ⊗ₖ pairUL sort l ιY

/-- **The product over `𝒜`, carried by `U_X ⊗ U_Y`**: when `U_X U_X^* = 1` and `U_Y U_Y^* = 1`,
`X ⊗_𝒜 Y = (U_X ⊗ U_Y) (X̲ ⊗ 𝒜 ⊗_𝒜 𝒜 ⊗ Y̲) (U_X ⊗ U_Y)^*`. -/
theorem balanceWith_pair_transport {r : (F.Tup sort → ℂ) → Matrix X X ℂ} {l : (F.Tup sort → ℂ) → Matrix Y Y ℂ}
    (hr : IsRightActionOf sort r) (hl : IsLeftActionOf sort l) (ιX : Matrix X Lx ℂ) (ιY : Matrix Y Ly ℂ)
    (hX : pairUR sort r ιX * (pairUR sort r ιX)ᴴ = 1) (hY : pairUL sort l ιY * (pairUL sort l ιY)ᴴ = 1) :
    balanceWith sort r l = pairK sort r l ιX ιY * pairMid (F := F) (Lx := Lx) (Ly := Ly) (sort := sort) *
      (pairK sort r l ιX ιY)ᴴ := by
  rw [pairMid, balanceWith, balanceWith, Matrix.mul_sum, Matrix.sum_mul, pairK]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, pairUR_intertwine hr, pairUL_intertwine hl,
    Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_one, Matrix.mul_one]

end Pair

section Isometry

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {X Y Lx Ly : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Lx] [DecidableEq Lx]
  [Fintype Ly] [DecidableEq Ly]

variable (sort) in
/-- **The insertion `V`**: `x ⊗ y ↦ ∑_c P_c x ⊗ m^*(e_c) ⊗ Q_c y`. -/
def pairV (Pc : F.Tup sort → Matrix Lx Lx ℂ) (Qc : F.Tup sort → Matrix Ly Ly ℂ) :
    Matrix ((Lx × F.Tup sort) × (F.Tup sort × Ly)) (Lx × Ly) ℂ :=
  Matrix.of fun p q => ∑ c, star (F.frameMul sort c (p.1.2, p.2.1)) * Pc c p.1.1 q.1 * Qc c p.2.2 q.2

variable (sort) in
/-- The term of `V` at `c`. -/
def pairVc (Pc : F.Tup sort → Matrix Lx Lx ℂ) (Qc : F.Tup sort → Matrix Ly Ly ℂ) (c : F.Tup sort) :
    Matrix ((Lx × F.Tup sort) × (F.Tup sort × Ly)) (Lx × Ly) ℂ :=
  Matrix.of fun p q => star (F.frameMul sort c (p.1.2, p.2.1)) * Pc c p.1.1 q.1 * Qc c p.2.2 q.2

theorem pairV_eq_sum (Pc : F.Tup sort → Matrix Lx Lx ℂ) (Qc : F.Tup sort → Matrix Ly Ly ℂ) :
    pairV sort Pc Qc = ∑ c, pairVc sort Pc Qc c := by
  ext p q
  simp [pairV, pairVc, Matrix.sum_apply]

variable (sort) in
/-- The projection `∑_a P_a ⊗ |e_a⟩⟨e_a|` on `X̲ ⊗ 𝒜`. -/
def pairPiX (PX : F.Tup sort → Matrix Lx Lx ℂ) : Matrix (Lx × F.Tup sort) (Lx × F.Tup sort) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then PX p.2 p.1 q.1 else 0

variable (sort) in
/-- The projection `∑_b |e_b⟩⟨e_b| ⊗ Q_b` on `𝒜 ⊗ Y̲`. -/
def pairPiY (QY : F.Tup sort → Matrix Ly Ly ℂ) : Matrix (F.Tup sort × Ly) (F.Tup sort × Ly) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then QY p.1 p.2 q.2 else 0

theorem pair_sum_comm {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℂ) :
    ∑ a, ∑ b, f a b = ∑ b, ∑ a, f a b := Finset.sum_comm

theorem pair_sum_two (A C : Matrix Lx Lx ℂ) (B D : Matrix Ly Ly ℂ) (k : ℂ) (x x' : Lx) (y y' : Ly) :
    ∑ x'', ∑ y'', A x x'' * B y y'' * (k * C x'' x' * D y'' y') = k * (A * C) x x' * (B * D) y y' := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {Pc PX : F.Tup sort → Matrix Lx Lx ℂ} {Qc QY : F.Tup sort → Matrix Ly Ly ℂ}

theorem pairPi_mul_apply {Z : Type} (M : Matrix ((Lx × F.Tup sort) × (F.Tup sort × Ly)) Z ℂ) (x : Lx)
    (a b : F.Tup sort) (y : Ly) (z : Z) :
    ((pairPiX sort PX ⊗ₖ pairPiY sort QY) * M) ((x, a), (b, y)) z =
      ∑ x'', ∑ y'', PX a x x'' * QY b y y'' * M ((x'', a), (b, y'')) z := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, pairPiX, pairPiY,
    Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`V` lands in the range of `Π_X ⊗ Π_Y`.** -/
theorem pairPi_mul_pairV (hPX : ∀ a, PX a * PX a = PX a) (hQY : ∀ b, QY b * QY b = QY b)
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → Pc c = PX a ∧ Qc c = QY b) :
    (pairPiX sort PX ⊗ₖ pairPiY sort QY) * pairV sort Pc Qc = pairV sort Pc Qc := by
  ext ⟨⟨x, a⟩, ⟨b, y⟩⟩ ⟨x', y'⟩
  rw [pairPi_mul_apply]
  simp only [pairV, Matrix.of_apply, Finset.mul_sum]
  set f : Lx → Ly → F.Tup sort → ℂ := fun x'' y'' c =>
    PX a x x'' * QY b y y'' * (star (F.frameMul sort c (a, b)) * Pc c x'' x' * Qc c y'' y') with hf
  have h1 : (∑ x'', ∑ y'', ∑ c, f x'' y'' c) = ∑ c, ∑ x'', ∑ y'', f x'' y'' c := by
    rw [Finset.sum_congr rfl fun x'' _ => Finset.sum_comm (f := fun y'' c => f x'' y'' c)]
    exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hf]
  simp only []
  rw [pair_sum_two]
  by_cases hm : F.frameMul sort c (a, b) = 0
  · simp [hm]
  · obtain ⟨h1, h2⟩ := hsupp c a b hm
    rw [h1, h2, hPX, hQY]

theorem mul_pairPi_apply {Z : Type} (M : Matrix Z ((Lx × F.Tup sort) × (F.Tup sort × Ly)) ℂ) (x : Lx)
    (a b : F.Tup sort) (y : Ly) (z : Z) :
    (M * (pairPiX sort PX ⊗ₖ pairPiY sort QY)) z ((x, a), (b, y)) =
      ∑ x'', ∑ y'', M z ((x'', a), (b, y'')) * PX a x'' x * QY b y'' y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, pairPiX, pairPiY,
    Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`V` is an isometry**, when the `P_c ⊗ Q_c` are orthogonal projections with the sum `1`. -/
theorem pairV_isometry (hPh : ∀ c, (Pc c)ᴴ = Pc c) (hQh : ∀ c, (Qc c)ᴴ = Qc c)
    (hPQ : ∀ c c', (Pc c * Pc c') ⊗ₖ (Qc c * Qc c') = if c = c' then Pc c ⊗ₖ Qc c else 0)
    (hsum : ∑ c, Pc c ⊗ₖ Qc c = 1) :
    (pairV sort Pc Qc)ᴴ * pairV sort Pc Qc = 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have hP' : ∀ c u v, star (Pc c u v) = Pc c v u := fun c u v => by
    rw [← Matrix.conjTranspose_apply, hPh]
  have hQ' : ∀ c u v, star (Qc c u v) = Qc c v u := fun c u v => by
    rw [← Matrix.conjTranspose_apply, hQh]
  have hsp := fun c c' => F.frame_special sort c c'
  have key : ∀ c c', (∑ x'', ∑ a, ∑ b, ∑ y'', F.frameMul sort c (a, b) * star (F.frameMul sort c' (a, b)) *
      (Pc c x x'' * Pc c' x'' x') * (Qc c y y'' * Qc c' y'' y')) =
      (if c = c' then 1 else 0) * ((Pc c * Pc c') ⊗ₖ (Qc c * Qc c')) (x, y) (x', y') := by
    intro c c'
    rw [← hsp c c', Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    simp only [pair_sum_comm (A := Lx)]
    conv_rhs => rw [pair_sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [pair_sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun y'' _ => ?_
    refine Finset.sum_congr rfl fun x'' _ => ?_
    ring
  have hall : ((pairV sort Pc Qc)ᴴ * pairV sort Pc Qc) (x, y) (x', y') =
      ∑ c, ∑ c', (∑ x'', ∑ a, ∑ b, ∑ y'', F.frameMul sort c (a, b) * star (F.frameMul sort c' (a, b)) *
        (Pc c x x'' * Pc c' x'' x') * (Qc c y y'' * Qc c' y'' y')) := by
    rw [pairV_eq_sum, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, pairVc, Matrix.of_apply,
      star_mul', star_star, hP', hQ']
    refine Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y'' _ => ?_
    ring
  rw [hall]
  simp only [key, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hPQ, ite_true]
  rw [← Matrix.sum_apply, hsum]

/-- **The range of `V`** is the product of the regular modules on the range of `Π_X ⊗ Π_Y`:
`V V^* = (X̲ ⊗ 𝒜 ⊗_𝒜 𝒜 ⊗ Y̲) (Π_X ⊗ Π_Y)`. -/
theorem pairV_range (hPh : ∀ c, (Pc c)ᴴ = Pc c) (hQh : ∀ c, (Qc c)ᴴ = Qc c)
    (hPQ : ∀ c c', (Pc c * Pc c') ⊗ₖ (Qc c * Qc c') = if c = c' then Pc c ⊗ₖ Qc c else 0)
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → Pc c = PX a ∧ Qc c = QY b) :
    pairV sort Pc Qc * (pairV sort Pc Qc)ᴴ =
      pairMid (F := F) (Lx := Lx) (Ly := Ly) (sort := sort) * (pairPiX sort PX ⊗ₖ pairPiY sort QY) := by
  ext ⟨⟨x, a⟩, ⟨b, y⟩⟩ ⟨⟨x', a'⟩, ⟨b', y'⟩⟩
  have hP' : ∀ c u v, star (Pc c u v) = Pc c v u := fun c u v => by
    rw [← Matrix.conjTranspose_apply, hPh]
  have hQ' : ∀ c u v, star (Qc c u v) = Qc c v u := fun c u v => by
    rw [← Matrix.conjTranspose_apply, hQh]
  have hL : (pairV sort Pc Qc * (pairV sort Pc Qc)ᴴ) ((x, a), (b, y)) ((x', a'), (b', y')) =
      ∑ c, star (F.frameMul sort c (a, b)) * F.frameMul sort c (a', b') * Pc c x x' * Qc c y y' := by
    rw [pairV_eq_sum, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_apply]
    have e : ∀ c', (pairVc sort Pc Qc c * (pairVc sort Pc Qc c')ᴴ) ((x, a), (b, y)) ((x', a'), (b', y')) =
        star (F.frameMul sort c (a, b)) * F.frameMul sort c' (a', b') *
          ((Pc c * Pc c') ⊗ₖ (Qc c * Qc c')) (x, y) (x', y') := by
      intro c'
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, pairVc, Matrix.of_apply,
        star_mul', star_star, hP', hQ', Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [pair_sum_comm]
      refine Finset.sum_congr rfl fun x'' _ => ?_
      refine Finset.sum_congr rfl fun y'' _ => ?_
      ring
    simp only [e, hPQ]
    rw [Finset.sum_eq_single c (fun c' _ hc => by rw [if_neg (Ne.symm hc)]; simp) (by simp)]
    rw [if_pos rfl, Matrix.kroneckerMap_apply]
    ring
  rw [hL, mul_pairPi_apply]
  simp only [pairMid_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hm : F.frameMul sort c (a', b') = 0
  · simp [hm]
  · obtain ⟨h1, h2⟩ := hsupp c a' b' hm
    rw [h1, h2]

variable (sort) in
/-- **The identification `J = (U_X ⊗ U_Y) V : X̲ ⊗ Y̲ → X ⊗_𝒜 Y`.** -/
def pairJ (r : (F.Tup sort → ℂ) → Matrix X X ℂ) (l : (F.Tup sort → ℂ) → Matrix Y Y ℂ) (ιX : Matrix X Lx ℂ)
    (ιY : Matrix Y Ly ℂ) (Pc : F.Tup sort → Matrix Lx Lx ℂ) (Qc : F.Tup sort → Matrix Ly Ly ℂ) :
    Matrix (X × Y) (Lx × Ly) ℂ :=
  pairK sort r l ιX ιY * pairV sort Pc Qc

variable {r : (F.Tup sort → ℂ) → Matrix X X ℂ} {l : (F.Tup sort → ℂ) → Matrix Y Y ℂ} {ιX : Matrix X Lx ℂ}
  {ιY : Matrix Y Ly ℂ}

theorem pairK_gram (hXX : (pairUR sort r ιX)ᴴ * pairUR sort r ιX = pairPiX sort PX)
    (hYY : (pairUL sort l ιY)ᴴ * pairUL sort l ιY = pairPiY sort QY) :
    (pairK sort r l ιX ιY)ᴴ * pairK sort r l ιX ιY = pairPiX sort PX ⊗ₖ pairPiY sort QY := by
  rw [pairK, conjTranspose_kronecker, ← mul_kronecker_mul, hXX, hYY]

theorem pairK_coiso (hX : pairUR sort r ιX * (pairUR sort r ιX)ᴴ = 1)
    (hY : pairUL sort l ιY * (pairUL sort l ιY)ᴴ = 1) :
    pairK sort r l ιX ιY * (pairK sort r l ιX ιY)ᴴ = 1 := by
  rw [pairK, conjTranspose_kronecker, ← mul_kronecker_mul, hX, hY, one_kronecker_one]

/-- **`J` is an isometry.** -/
theorem pairJ_isometry (hXX : (pairUR sort r ιX)ᴴ * pairUR sort r ιX = pairPiX sort PX)
    (hYY : (pairUL sort l ιY)ᴴ * pairUL sort l ιY = pairPiY sort QY)
    (hPX : ∀ a, PX a * PX a = PX a) (hQY : ∀ b, QY b * QY b = QY b)
    (hPh : ∀ c, (Pc c)ᴴ = Pc c) (hQh : ∀ c, (Qc c)ᴴ = Qc c)
    (hPQ : ∀ c c', (Pc c * Pc c') ⊗ₖ (Qc c * Qc c') = if c = c' then Pc c ⊗ₖ Qc c else 0)
    (hsum : ∑ c, Pc c ⊗ₖ Qc c = 1)
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → Pc c = PX a ∧ Qc c = QY b) :
    (pairJ sort r l ιX ιY Pc Qc)ᴴ * pairJ sort r l ιX ιY Pc Qc = 1 := by
  rw [pairJ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pairK sort r l ιX ιY)ᴴ, pairK_gram hXX hYY,
    pairPi_mul_pairV hPX hQY hsupp, pairV_isometry hPh hQh hPQ hsum]

/-- **The range of `J` is the product over `𝒜`**: `J J^* = X ⊗_𝒜 Y`. -/
theorem pairJ_range (hr : IsRightActionOf sort r) (hl : IsLeftActionOf sort l)
    (hX : pairUR sort r ιX * (pairUR sort r ιX)ᴴ = 1) (hY : pairUL sort l ιY * (pairUL sort l ιY)ᴴ = 1)
    (hXX : (pairUR sort r ιX)ᴴ * pairUR sort r ιX = pairPiX sort PX)
    (hYY : (pairUL sort l ιY)ᴴ * pairUL sort l ιY = pairPiY sort QY)
    (hPh : ∀ c, (Pc c)ᴴ = Pc c) (hQh : ∀ c, (Qc c)ᴴ = Qc c)
    (hPQ : ∀ c c', (Pc c * Pc c') ⊗ₖ (Qc c * Qc c') = if c = c' then Pc c ⊗ₖ Qc c else 0)
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → Pc c = PX a ∧ Qc c = QY b) :
    pairJ sort r l ιX ιY Pc Qc * (pairJ sort r l ιX ιY Pc Qc)ᴴ = balanceWith sort r l := by
  have hK : (pairPiX sort PX ⊗ₖ pairPiY sort QY) * (pairK sort r l ιX ιY)ᴴ = (pairK sort r l ιX ιY)ᴴ := by
    rw [← pairK_gram hXX hYY, Matrix.mul_assoc, pairK_coiso hX hY, Matrix.mul_one]
  rw [pairJ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pairV sort Pc Qc),
    pairV_range hPh hQh hPQ hsupp, Matrix.mul_assoc, hK, balanceWith_pair_transport hr hl ιX ιY hX hY,
    Matrix.mul_assoc]

end Isometry

end SymPlGH.Paper.Section15Steps
