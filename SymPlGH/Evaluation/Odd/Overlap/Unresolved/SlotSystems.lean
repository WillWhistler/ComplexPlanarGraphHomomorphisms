module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TensorUnits
public import SymPlGH.Algebra.Super.GoodField
public import SymPlGH.Algebra.Super.Classification

/-!
# Systems of matrix units of a graded-simple factor

Lemma 10.8,
Theorem 15.22 (a paired factor of matrix type keeps its spin space; a paired
factor of queer type `M_m ⊗_gr Cl_1` keeps the `m`-space and puts its odd generator aside).

A unitary `V : ℂ^N → ℂ^d ⊗ ℂ^K` gives the matrix units `V (E_{ab} ⊗ 1) V^*` (`unitsOf`), a valid
system when `V` is even and algebraic (`unitsOf_valid`). From the classification of graded-simple subalgebras, a
graded-simple factor with an algebraic spanning set is the span of such a system (matrix type),
or the span of the system and the system times an odd self-adjoint unitary commuting with it (queer
type) (`exists_factorSystem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open Algebra.Super (sgn IsHom)
open scoped BigOperators Kronecker

/-! ## Matrix units of `ℂ^d` with natural-number indices -/

/-- The matrix unit `E_{ab}` of `ℂ^d`, zero when `a` or `b` is out of range. -/
def unitE (d a b : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun u v => if u.val = a ∧ v.val = b then 1 else 0

/-- The matrix units multiply as matrix units. -/
theorem unitE_mul {d : ℕ} (a b c c' : ℕ) (hb : b < d) :
    unitE d a b * unitE d c c' = if b = c then unitE d a c' else 0 := by
  ext u v
  simp only [unitE, Matrix.mul_apply, of_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [ite_true]
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · by_cases h1 : (u : ℕ) = a <;> by_cases h2 : (v : ℕ) = c' <;> simp [h1, h2]
    · intro w _ hw
      have : (w : ℕ) ≠ b := fun h => hw (Fin.ext h)
      simp [this]
    · simp
  · simp only [hbc, ite_false, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : (w : ℕ) = b
    · have : (w : ℕ) ≠ c := fun h => hbc (h1 ▸ h)
      simp [this]
    · simp [h1]

/-- A matrix unit with an index out of range is zero. -/
theorem unitE_zero {d a b : ℕ} (h : d ≤ a ∨ d ≤ b) : unitE d a b = 0 := by
  ext u v
  simp only [unitE, of_apply, Matrix.zero_apply]
  have hu := u.isLt
  have hv := v.isLt
  split_ifs with h'
  · exfalso; omega
  · rfl

/-- The adjoint of a matrix unit is the transposed unit. -/
theorem unitE_conjTranspose (d a b : ℕ) : (unitE d a b)ᴴ = unitE d b a := by
  ext u v
  simp only [unitE, conjTranspose_apply, of_apply]
  by_cases h1 : (v : ℕ) = a <;> by_cases h2 : (u : ℕ) = b <;> simp [h1, h2]

/-- Expansion in matrix units. -/
theorem sum_unitE (d : ℕ) (Y : ℕ → ℕ → ℂ) :
    ∑ b ∈ Finset.range d, ∑ c ∈ Finset.range d, Y b c • unitE d b c =
      (Matrix.of fun u v : Fin d => Y u v) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, unitE, of_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (u : ℕ), Finset.sum_eq_single (v : ℕ)]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_range.mpr v.isLt) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.mpr u.isLt) h

/-- The diagonal matrix units sum to the identity. -/
theorem sum_unitE_diag (d : ℕ) : ∑ a ∈ Finset.range d, unitE d a a = 1 := by
  ext u v
  simp only [Matrix.sum_apply, unitE, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (u : ℕ)]
  · by_cases h : u = v
    · subst h; simp
    · have : (v : ℕ) ≠ u := fun e => h (Fin.ext e.symm)
      simp [h, this]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.mpr u.isLt) h

/-! ## Matrix units through a unitary -/

variable {N : Type} [Fintype N] [DecidableEq N] {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] in
/-- The Kronecker product with the identity distributes over finite sums. -/
theorem sum_kronecker_one {d : ℕ} (s : Finset ℕ) (f : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (∑ a ∈ s, f a) ⊗ₖ (1 : Matrix K K ℂ) = ∑ a ∈ s, f a ⊗ₖ (1 : Matrix K K ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_kronecker, ih]

/-- The matrix units `V (E_{ab} ⊗ 1) V^*`. -/
def unitsOf {d : ℕ} (V : Matrix N (Fin d × K) ℂ) (a b : ℕ) : Matrix N N ℂ :=
  V * (unitE d a b ⊗ₖ (1 : Matrix K K ℂ)) * Vᴴ

/-- The system of the matrix units of `V`, with parities `qd`. -/
def sysOf {d : ℕ} (V : Matrix N (Fin d × K) ℂ) (qd : ℕ → ZMod 2) : SlotSys N :=
  ⟨d, qd, unitsOf V⟩

omit [DecidableEq N] in
/-- Conjugation by an isometry is multiplicative. -/
theorem conj_mul_conj {d : ℕ} {V : Matrix N (Fin d × K) ℂ} (h_vv : Vᴴ * V = 1)
    (X Y : Matrix (Fin d × K) (Fin d × K) ℂ) : V * X * Vᴴ * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := by
  calc V * X * Vᴴ * (V * Y * Vᴴ) = V * X * (Vᴴ * V) * Y * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h_vv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A product of matrices with algebraic entries has algebraic entries. -/
theorem alg_entry_mul {X Y Z : Type} [Fintype Y] {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ}
    (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (hB : ∀ i j, IsAlgebraic ℚ (B i j)) (i : X) (j : Z) :
    IsAlgebraic ℚ ((A * B) i j) :=
  alg_sumT _ _ fun k _ => (hA i k).mul (hB k j)

/-- **The matrix units of an even algebraic unitary form a valid system.** -/
theorem unitsOf_valid {par : N → ZMod 2} {d : ℕ} (hd : 0 < d) {V : Matrix N (Fin d × K) ℂ}
    (h_vv : Vᴴ * V = 1) (hV : V * Vᴴ = 1) {qd : ℕ → ZMod 2} {pk : K → ZMod 2}
    (hpar : ∀ i x, V i x ≠ 0 → par i = qd x.1.val + pk x.2) (halg : ∀ i x, IsAlgebraic ℚ (V i x)) :
    (sysOf V qd).Valid par where
  pos := hd
  zero a b h := by
    change V * (unitE d a b ⊗ₖ (1 : Matrix K K ℂ)) * Vᴴ = 0
    rw [unitE_zero (d := d) h, zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  mul a b c c' hb := by
    change unitsOf V a b * unitsOf V c c' = if b = c then unitsOf V a c' else 0
    unfold unitsOf
    rw [conj_mul_conj h_vv, ← mul_kronecker_mul, Matrix.mul_one, unitE_mul (d := d) a b c c' hb]
    split_ifs
    · rfl
    · rw [zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  sum := by
    change ∑ a ∈ Finset.range d, unitsOf V a a = 1
    unfold unitsOf
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← sum_kronecker_one, sum_unitE_diag, one_kronecker_one,
      Matrix.mul_one, hV]
  herm a b := by
    change (unitsOf V a b)ᴴ = unitsOf V b a
    unfold unitsOf
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      unitE_conjTranspose, conjTranspose_one, Matrix.mul_assoc]
  hom a b := by
    intro i j h
    change (V * (unitE d a b ⊗ₖ (1 : Matrix K K ℂ)) * Vᴴ) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hy1 := left_ne_zero_of_mul hy
    have hy2 := right_ne_zero_of_mul hy
    rw [Matrix.mul_apply] at hy1
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy1
    have hx1 := left_ne_zero_of_mul hx
    have hx2 := right_ne_zero_of_mul hx
    rw [kronecker_apply, unitE, of_apply, Matrix.one_apply] at hx2
    have hxa : x.1.val = a := by by_contra c; simp [c] at hx2
    have hyb : y.1.val = b := by by_contra c; simp [c] at hx2
    have hxy : x.2 = y.2 := by by_contra c; simp [c] at hx2
    rw [conjTranspose_apply] at hy2
    have hj : V j y ≠ 0 := fun e => hy2 (by rw [e, star_zero])
    have e1 := hpar i x hx1
    have e2 := hpar j y hj
    change par i + par j = qd a + qd b
    rw [e1, e2, hxa, hyb, hxy]
    have := zmod2_add_self (pk y.2)
    linear_combination this
  alg a b i j := by
    change IsAlgebraic ℚ ((V * (unitE d a b ⊗ₖ (1 : Matrix K K ℂ)) * Vᴴ) i j)
    refine alg_entry_mul (alg_entry_mul halg ?_) ?_ i j
    · intro x y
      rw [kronecker_apply, unitE, of_apply, Matrix.one_apply]
      split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]
    · intro x y
      rw [conjTranspose_apply]
      exact Algebra.Super.GoodField.isAlgebraic_star (halg y x)

omit [Fintype N] [DecidableEq N] in
/-- Combinations of the matrix units. -/
theorem sum_unitsOf {d : ℕ} (V : Matrix N (Fin d × K) ℂ) (Y : ℕ → ℕ → ℂ) :
    ∑ b ∈ Finset.range d, ∑ c ∈ Finset.range d, Y b c • unitsOf V b c =
      V * ((Matrix.of fun u v : Fin d => Y u v) ⊗ₖ (1 : Matrix K K ℂ)) * Vᴴ := by
  rw [← sum_unitE d Y, sum_kronecker_one, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_kronecker_one, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold unitsOf
  rw [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

/-! ## Conjugation through a unitary -/

section Conj

variable {I : Type} [Fintype I]

/-- Conjugating a homogeneous matrix by a parity-preserving `V` gives a homogeneous matrix. -/
theorem conj_isHom {par : N → ZMod 2} {V : Matrix N I ℂ} {pI : I → ZMod 2}
    (hpar : ∀ i x, V i x ≠ 0 → par i = pI x) {X : Matrix I I ℂ} {p : ZMod 2}
    (hX : ∀ x y, X x y ≠ 0 → pI x + pI y = p) : IsHom par p (V * X * Vᴴ) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hy1 := left_ne_zero_of_mul hy
  have hy2 := right_ne_zero_of_mul hy
  rw [Matrix.mul_apply] at hy1
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy1
  rw [conjTranspose_apply] at hy2
  have hj : V j y ≠ 0 := fun e => hy2 (by rw [e, star_zero])
  rw [hpar i x (left_ne_zero_of_mul hx), hpar j y hj]
  exact hX x y (right_ne_zero_of_mul hx)

/-- Conjugating an algebraic matrix by an algebraic `V` gives an algebraic matrix. -/
theorem conj_alg {V : Matrix N I ℂ} (halg : ∀ i x, IsAlgebraic ℚ (V i x)) {X : Matrix I I ℂ}
    (hX : ∀ x y, IsAlgebraic ℚ (X x y)) (i j : N) : IsAlgebraic ℚ ((V * X * Vᴴ) i j) :=
  alg_entry_mul (alg_entry_mul halg hX) (fun x y => by
    rw [conjTranspose_apply]; exact Algebra.Super.GoodField.isAlgebraic_star (halg y x)) i j

variable {J : Type} [Fintype J]

/-- Reindexing the columns of `W` reindexes its Gram. -/
theorem sub_conjTranspose_mul (W : Matrix N I ℂ) (e : I ≃ J) :
    (W.submatrix id e.symm)ᴴ * W.submatrix id e.symm = (Wᴴ * W).submatrix e.symm e.symm := by
  ext u v; simp [Matrix.mul_apply, conjTranspose_apply]

/-- Reindexing the columns of `W` keeps its range projection. -/
theorem sub_mul_conjTranspose (W : Matrix N I ℂ) (e : I ≃ J) :
    W.submatrix id e.symm * (W.submatrix id e.symm)ᴴ = W * Wᴴ := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- Conjugating by `W` with reindexed columns is conjugating the reindexed matrix by `W`. -/
theorem conj_sub (W : Matrix N I ℂ) (e : I ≃ J) (X : Matrix J J ℂ) :
    W.submatrix id e.symm * X * (W.submatrix id e.symm)ᴴ = W * X.submatrix e e * Wᴴ := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
  refine Fintype.sum_equiv e.symm _ _ (fun v => ?_)
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv e.symm _ _ (fun u => by simp)

/-- Conjugating back by a coisometry returns the matrix. -/
theorem conj_conj {W : Matrix N I ℂ} (hW : W * Wᴴ = 1) (x : Matrix N N ℂ) :
    W * (Wᴴ * x * W) * Wᴴ = x := by
  calc W * (Wᴴ * x * W) * Wᴴ = (W * Wᴴ) * x * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = x := by rw [hW, Matrix.one_mul, Matrix.mul_one]

end Conj

/-! ## The system of a graded-simple factor -/

/-- The combination `∑_{b, c < d} Y_{bc} e_{bc}` of a system. -/
def sysCombo (s : SlotSys N) (Y : ℕ → ℕ → ℂ) : Matrix N N ℂ :=
  ∑ b ∈ Finset.range s.d, ∑ c ∈ Finset.range s.d, Y b c • s.e b c

/-- Every matrix unit of a valid slot system is a combination of the system. -/
theorem sysCombo_unit {par : N → ZMod 2} {s : SlotSys N} (hs : s.Valid par) (a b : ℕ) :
    ∃ Y, s.e a b = sysCombo s Y := by
  by_cases h : a < s.d ∧ b < s.d
  · refine ⟨fun b' c' => if b' = a ∧ c' = b then 1 else 0, ?_⟩
    unfold sysCombo
    simp only [ite_smul, one_smul, zero_smul, ite_and]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact absurd (Finset.mem_range.mpr h.2) hb
    · intro c _ hc; simp [hc]
    · intro ha; exact absurd (Finset.mem_range.mpr h.1) ha
  · refine ⟨fun _ _ => 0, ?_⟩
    rw [hs.zero a b (by omega)]
    simp [sysCombo]

/-- **The matrix-unit system of a graded-simple factor**: a valid system spanning the factor
(matrix type), or a valid even system with an odd self-adjoint unitary commuting with it, the
factor being spanned by `y + y' c` (queer type). -/
structure FactorSystem {par : N → ZMod 2} (A : Algebra.Super.GradedStarSub par) where
  sys : SlotSys N
  queer : Bool
  odd : Matrix N N ℂ
  valid : sys.Valid par
  span_matrix : queer = false → (A.carrier : Set (Matrix N N ℂ)) = Set.range (sysCombo sys)
  even : queer = true → ∀ a, sys.q a = 0
  odd_hom : queer = true → IsHom par 1 odd
  odd_sq : queer = true → odd * odd = 1
  odd_herm : queer = true → oddᴴ = odd
  odd_comm : queer = true → ∀ a b, odd * sys.e a b = sys.e a b * odd
  odd_alg : ∀ i j, IsAlgebraic ℚ (odd i j)
  span_queer : queer = true →
    (A.carrier : Set (Matrix N N ℂ)) = {x | ∃ Y Z, x = sysCombo sys Y + sysCombo sys Z * odd}

/-- The matrix units of a factor system lie in the factor. -/
theorem FactorSystem.mem {par : N → ZMod 2} {A : Algebra.Super.GradedStarSub par}
    (F : FactorSystem A) (a b : ℕ) : F.sys.e a b ∈ A.carrier := by
  obtain ⟨Y, hY⟩ := sysCombo_unit F.valid a b
  cases hq : F.queer
  · have := F.span_matrix hq
    have h : F.sys.e a b ∈ (A.carrier : Set (Matrix N N ℂ)) := by rw [this, hY]; exact ⟨Y, rfl⟩
    exact h
  · have := F.span_queer hq
    have h : F.sys.e a b ∈ (A.carrier : Set (Matrix N N ℂ)) := by
      rw [this, hY]; exact ⟨Y, fun _ _ => 0, by simp [sysCombo]⟩
    exact h

/-- A coisometry `V : Matrix N I ℂ` (with `V * Vᴴ = 1`) into a nonempty space `N` has a nonempty
    column index type `I`. -/
theorem pos_of_unitary [Nonempty N] {I : Type} [Fintype I] {V : Matrix N I ℂ} (hV : V * Vᴴ = 1) :
    Nonempty I := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨i⟩ := ‹Nonempty N›
  have h1 := congrFun (congrFun hV i) i
  rw [Matrix.mul_apply, one_apply_eq, Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- The parity of the split index of `Fin (p + q)`. -/
theorem elim_finSumFinEquiv_symm (p q : ℕ) (u : Fin (p + q)) :
    Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) (finSumFinEquiv.symm u) =
      if u.val < p then 0 else 1 := by
  induction u using Fin.addCases with
  | left i => simp [i.isLt]
  | right j => simp

/-- The matrix type. -/
theorem factorSystem_matrix [Nonempty N] {par : N → ZMod 2} (A : Algebra.Super.GradedStarSub par)
    (p q m : ℕ) (parM : Fin m → ZMod 2) (W : Matrix N ((Fin p ⊕ Fin q) × Fin m) ℂ)
    (hWW : Wᴴ * W = 1) (hW : W * Wᴴ = 1)
    (hpar : ∀ i j, W i j ≠ 0 → par i = Sum.elim (fun _ => 0) (fun _ => 1) j.1 + parM j.2)
    (himg : (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix N N ℂ)) =
      Algebra.Super.matrixModel p q m)
    (halg : ∀ i j, IsAlgebraic ℚ (W i j)) : Nonempty (FactorSystem A) := by
  classical
  let e : (Fin p ⊕ Fin q) × Fin m ≃ Fin (p + q) × Fin m :=
    Equiv.prodCongr finSumFinEquiv (Equiv.refl _)
  let V : Matrix N (Fin (p + q) × Fin m) ℂ := W.submatrix id e.symm
  let qd : ℕ → ZMod 2 := fun a => if a < p then 0 else 1
  have h_vv : Vᴴ * V = 1 := by
    simp only [V]; rw [sub_conjTranspose_mul, hWW, submatrix_one_equiv]
  have hV : V * Vᴴ = 1 := by simp only [V]; rw [sub_mul_conjTranspose, hW]
  have hparV : ∀ i (x : Fin (p + q) × Fin m), V i x ≠ 0 → par i = qd x.1.val + parM x.2 := by
    intro i x h
    have := hpar i (e.symm x) h
    rw [this]
    simp only [e, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm,
      Equiv.refl_apply, elim_finSumFinEquiv_symm, qd]
  have hd : 0 < p + q := by
    obtain ⟨x⟩ := pos_of_unitary hV
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  have hcombo : ∀ Y : ℕ → ℕ → ℂ, sysCombo (sysOf V qd) Y =
      W * ((Matrix.of fun u v : Fin p ⊕ Fin q => Y (finSumFinEquiv u) (finSumFinEquiv v)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * Wᴴ := by
    intro Y
    change ∑ b ∈ Finset.range (p + q), ∑ c ∈ Finset.range (p + q), Y b c • unitsOf V b c = _
    rw [sum_unitsOf, conj_sub]
    congr 2
  refine ⟨⟨sysOf V qd, false, 0, unitsOf_valid hd h_vv hV hparV (fun i x => halg _ _), ?_,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ _ => by simpa using isAlgebraic_zero, fun h => absurd h (by decide)⟩⟩
  intro _
  ext x
  constructor
  · intro hx
    have hm : Wᴴ * x * W ∈ Algebra.Super.matrixModel p q m := by rw [← himg]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hm
    refine ⟨fun b c => if h : b < p + q ∧ c < p + q then
      y (finSumFinEquiv.symm ⟨b, h.1⟩) (finSumFinEquiv.symm ⟨c, h.2⟩) else 0, ?_⟩
    rw [hcombo, ← conj_conj hW x, hy]
    congr 3
    ext u v
    simp
  · rintro ⟨Y, rfl⟩
    have hm : (Matrix.of fun u v : Fin p ⊕ Fin q => Y (finSumFinEquiv u) (finSumFinEquiv v)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ) ∈ Algebra.Super.matrixModel p q m := ⟨_, rfl⟩
    rw [← himg] at hm
    obtain ⟨x, hx, hx'⟩ := hm
    have : sysCombo (sysOf V qd) Y = x := by
      rw [hcombo, ← hx', conj_conj hW]
    rw [this]; exact hx

/-- The Pauli matrix `σ_x`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ_x` squares to the identity. -/
theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli matrix `σ_x` is self-adjoint. -/
theorem sigmaX_conjTranspose : sigmaXᴴ = sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX]

/-- The entries of `σ_x` are algebraic. -/
theorem sigmaX_alg (i j : Fin 2) : IsAlgebraic ℚ (sigmaX i j) := by
  fin_cases i <;> fin_cases j <;> simp [sigmaX, isAlgebraic_one, isAlgebraic_zero]

/-- The nonzero entries of `σ_x` join indices of opposite parity. -/
theorem sigmaX_ne (i j : Fin 2) (h : sigmaX i j ≠ 0) : ((i : ℕ) : ZMod 2) + ((j : ℕ) : ZMod 2) = 1 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaX] at h ⊢

/-- The entries of the identity matrix are algebraic. -/
theorem alg_one_apply {X : Type} [DecidableEq X] (i j : X) :
    IsAlgebraic ℚ ((1 : Matrix X X ℂ) i j) := by
  rw [Matrix.one_apply]; split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- The queer type. -/
theorem factorSystem_queer [Nonempty N] {par : N → ZMod 2} (A : Algebra.Super.GradedStarSub par)
    (k m : ℕ) (parM : Fin m → ZMod 2) (W : Matrix N ((Fin k × Fin 2) × Fin m) ℂ)
    (hWW : Wᴴ * W = 1) (hW : W * Wᴴ = 1)
    (hpar : ∀ i j, W i j ≠ 0 → par i = ((j.1.2 : ℕ) : ZMod 2) + parM j.2)
    (himg : (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix N N ℂ)) =
      Algebra.Super.queerModel k m)
    (halg : ∀ i j, IsAlgebraic ℚ (W i j)) : Nonempty (FactorSystem A) := by
  classical
  let e : (Fin k × Fin 2) × Fin m ≃ Fin k × (Fin 2 × Fin m) := Equiv.prodAssoc _ _ _
  let V : Matrix N (Fin k × (Fin 2 × Fin m)) ℂ := W.submatrix id e.symm
  let pk : Fin 2 × Fin m → ZMod 2 := fun κ => ((κ.1 : ℕ) : ZMod 2) + parM κ.2
  let Sg : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ := sigmaX ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let c : Matrix N N ℂ := V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ
  have h_vv : Vᴴ * V = 1 := by
    simp only [V]; rw [sub_conjTranspose_mul, hWW, submatrix_one_equiv]
  have hV : V * Vᴴ = 1 := by simp only [V]; rw [sub_mul_conjTranspose, hW]
  have hparV : ∀ i (x : Fin k × (Fin 2 × Fin m)), V i x ≠ 0 →
      par i = (fun _ => (0 : ZMod 2)) x.1.val + pk x.2 := by
    intro i x h
    rw [hpar i (e.symm x) h]
    simp [e, pk]
  have hd : 0 < k := by
    obtain ⟨x⟩ := pos_of_unitary hV
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  have hSg : Sg * Sg = 1 := by
    simp only [Sg]; rw [← mul_kronecker_mul, sigmaX_mul_self, Matrix.mul_one, one_kronecker_one]
  have hcombo : ∀ Y Z : ℕ → ℕ → ℂ, sysCombo (sysOf V fun _ => 0) Y + sysCombo (sysOf V fun _ => 0) Z * c =
      W * (((Matrix.of fun u v : Fin k => Y u v) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Matrix.of fun u v : Fin k => Z u v) ⊗ₖ sigmaX) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wᴴ := by
    intro Y Z
    change ∑ b ∈ Finset.range k, ∑ c ∈ Finset.range k, Y b c • unitsOf V b c +
      (∑ b ∈ Finset.range k, ∑ c ∈ Finset.range k, Z b c • unitsOf V b c) * c = _
    rw [sum_unitsOf, sum_unitsOf, conj_mul_conj h_vv, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.add_mul, ← Matrix.mul_add, conj_sub]
    congr 2
    ext ⟨⟨u, s⟩, κ⟩ ⟨⟨v, s'⟩, κ'⟩
    simp only [e, Sg, submatrix_apply, Equiv.prodAssoc_apply, Matrix.add_apply, kronecker_apply,
      Matrix.one_apply]
    by_cases hs : s = s' <;> by_cases hκ : κ = κ' <;> simp [hs, hκ]
  have hset : (A.carrier : Set (Matrix N N ℂ)) =
      {x | ∃ Y Z, x = sysCombo (sysOf V fun _ => 0) Y + sysCombo (sysOf V fun _ => 0) Z * c} := by
    ext x
    constructor
    · intro hx
      have hm : Wᴴ * x * W ∈ Algebra.Super.queerModel k m := by rw [← himg]; exact ⟨x, hx, rfl⟩
      obtain ⟨y, z, hyz⟩ := hm
      refine ⟨fun b c => if h : b < k ∧ c < k then y ⟨b, h.1⟩ ⟨c, h.2⟩ else 0,
        fun b c => if h : b < k ∧ c < k then z ⟨b, h.1⟩ ⟨c, h.2⟩ else 0, ?_⟩
      rw [hcombo, ← conj_conj hW x, hyz]
      congr 4 <;> ext u v <;> simp [sigmaX]
    · rintro ⟨Y, Z, rfl⟩
      have hm : ((Matrix.of fun u v : Fin k => Y u v) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Matrix.of fun u v : Fin k => Z u v) ⊗ₖ sigmaX) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) ∈
          Algebra.Super.queerModel k m := ⟨_, _, rfl⟩
      rw [← himg] at hm
      obtain ⟨x, hx, hx'⟩ := hm
      have : sysCombo (sysOf V fun _ => 0) Y + sysCombo (sysOf V fun _ => 0) Z * c = x := by
        rw [hcombo, ← hx', conj_conj hW]
      rw [this]; exact hx
  refine ⟨⟨sysOf V fun _ => 0, true, c, unitsOf_valid hd h_vv hV hparV (fun i x => halg _ _),
    fun h => absurd h (by decide), fun _ _ => rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ a b => ?_, ?_, fun _ => hset⟩⟩
  · refine conj_isHom (pI := fun x => (fun _ => (0 : ZMod 2)) x.1.val + pk x.2) hparV ?_
    intro x y h
    simp only [Sg, kroneckerMap_apply, Matrix.one_apply] at h
    have h1 : x.1 = y.1 := by by_contra hn; simp [hn] at h
    have h2 : x.2.2 = y.2.2 := by by_contra hn; simp [hn] at h
    have h3 : sigmaX x.2.1 y.2.1 ≠ 0 := by intro hn; simp [hn] at h
    have := sigmaX_ne _ _ h3
    simp only [pk, zero_add]
    rw [h2]
    linear_combination this + zmod2_add_self (parM y.2.2)
  · change V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ * (V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ) = 1
    rw [conj_mul_conj h_vv, ← mul_kronecker_mul, Matrix.mul_one, hSg, one_kronecker_one,
      Matrix.mul_one, hV]
  · change (V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ)ᴴ = V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, Matrix.mul_assoc]
    simp only [Sg]
    rw [conjTranspose_kronecker, sigmaX_conjTranspose, conjTranspose_one]
  · change V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ * unitsOf V a b =
      unitsOf V a b * (V * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Sg) * Vᴴ)
    unfold unitsOf
    rw [conj_mul_conj h_vv, conj_mul_conj h_vv, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · intro i j
    refine conj_alg (fun i x => halg _ _) (fun x y => ?_) i j
    simp only [Sg, kroneckerMap_apply]
    exact (alg_one_apply _ _).mul ((sigmaX_alg _ _).mul (alg_one_apply _ _))

/-- **Every graded-simple factor with an algebraic spanning set has a matrix-unit system**
(the classification of graded-simple subalgebras with its algebraic clause). -/
theorem exists_factorSystem [Nonempty N] {par : N → ZMod 2} (A : Algebra.Super.GradedStarSub par)
    (hA : Algebra.Super.GradedSimple A)
    (hspan : ∃ s : Finset (Matrix N N ℂ),
      Submodule.span ℂ (s : Set (Matrix N N ℂ)) = Subalgebra.toSubmodule A.carrier ∧
        ∀ x ∈ s, ∀ i j, IsAlgebraic ℚ (x i j)) : Nonempty (FactorSystem A) := by
  rcases Algebra.Super.gradedClassification_algebraic par A hA hspan with
    ⟨p, q, m, parM, W, h1, h2, h3, h4, h5⟩ | ⟨k, m, parM, W, h1, h2, h3, h4, h5⟩
  · exact factorSystem_matrix A p q m parM W h1 h2 h3 h4 h5
  · exact factorSystem_queer A k m parM W h1 h2 h3 h4 h5

end Structure

end SymPlGH.Evaluation.Odd.Overlap
