module

public import SymPlGH.Paper.Section14StepsFiveWire
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The range of the squares (Lemma 14.15, the matrix form): square classes and the spaces `W`, `W_L`

Let `C` be a complex Hadamard matrix, its rows the left colours and its columns the right colours
(both indexed by `ι`), with square classes as in Lemma 14.12 (`SquareClasses`): maps `clL`, `clR` onto
a set `Cl` of classes with all fibres of size `t`, unit factors `α x`, `β y` and a complex Hadamard
class matrix `K` with `C(x, y)^2 = α_x β_y K(clL x, clR y)`.

* `eW J = e^{(-1)}_J = t^{-1/2} ∑_{y ∈ J} β_y^{-1} e_y` (the columns of `eW`), spanning the range of
  the squares `W`; `eWL I = e^{(1)}_I = t^{-1/2} ∑_{x ∈ I} α_x e_x`, spanning `W_L`; `eD J = e_J`,
  spanning the wire `D` of the square classes. Each family is orthonormal (`eW_iso`, `eWL_iso`,
  `eD_iso`).
* (14.squarerange): `(C^{∘2})^* C^{∘2} = n t ∑_J e^{(-1)}_J e^{(-1)*}_J` (`gram_right`),
  `C^{∘2} (C^{∘2})^* = n t ∑_I e^{(1)}_I e^{(1)*}_I` (`gram_left`); so `S = C^{∘2}/√(nt)` has
  `S^* S` the projection onto `W` and `S S^*` the projection onto `W_L` (`sq_adj_sq`, `sq_sq_adj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSquareRange

open Matrix SymPlGH.Paper.StepsRuns
open scoped BigOperators ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The square classes** of a matrix `C` (Lemma 14.12): maps from the left and the right colours
onto `Cl` with all fibres of one size `t`, unit factors `α`, `β` and a complex Hadamard class
matrix `K` with `C(x, y)^2 = α_x β_y K(clL x, clR y)`. -/
structure SquareClasses (C : Matrix ι ι ℂ) (Cl : Type) [Fintype Cl] [DecidableEq Cl] where
  clL : ι → Cl
  clR : ι → Cl
  t : ℕ
  α : ι → ℂ
  β : ι → ℂ
  K : Matrix Cl Cl ℂ
  t_pos : 0 < t
  fibL : ∀ I, (Finset.univ.filter fun x => clL x = I).card = t
  fibR : ∀ J, (Finset.univ.filter fun y => clR y = J).card = t
  α_unit : ∀ x, star (α x) * α x = 1
  β_unit : ∀ y, star (β y) * β y = 1
  hadK : K.IsHadamard
  sq : ∀ x y, C x y ^ 2 = α x * β y * K (clL x) (clR y)

local notation "nn" => (Fintype.card ι : ℂ)

namespace SquareClasses

variable {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

/-- `√t`, as a complex number. -/
def st : ℂ := (Real.sqrt Q.t : ℂ)

theorem st_sq : Q.st ^ 2 = Q.t := by
  unfold st
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem st_ne_zero : Q.st ≠ 0 := by
  intro h
  have := Q.st_sq
  rw [h] at this
  have : (Q.t : ℂ) = 0 := by rw [← this]; ring
  exact Q.t_pos.ne' (by exact_mod_cast this)

theorem star_st : star Q.st = Q.st := by
  unfold st
  exact Complex.conj_ofReal _

/-- A sum over the colours of a function of the left class is `t` times the sum over the classes. -/
theorem sum_clL {M : Type} [AddCommMonoid M] [Module ℂ M] (f : Cl → M) :
    ∑ x, f (Q.clL x) = (Q.t : ℂ) • ∑ I, f I := by
  rw [← Finset.sum_fiberwise Finset.univ Q.clL]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, Q.fibL]
  rw [Nat.cast_smul_eq_nsmul]

theorem sum_clR {M : Type} [AddCommMonoid M] [Module ℂ M] (f : Cl → M) :
    ∑ y, f (Q.clR y) = (Q.t : ℂ) • ∑ J, f J := by
  rw [← Finset.sum_fiberwise Finset.univ Q.clR]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const, Q.fibR]
  rw [Nat.cast_smul_eq_nsmul]

/-- `n = |Cl| t`. -/
theorem card_eq : nn = (Fintype.card Cl : ℂ) * Q.t := by
  have h := Q.sum_clL (M := ℂ) (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul] at h
  rw [h, mul_comm]

/-- The vectors `e^{(-1)}_J`, the columns of `eW`. -/
def eW : Matrix ι Cl ℂ := Matrix.of fun y J => if Q.clR y = J then Q.st⁻¹ * star (Q.β y) else 0

/-- The vectors `e^{(1)}_I`, the columns of `eWL`. -/
def eWL : Matrix ι Cl ℂ := Matrix.of fun x I => if Q.clL x = I then Q.st⁻¹ * Q.α x else 0

/-- The vectors `e_J = e^{(0)}_J`, the columns of `eD`. -/
def eD : Matrix ι Cl ℂ := Matrix.of fun y J => if Q.clR y = J then Q.st⁻¹ else 0

theorem iso_core (cl : ι → Cl) (fib : ∀ J, (Finset.univ.filter fun y => cl y = J).card = Q.t)
    (γ : ι → ℂ) (unit : ∀ y, star (γ y) * γ y = 1) :
    (Matrix.of fun y J => if cl y = J then Q.st⁻¹ * γ y else (0 : ℂ) : Matrix ι Cl ℂ)ᴴ *
      (Matrix.of fun y J => if cl y = J then Q.st⁻¹ * γ y else (0 : ℂ) : Matrix ι Cl ℂ) = 1 := by
  ext J J'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
  have e : ∀ y, star (if cl y = J then Q.st⁻¹ * γ y else 0) * (if cl y = J' then Q.st⁻¹ * γ y else 0) =
      if cl y = J ∧ J = J' then Q.st⁻¹ * Q.st⁻¹ else 0 := by
    intro y
    by_cases h1 : cl y = J <;> by_cases h2 : cl y = J'
    · subst h1
      have : J' = cl y := h2.symm
      subst this
      simp only [ite_true, and_self, star_mul', star_inv₀, Q.star_st]
      linear_combination (Q.st⁻¹ * Q.st⁻¹) * unit y
    · simp [h1, h2, show ¬ J = J' from fun h => h2 (h1.trans h)]
    · simp [h1]
    · simp [h1]
  simp_rw [e]
  by_cases hJ : J = J'
  · subst hJ
    simp only [and_true, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, fib, nsmul_eq_mul]
    have := Q.st_sq
    field_simp [Q.st_ne_zero]
    rw [this]
  · simp [hJ]

theorem eW_iso : Q.eWᴴ * Q.eW = 1 :=
  Q.iso_core Q.clR Q.fibR (fun y => star (Q.β y)) fun y => by rw [star_star, mul_comm]; exact Q.β_unit y

theorem eWL_iso : Q.eWLᴴ * Q.eWL = 1 := Q.iso_core Q.clL Q.fibL Q.α Q.α_unit

theorem eD_iso : Q.eDᴴ * Q.eD = 1 := by
  have h := Q.iso_core Q.clR Q.fibR (fun _ => 1) fun _ => by simp
  simp only [mul_one] at h
  exact h

theorem pw_two (x y : ι) : pw C 2 x y = Q.α x * Q.β y * Q.K (Q.clL x) (Q.clR y) := by
  rw [pw_apply, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Q.sq]

theorem K_col (J J' : Cl) : ∑ I, star (Q.K I J) * Q.K I J' = if J = J' then (Fintype.card Cl : ℂ) else 0 := by
  have h := congrFun (congrFun Q.hadK.conjTranspose_mul J) J'
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

theorem K_row (I I' : Cl) : ∑ J, Q.K I J * star (Q.K I' J) = if I = I' then (Fintype.card Cl : ℂ) else 0 := by
  have h := congrFun (congrFun Q.hadK.mul_conjTranspose I) I'
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

/-- **(14.squarerange), the right side**: `(C^{∘2})^* C^{∘2} = n t ∑_J e^{(-1)}_J e^{(-1)*}_J`. -/
theorem gram_right : (pw C 2)ᴴ * pw C 2 = (nn * Q.t) • (Q.eW * Q.eWᴴ) := by
  ext y yh
  simp only [Matrix.mul_apply, conjTranspose_apply, Q.pw_two, Matrix.smul_apply, smul_eq_mul, eW, Matrix.of_apply]
  have e : ∀ x, star (Q.α x * Q.β y * Q.K (Q.clL x) (Q.clR y)) * (Q.α x * Q.β yh * Q.K (Q.clL x) (Q.clR yh)) =
      (star (Q.β y) * Q.β yh) * (star (Q.K (Q.clL x) (Q.clR y)) * Q.K (Q.clL x) (Q.clR yh)) := by
    intro x
    simp only [star_mul']
    linear_combination (star (Q.β y) * Q.β yh * star (Q.K (Q.clL x) (Q.clR y)) * Q.K (Q.clL x) (Q.clR yh)) *
      Q.α_unit x
  simp_rw [e]
  rw [← Finset.mul_sum, Q.sum_clL (fun I => star (Q.K I (Q.clR y)) * Q.K I (Q.clR yh)), Q.K_col, Q.card_eq]
  have r : ∀ J, (if Q.clR y = J then Q.st⁻¹ * star (Q.β y) else 0) *
      star (if Q.clR yh = J then Q.st⁻¹ * star (Q.β yh) else 0) =
      if J = Q.clR y then (if Q.clR y = Q.clR yh then Q.st⁻¹ * Q.st⁻¹ * (star (Q.β y) * Q.β yh) else 0) else 0 := by
    intro J
    by_cases h1 : Q.clR y = J
    · subst h1
      by_cases h2 : Q.clR yh = Q.clR y
      · simp only [h2, ite_true, star_mul', star_inv₀, Q.star_st, star_star]
        ring
      · simp [h2, Ne.symm h2]
    · have h3 : J ≠ Q.clR y := fun h => h1 h.symm
      simp [h1, h3]
  simp_rw [r]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hst := Q.st_sq
  by_cases hc : Q.clR y = Q.clR yh
  · simp only [hc, ite_true, smul_eq_mul]
    field_simp [Q.st_ne_zero]
    rw [hst]; ring
  · simp [hc]

/-- **(14.squarerange), the left side**: `C^{∘2} (C^{∘2})^* = n t ∑_I e^{(1)}_I e^{(1)*}_I`. -/
theorem gram_left : pw C 2 * (pw C 2)ᴴ = (nn * Q.t) • (Q.eWL * Q.eWLᴴ) := by
  ext x z
  simp only [Matrix.mul_apply, conjTranspose_apply, Q.pw_two, Matrix.smul_apply, smul_eq_mul, eWL, Matrix.of_apply]
  have e : ∀ y, (Q.α x * Q.β y * Q.K (Q.clL x) (Q.clR y)) * star (Q.α z * Q.β y * Q.K (Q.clL z) (Q.clR y)) =
      (Q.α x * star (Q.α z)) * (Q.K (Q.clL x) (Q.clR y) * star (Q.K (Q.clL z) (Q.clR y))) := by
    intro y
    simp only [star_mul']
    linear_combination (Q.α x * star (Q.α z) * Q.K (Q.clL x) (Q.clR y) * star (Q.K (Q.clL z) (Q.clR y))) *
      Q.β_unit y
  simp_rw [e]
  rw [← Finset.mul_sum, Q.sum_clR (fun J => Q.K (Q.clL x) J * star (Q.K (Q.clL z) J)), Q.K_row, Q.card_eq]
  have r : ∀ I, (if Q.clL x = I then Q.st⁻¹ * Q.α x else 0) *
      star (if Q.clL z = I then Q.st⁻¹ * Q.α z else 0) =
      if I = Q.clL x then (if Q.clL x = Q.clL z then Q.st⁻¹ * Q.st⁻¹ * (Q.α x * star (Q.α z)) else 0) else 0 := by
    intro I
    by_cases h1 : Q.clL x = I
    · subst h1
      by_cases h2 : Q.clL z = Q.clL x
      · simp only [h2, ite_true, star_mul', star_inv₀, Q.star_st]
        ring
      · simp [h2, Ne.symm h2]
    · have h3 : I ≠ Q.clL x := fun h => h1 h.symm
      simp [h1, h3]
  simp_rw [r]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hst := Q.st_sq
  by_cases hc : Q.clL x = Q.clL z
  · simp only [hc, ite_true, smul_eq_mul]
    field_simp [Q.st_ne_zero]
    rw [hst]; ring
  · simp [hc]

/-- `√n`, as a complex number. -/
def sn : ℂ := (Real.sqrt (Fintype.card ι) : ℂ)

omit [DecidableEq Cl] in
theorem sn_sq' : (sn (ι := ι)) ^ 2 = nn := by
  unfold sn
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem sn_ne_zero' [Nonempty ι] : (sn (ι := ι)) ≠ 0 := by
  intro h
  have := sn_sq' (ι := ι)
  rw [h] at this
  have h0 : nn = 0 := by rw [← this]; ring
  exact Fintype.card_ne_zero (by exact_mod_cast h0)

theorem star_sn : star (sn (ι := ι)) = sn (ι := ι) := Complex.conj_ofReal _

/-- **The normalised square** `S = C^{∘2}/√(nt)`. -/
def S : Matrix ι ι ℂ := (sn (ι := ι) * Q.st)⁻¹ • pw C 2

/-- `S^* S` is the projection onto `W`. -/
theorem sq_adj_sq [Nonempty ι] : Q.Sᴴ * Q.S = Q.eW * Q.eWᴴ := by
  unfold S
  rw [conjTranspose_smul, smul_mul_smul_comm, Q.gram_right, smul_smul]
  have h1 := sn_sq' (ι := ι)
  have h2 := Q.st_sq
  have hn := sn_ne_zero' (ι := ι)
  have ht := Q.st_ne_zero
  have : star (sn (ι := ι) * Q.st)⁻¹ * (sn (ι := ι) * Q.st)⁻¹ * (nn * Q.t) = 1 := by
    rw [star_inv₀, star_mul', star_sn (ι := ι), Q.star_st, ← h1, ← h2]
    field_simp
  rw [this, one_smul]

/-- `S S^*` is the projection onto `W_L`. -/
theorem sq_sq_adj [Nonempty ι] : Q.S * Q.Sᴴ = Q.eWL * Q.eWLᴴ := by
  unfold S
  rw [conjTranspose_smul, smul_mul_smul_comm, Q.gram_left, smul_smul]
  have h1 := sn_sq' (ι := ι)
  have h2 := Q.st_sq
  have hn := sn_ne_zero' (ι := ι)
  have ht := Q.st_ne_zero
  have : (sn (ι := ι) * Q.st)⁻¹ * star (sn (ι := ι) * Q.st)⁻¹ * (nn * Q.t) = 1 := by
    rw [star_inv₀, star_mul', star_sn (ι := ι), Q.star_st, ← h1, ← h2]
    field_simp
  rw [this, one_smul]

end SquareClasses

section Arrays

variable {κ : Type} [Fintype κ] [DecidableEq κ] {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y]

/-- **An array of orthogonal projections with sum `1` in every row and column** (the entries of a
passage of a colour, Lemma 13.4): Hermitian entries, pairwise orthogonal in every row and in every
column, each row and each column summing to `1`. -/
structure PassageArray (A : κ → κ → Matrix X X ℂ) : Prop where
  herm : ∀ i j, (A i j)ᴴ = A i j
  row : ∀ i j j', A i j * A i j' = if j = j' then A i j else 0
  col : ∀ i i' j, A i j * A i' j = if i = i' then A i j else 0
  rowSum : ∀ i, ∑ j, A i j = 1
  colSum : ∀ j, ∑ i, A i j = 1

/-- **The compression of an array to an invariant subspace** (the range of an isometry `V` whose
projection `V V^*` commutes with every entry) is again such an array. -/
theorem PassageArray.compress {A : κ → κ → Matrix X X ℂ} (hA : PassageArray A) (V : Matrix X Y ℂ)
    (iso : Vᴴ * V = 1) (comm : ∀ i j, V * Vᴴ * A i j = A i j * (V * Vᴴ)) :
    PassageArray (fun i j => Vᴴ * A i j * V) := by
  have prod : ∀ i j i' j', (Vᴴ * A i j * V) * (Vᴴ * A i' j' * V) = Vᴴ * (A i j * A i' j') * V := by
    intro i j i' j'
    calc (Vᴴ * A i j * V) * (Vᴴ * A i' j' * V) = Vᴴ * (A i j * (V * Vᴴ)) * A i' j' * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (V * Vᴴ * A i j) * A i' j' * V := by rw [comm]
      _ = (Vᴴ * V) * Vᴴ * (A i j * A i' j') * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.one_mul]
  refine ⟨fun i j => ?_, fun i j j' => ?_, fun i i' j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.herm, Matrix.mul_assoc]
  · rw [prod, hA.row]; split_ifs <;> simp
  · rw [prod, hA.col]; split_ifs <;> simp
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA.rowSum, Matrix.mul_one, iso]
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA.colSum, Matrix.mul_one, iso]

/-- The rank-one operator `v v^*` commutes with the projection `V V^*` when `v` lies in the range of
`V` or is orthogonal to it. -/
theorem commute_vecMulVec (V : Matrix X Y ℂ) (iso : Vᴴ * V = 1) (v : X → ℂ)
    (h : (V * Vᴴ) *ᵥ v = v ∨ Vᴴ *ᵥ v = 0) :
    V * Vᴴ * vecMulVec v (star v) = vecMulVec v (star v) * (V * Vᴴ) := by
  have herm : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have side : star v ᵥ* (V * Vᴴ) = star ((V * Vᴴ) *ᵥ v) := by
    rw [star_mulVec, herm]
  rw [mul_vecMulVec, vecMulVec_mul, side]
  rcases h with h | h
  · rw [h]
  · have z : (V * Vᴴ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    rw [z]; simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The rank-one array** `P_{z x} = n⁻¹ v_{x z} v_{x z}^*` of a family of vectors on `X`. -/
def rankOne (v : ι → ι → X → ℂ) : ι → ι → Matrix X X ℂ :=
  fun z x => (Fintype.card ι : ℂ)⁻¹ • vecMulVec (v x z) (star (v x z))

theorem rankOne_passageArray [Nonempty ι] (v : ι → ι → X → ℂ)
    (hz : ∀ x z z', star (v x z) ⬝ᵥ v x z' = if z = z' then (Fintype.card ι : ℂ) else 0)
    (hx : ∀ x x' z, star (v x z) ⬝ᵥ v x' z = if x = x' then (Fintype.card ι : ℂ) else 0)
    (sz : ∀ x, ∑ z, vecMulVec (v x z) (star (v x z)) = (Fintype.card ι : ℂ) • 1)
    (sx : ∀ z, ∑ x, vecMulVec (v x z) (star (v x z)) = (Fintype.card ι : ℂ) • 1) :
    PassageArray (rankOne v) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have prod : ∀ x z x' z', rankOne v z x * rankOne v z' x' =
      ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹ * (star (v x z) ⬝ᵥ v x' z')) •
        vecMulVec (v x z) (star (v x' z')) := by
    intro x z x' z'
    simp only [rankOne, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
  refine ⟨fun z x => ?_, fun z x x' => ?_, fun z z' x => ?_, fun z => ?_, fun x => ?_⟩
  · simp [rankOne, conjTranspose_smul]
  · rw [prod, hx]
    by_cases h : x = x'
    · subst h; simp only [ite_true, rankOne]; congr 1; field_simp
    · simp [h]
  · rw [prod, hz]
    by_cases h : z = z'
    · subst h; simp only [ite_true, rankOne]; congr 1; field_simp
    · simp [h]
  · simp only [rankOne]
    rw [← Finset.smul_sum, sx, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · simp only [rankOne]
    rw [← Finset.smul_sum, sz, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Arrays

section Rho

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hrow {A : Matrix ι ι ℂ} (hA : A.IsHadamard) (x x' : ι) :
    ∑ y, A x y * star (A x' y) = if x = x' then (Fintype.card ι : ℂ) else 0 := by
  have h := congrFun (congrFun hA.mul_conjTranspose x) x'
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

theorem hcol {A : Matrix ι ι ℂ} (hA : A.IsHadamard) (y y' : ι) :
    ∑ x, star (A x y) * A x y' = if y = y' then (Fintype.card ι : ℂ) else 0 := by
  have h := congrFun (congrFun hA.conjTranspose_mul y) y'
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

theorem habs {A : Matrix ι ι ℂ} (hA : A.IsHadamard) (x y : ι) : star (A x y) * A x y = 1 :=
  Unitary.star_mul_self_of_mem (hA.apply_mem x y)

/-- The rank-one array of the vectors `y ↦ conj A(x, y) B(z, y)` of two Hadamard matrices is an array of
orthogonal projections with sum `1` in every row and column. -/

theorem vec_orth {A B : Matrix ι ι ℂ} (hA : A.IsHadamard) (hB : B.IsHadamard) (x z z' : ι) :
    star (fun y => star (A x y) * B z y) ⬝ᵥ (fun y => star (A x y) * B z' y) =
      if z = z' then (Fintype.card ι : ℂ) else 0 := by
  simp only [dotProduct, Pi.star_apply, star_mul', star_star]
  have e : ∀ y, A x y * star (B z y) * (star (A x y) * B z' y) = B z' y * star (B z y) := by
    intro y
    have := habs hA x y
    linear_combination (B z' y * star (B z y)) * this
  simp_rw [e, hrow hB z' z]
  exact if_congr eq_comm rfl rfl

theorem rho_passageArray [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : A.IsHadamard) (hB : B.IsHadamard) :
    PassageArray (rankOne (fun x z y => star (A x y) * B z y)) := by
  refine rankOne_passageArray _ (fun x z z' => ?_) (fun x x' z => ?_) (fun x => ?_) (fun z => ?_)
  · simp only [dotProduct, Pi.star_apply, star_mul', star_star]
    have e : ∀ y, A x y * star (B z y) * (star (A x y) * B z' y) = B z' y * star (B z y) := by
      intro y
      have := habs hA x y
      linear_combination (B z' y * star (B z y)) * this
    simp_rw [e, hrow hB z' z]
    exact if_congr eq_comm rfl rfl
  · simp only [dotProduct, Pi.star_apply, star_mul', star_star]
    have e : ∀ y, A x y * star (B z y) * (star (A x' y) * B z y) = A x y * star (A x' y) := by
      intro y
      have := habs hB z y
      linear_combination (A x y * star (A x' y)) * this
    simp_rw [e, hrow hA x x']
  · ext y yh
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, star_mul', star_star, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have e : ∀ z, star (A x y) * B z y * (A x yh * star (B z yh)) =
        (star (A x y) * A x yh) * (star (B z yh) * B z y) := fun z => by ring
    simp_rw [e, ← Finset.mul_sum, hcol hB yh y]
    by_cases h : y = yh
    · subst h; simp
      exact habs hA x y
    · simp [h, Ne.symm h]
  · ext y yh
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, star_mul', star_star, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have e : ∀ x, star (A x y) * B z y * (A x yh * star (B z yh)) =
        (B z y * star (B z yh)) * (star (A x y) * A x yh) := fun x => by ring
    simp_rw [e, ← Finset.mul_sum, hcol hA y yh]
    by_cases h : y = yh
    · subst h
      have := habs hB z y
      simp only [ite_true, mul_comm (B z y)] at *
      simp
      exact this
    · simp [h]

/-- `ρ^{ab}_{xz}(y) = conj C^a(x, y) C^b(z, y)`. -/
def rho (C : Matrix ι ι ℂ) (a b : ℤ) (x z : ι) : ι → ℂ := fun y => star (pw C a x y) * pw C b z y

/-- `σ^{ab}_{yŷ}(x) = C^a(x, y) conj C^b(x, ŷ)`. -/
def sigma (C : Matrix ι ι ℂ) (a b : ℤ) (y yh : ι) : ι → ℂ := fun x => pw C a x y * star (pw C b x yh)

/-- `P^{(a,b)}_{zx} = n⁻¹ ρ^{ab}_{xz} ρ^{ab*}_{xz}`, projections on the right colours. -/
def Pab (C : Matrix ι ι ℂ) (a b : ℤ) : ι → ι → Matrix ι ι ℂ := rankOne (rho C a b)

/-- `P'^{(a,b)}_{ŷy} = n⁻¹ σ^{ab}_{yŷ} σ^{ab*}_{yŷ}`, projections on the left colours. -/
def Pab' (C : Matrix ι ι ℂ) (a b : ℤ) : ι → ι → Matrix ι ι ℂ := rankOne (sigma C a b)

/-- The `P^{(a,b)}_{zx}` are projections of rank one with sum `I` over `z` and over `x`. -/
theorem Pab_passageArray [Nonempty ι] {C : Matrix ι ι ℂ} {a b : ℤ} (ha : (pw C a).IsHadamard)
    (hb : (pw C b).IsHadamard) : PassageArray (Pab C a b) :=
  rho_passageArray ha hb

/-- The `P'^{(a,b)}_{ŷy}` are projections of rank one with sum `I` over `ŷ` and over `y`. -/
theorem Pab'_passageArray [Nonempty ι] {C : Matrix ι ι ℂ} {a b : ℤ} (ha : (pw C a).IsHadamard)
    (hb : (pw C b).IsHadamard) : PassageArray (Pab' C a b) := by
  have h := rho_passageArray ha.conjTranspose hb.conjTranspose
  have e : (fun x z y => star ((pw C a)ᴴ x y) * (pw C b)ᴴ z y) = sigma C a b := by
    funext y yh x
    simp [sigma, conjTranspose_apply]
  rw [e] at h
  exact h

end Rho

section Ranges

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The chord test on the rows** for a map `cl` of the right colours: for two left colours `x, z`
the quotient `C(z, y)/C(x, y) = C(z, y) conj C(x, y)` is constant on every class, or its sum over
every class is zero (Lemma 9.8). -/
def ChordRows (C : Matrix ι ι ℂ) (cl : ι → Cl) : Prop :=
  ∀ x z, (∀ y y', cl y = cl y' → C z y * star (C x y) = C z y' * star (C x y')) ∨
    (∀ J, ∑ y ∈ Finset.univ.filter (fun y => cl y = J), C z y * star (C x y) = 0)

/-- **The chord test on the columns** for a map `cl` of the left colours. -/
def ChordCols (C : Matrix ι ι ℂ) (cl : ι → Cl) : Prop :=
  ∀ y yh, (∀ x x', cl x = cl x' → C x y * star (C x yh) = C x' y * star (C x' yh)) ∨
    (∀ I, ∑ x ∈ Finset.univ.filter (fun x => cl x = I), C x y * star (C x yh) = 0)

/-- Raising a vanishing sum of roots of unity to a power prime to their order keeps it zero (the
automorphism of the field of the entries that raises roots of unity to that power). -/
theorem sum_zpow_eq_zero {N : ℕ} (hN : 0 < N) (s : Finset ι) (r : ι → ℂ) (roots : ∀ y, r y ^ N = 1)
    (zero : ∑ y ∈ s, r y = 0) (a : ℤ) (cop : a.natAbs.Coprime N) : ∑ y ∈ s, r y ^ a = 0 := by
  have nat : ∑ j : s, r j ^ a.natAbs = 0 := by
    have h := SymPlGH.Evaluation.Odd.Structure.sum_pow_coprime_eq N hN (fun j : s => r j)
      (fun j => roots j) 0 (by rw [Finset.sum_coe_sort s r, zero]; simp) a.natAbs cop
    simpa using h
  rw [Finset.sum_coe_sort s (fun y => r y ^ a.natAbs)] at nat
  rcases Int.natAbs_eq a with h | h
  · rw [h]; simpa only [zpow_natCast] using nat
  · rw [h]
    have unit : ∀ y, (r y ^ a.natAbs)⁻¹ = star (r y ^ a.natAbs) := fun y =>
      inv_eq_conj_of_unitary (pow_mem (by
        rw [Unitary.mem_iff_star_mul_self]
        have hn : ‖r y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (roots y) hN.ne'
        rw [RCLike.star_def, Complex.conj_mul', hn]; simp) _)
    simp only [zpow_neg, zpow_natCast, unit]
    rw [← star_sum, nat, star_zero]

namespace SquareClasses

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

/-- The matrix of the class vectors `t^{-1/2} ∑_{y ∈ J} γ_y e_y` of a map `cl` onto the classes. -/
def classMat (cl : ι → Cl) (γ : ι → ℂ) : Matrix ι Cl ℂ :=
  Matrix.of fun y J => if cl y = J then Q.st⁻¹ * γ y else 0

theorem eW_eq : Q.eW = Q.classMat Q.clR (fun y => star (Q.β y)) := rfl
theorem eWL_eq : Q.eWL = Q.classMat Q.clL Q.α := rfl
theorem eD_eq : Q.eD = Q.classMat Q.clR (fun _ => 1) := by
  ext y J; simp [eD, classMat]

theorem classMat_adj_mulVec (cl : ι → Cl) (γ h : ι → ℂ) (unit : ∀ y, star (γ y) * γ y = 1) (J : Cl) :
    ((Q.classMat cl γ)ᴴ *ᵥ fun y => γ y * h y) J =
      Q.st⁻¹ * ∑ y ∈ Finset.univ.filter (fun y => cl y = J), h y := by
  simp only [mulVec, dotProduct, conjTranspose_apply, classMat, Matrix.of_apply]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : cl y = J
  · simp only [hy, ite_true, star_mul', star_inv₀, Q.star_st]
    linear_combination (Q.st⁻¹ * h y) * unit y
  · simp [hy]

theorem classMat_mulVec (cl : ι → Cl) (γ : ι → ℂ) (g : Cl → ℂ) (y : ι) :
    (Q.classMat cl γ *ᵥ g) y = Q.st⁻¹ * γ y * g (cl y) := by
  simp only [mulVec, dotProduct, classMat, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- A vector `y ↦ γ_y h(y)` with `h` constant on every class lies in the span of the class vectors. -/
theorem classMat_mem (cl : ι → Cl) (fib : ∀ J, (Finset.univ.filter fun y => cl y = J).card = Q.t)
    (γ h : ι → ℂ) (unit : ∀ y, star (γ y) * γ y = 1) (const : ∀ y y', cl y = cl y' → h y = h y') :
    (Q.classMat cl γ * (Q.classMat cl γ)ᴴ) *ᵥ (fun y => γ y * h y) = fun y => γ y * h y := by
  funext y
  rw [← Matrix.mulVec_mulVec, classMat_mulVec]
  rw [Q.classMat_adj_mulVec cl γ h unit]
  rw [Finset.sum_congr rfl fun y' hy' => const y' y ((Finset.mem_filter.mp hy').2.trans rfl)]
  rw [Finset.sum_const, fib, nsmul_eq_mul]
  have := Q.st_sq
  field_simp [Q.st_ne_zero]
  rw [this]; ring

/-- A vector `y ↦ γ_y h(y)` with `h` summing to zero on every class is orthogonal to the class
vectors. -/
theorem classMat_perp (cl : ι → Cl) (γ h : ι → ℂ) (unit : ∀ y, star (γ y) * γ y = 1)
    (zero : ∀ J, ∑ y ∈ Finset.univ.filter (fun y => cl y = J), h y = 0) :
    (Q.classMat cl γ)ᴴ *ᵥ (fun y => γ y * h y) = 0 := by
  funext J
  rw [Q.classMat_adj_mulVec cl γ h unit, zero, mul_zero]
  rfl

end SquareClasses

end Ranges

section RangesRho

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ}

theorem star_eq_inv_of_unit {w : ℂ} (h : star w * w = 1) : star w = w⁻¹ := by
  have w0 : w ≠ 0 := by rintro rfl; simp at h
  field_simp; exact h

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- For `b = a - 2`, `ρ_{xz}(y) = conj(β_y) · (C(z, y)/C(x, y))^a conj(α_z K(clL z, clR y))`. -/
theorem rho_eq (hC : C.IsHadamard) (a : ℤ) (x z y : ι) :
    rho C a (a - 2) x z y = star (Q.β y) *
      ((C z y * star (C x y)) ^ a * star (Q.α z * Q.K (Q.clL z) (Q.clR y))) := by
  have ux := habs hC x y
  have uz := habs hC z y
  have x0 : C x y ≠ 0 := by rintro h; rw [h] at ux; simp at ux
  have z0 : C z y ≠ 0 := by rintro h; rw [h] at uz; simp at uz
  have sx := star_eq_inv_of_unit ux
  have hK : star (Q.α z * Q.K (Q.clL z) (Q.clR y)) = (C z y ^ 2)⁻¹ * Q.β y := by
    have hsq := Q.sq z y
    have ub := Q.β_unit y
    have b0 : Q.β y ≠ 0 := by rintro h; rw [h] at ub; simp at ub
    have hs : star (C z y ^ 2) = (C z y ^ 2)⁻¹ := by
      rw [star_pow, star_eq_inv_of_unit uz, inv_pow]
    rw [← hs, hsq]
    simp only [star_mul']
    linear_combination (-(star (Q.α z) * star (Q.K (Q.clL z) (Q.clR y)))) * ub
  simp only [rho, pw_apply]
  rw [hK, star_zpow₀, sx, zpow_sub₀ z0, mul_zpow, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    div_eq_mul_inv]
  have ub := Q.β_unit y
  linear_combination (-((C x y)⁻¹ ^ a * C z y ^ a * (C z y ^ 2)⁻¹)) * ub

/-- For `b = a - 2`, `σ_{yŷ}(x) = α_x · (C(x, y)/C(x, ŷ))^a β_ŷ K(clL x, clR ŷ)`. -/
theorem sigma_eq (hC : C.IsHadamard) (a : ℤ) (y yh x : ι) :
    sigma C a (a - 2) y yh x = Q.α x *
      ((C x y * star (C x yh)) ^ a * (Q.β yh * Q.K (Q.clL x) (Q.clR yh))) := by
  have uw := habs hC x yh
  have w0 : C x yh ≠ 0 := by rintro h; rw [h] at uw; simp at uw
  have hsq := Q.sq x yh
  simp only [sigma, pw_apply]
  rw [star_zpow₀, star_eq_inv_of_unit uw, zpow_sub₀ (inv_ne_zero w0), mul_zpow,
    show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_mul_inv, inv_pow, inv_inv]
  linear_combination ((C x y) ^ a * ((C x yh)⁻¹) ^ a) * hsq

theorem ratio_roots {N : ℕ} (roots : ∀ x y, C x y ^ N = 1) (x y x' y' : ι) :
    (C x y * star (C x' y')) ^ N = 1 := by
  rw [mul_pow, ← star_pow, roots, roots, star_one, one_mul]

/-- **Lemma 14.15, the ranges (rows)**: every `ρ^{a,a-2}_{xz}` lies in `W` or is orthogonal to it. -/
theorem rho_range (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chord : ChordRows C Q.clR) (a : ℤ) (cop : a.natAbs.Coprime N) (x z : ι) :
    (Q.eW * Q.eWᴴ) *ᵥ rho C a (a - 2) x z = rho C a (a - 2) x z ∨ Q.eWᴴ *ᵥ rho C a (a - 2) x z = 0 := by
  have e : rho C a (a - 2) x z = fun y => star (Q.β y) *
      ((C z y * star (C x y)) ^ a * star (Q.α z * Q.K (Q.clL z) (Q.clR y))) := funext (Q.rho_eq hC a x z)
  have unit : ∀ y, star (star (Q.β y)) * star (Q.β y) = 1 := fun y => by
    rw [star_star, mul_comm]; exact Q.β_unit y
  rw [e, Q.eW_eq]
  rcases chord x z with c | c
  · left
    refine Q.classMat_mem Q.clR Q.fibR _ _ unit fun y y' hy => ?_
    rw [c y y' hy, hy]
  · right
    refine Q.classMat_perp Q.clR _ _ unit fun J => ?_
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]), ← Finset.sum_mul,
      sum_zpow_eq_zero hN _ _ (fun y => ratio_roots roots z y x y) (c J) a cop, zero_mul]

/-- **Lemma 14.15, the ranges (columns)**: every `σ^{a,a-2}_{yŷ}` lies in `W_L` or is orthogonal to it. -/
theorem sigma_range (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N) (roots : ∀ x y, C x y ^ N = 1)
    (chord : ChordCols C Q.clL) (a : ℤ) (cop : a.natAbs.Coprime N) (y yh : ι) :
    (Q.eWL * Q.eWLᴴ) *ᵥ sigma C a (a - 2) y yh = sigma C a (a - 2) y yh ∨
      Q.eWLᴴ *ᵥ sigma C a (a - 2) y yh = 0 := by
  have e : sigma C a (a - 2) y yh = fun x => Q.α x *
      ((C x y * star (C x yh)) ^ a * (Q.β yh * Q.K (Q.clL x) (Q.clR yh))) := funext (Q.sigma_eq hC a y yh)
  rw [e, Q.eWL_eq]
  rcases chord y yh with c | c
  · left
    refine Q.classMat_mem Q.clL Q.fibL _ _ Q.α_unit fun x x' hx => ?_
    rw [c x x' hx, hx]
  · right
    refine Q.classMat_perp Q.clL _ _ Q.α_unit fun I => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), ← Finset.sum_mul,
      sum_zpow_eq_zero hN _ _ (fun x => ratio_roots roots x y x yh) (c I) a cop, zero_mul]

end SquareClasses

/-- The vectors `ρ_{xz}`, for fixed `x`, are orthogonal of square norm `n`. -/
theorem rho_orth {a b : ℤ} (ha : (pw C a).IsHadamard) (hb : (pw C b).IsHadamard) (x z z' : ι) :
    star (rho C a b x z) ⬝ᵥ rho C a b x z' = if z = z' then (Fintype.card ι : ℂ) else 0 :=
  vec_orth ha hb x z z'

/-- The vectors `σ_{yŷ}`, for fixed `y`, are orthogonal of square norm `n`. -/
theorem sigma_orth {a b : ℤ} (ha : (pw C a).IsHadamard) (hb : (pw C b).IsHadamard) (y yh yh' : ι) :
    star (sigma C a b y yh) ⬝ᵥ sigma C a b y yh' = if yh = yh' then (Fintype.card ι : ℂ) else 0 := by
  have h := vec_orth ha.conjTranspose hb.conjTranspose y yh yh'
  have e : ∀ w, (fun x => star ((pw C a)ᴴ y x) * (pw C b)ᴴ w x) = sigma C a b y w := fun w => by
    funext x; simp [sigma, conjTranspose_apply]
  rw [e, e] at h
  exact h

/-- A rank-one projection fixes its own vector and kills the orthogonal ones of its family:
`P_{z x} ρ_{x x'} = [z = x'] ρ_{x x'}`. -/
theorem rankOne_mulVec_self [Nonempty ι] (v : ι → ι → ι → ℂ)
    (hz : ∀ x z z', star (v x z) ⬝ᵥ v x z' = if z = z' then (Fintype.card ι : ℂ) else 0) (x z z' : ι) :
    rankOne v z x *ᵥ v x z' = if z = z' then v x z' else 0 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [rankOne, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hz]
  split_ifs with h
  · subst h; rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  · simp

/-- Compressing an operator that fixes or kills the image of a vector. -/
theorem compress_mulVec {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (V : Matrix X Y ℂ) (iso : Vᴴ * V = 1)
    (A : Matrix X X ℂ) (u : Y → ℂ) (c : Prop) [Decidable c]
    (h : A *ᵥ (V *ᵥ u) = if c then V *ᵥ u else 0) : (Vᴴ * A * V) *ᵥ u = if c then u else 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  split_ifs
  · rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  · simp

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- **The passage of the left colour through `W`**: `L^{(a)}_{zx}`, the compression of
`P^{(a,a-2)}_{zx}` to `W`. -/
def Lsq (a : ℤ) (z x : ι) : Matrix Cl Cl ℂ := Q.eWᴴ * Pab C a (a - 2) z x * Q.eW

/-- The isometry `S e^{(-1)}`: `W` (in the basis `e^{(-1)}_J`) onto `W_L`. -/
def T : Matrix ι Cl ℂ := Q.S * Q.eW

/-- **The passage of the right colour through `W`**: `R^{(a)}_{ŷy} = S^* P'^{(a,a-2)}_{ŷy} S` on `W`. -/
def Rsq (a : ℤ) (yh y : ι) : Matrix Cl Cl ℂ := Q.Tᴴ * Pab' C a (a - 2) yh y * Q.T

theorem proj_idem : Q.eW * Q.eWᴴ * (Q.eW * Q.eWᴴ) = Q.eW * Q.eWᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.eWᴴ, Q.eW_iso, Matrix.one_mul]

theorem projL_idem : Q.eWL * Q.eWLᴴ * (Q.eWL * Q.eWLᴴ) = Q.eWL * Q.eWLᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.eWLᴴ, Q.eWL_iso, Matrix.one_mul]

/-- `S` vanishes off `W`: `S (S^* S) = S`. -/
theorem S_proj [Nonempty ι] : Q.S * (Q.eW * Q.eWᴴ) = Q.S := by
  have hSS := Q.sq_adj_sq
  have hP := Q.proj_idem
  have herm : (Q.eW * Q.eWᴴ)ᴴ = Q.eW * Q.eWᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have k2 : ∀ {Z : Type} (M : Matrix ι Z ℂ), Q.Sᴴ * (Q.S * M) = Q.eW * (Q.eWᴴ * M) := fun M => by
    rw [← Matrix.mul_assoc, hSS, Matrix.mul_assoc]
  have k3 : ∀ {Z : Type} (M : Matrix Cl Z ℂ), Q.eWᴴ * (Q.eW * M) = M := fun M => by
    rw [← Matrix.mul_assoc, Q.eW_iso, Matrix.one_mul]
  have zero : (Q.S - Q.S * (Q.eW * Q.eWᴴ))ᴴ * (Q.S - Q.S * (Q.eW * Q.eWᴴ)) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      k2, k3, hSS]
    simp
  have := (Matrix.conjTranspose_mul_self_eq_zero).mp zero
  exact (sub_eq_zero.mp this).symm

theorem T_iso [Nonempty ι] : Q.Tᴴ * Q.T = 1 := by
  unfold T
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.Sᴴ, Q.sq_adj_sq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Q.eW_iso, Matrix.one_mul, Q.eW_iso]

theorem T_proj [Nonempty ι] : Q.T * Q.Tᴴ = Q.eWL * Q.eWLᴴ := by
  unfold T
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.eW, ← Matrix.mul_assoc Q.S, Q.S_proj,
    Q.sq_sq_adj]

end SquareClasses

theorem habs' {C : Matrix ι ι ℂ} (hC : C.IsHadamard) (x y : ι) : C x y * star (C x y) = 1 := by
  rw [mul_comm]; exact habs hC x y

theorem dot_isometry {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (V : Matrix X Y ℂ) (iso : Vᴴ * V = 1)
    (u w : Y → ℂ) : star (V *ᵥ u) ⬝ᵥ (V *ᵥ w) = star u ⬝ᵥ w := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, iso, vecMul_one]

namespace SquareClasses

variable (Q : SquareClasses C Cl)

/-- **The passage `L^{(a)}` of the left colour through `W`** is an array of orthogonal projections
with sum `1` in every row and column. -/
theorem Lsq_passageArray [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N)
    (roots : ∀ x y, C x y ^ N = 1) (chord : ChordRows C Q.clR) (a : ℤ) (ha : (pw C a).IsHadamard)
    (hb : (pw C (a - 2)).IsHadamard) (cop : a.natAbs.Coprime N) : PassageArray (Q.Lsq a) :=
  (Pab_passageArray ha hb).compress Q.eW Q.eW_iso fun z x => by
    simp only [Pab, rankOne, Matrix.mul_smul, Matrix.smul_mul]
    rw [commute_vecMulVec Q.eW Q.eW_iso _ (Q.rho_range hC hN roots chord a cop x z)]

/-- **The passage `R^{(a)}` of the right colour through `W`** is an array of orthogonal projections
with sum `1` in every row and column. -/
theorem Rsq_passageArray [Nonempty ι] (hC : C.IsHadamard) {N : ℕ} (hN : 0 < N)
    (roots : ∀ x y, C x y ^ N = 1) (chord : ChordCols C Q.clL) (a : ℤ) (ha : (pw C a).IsHadamard)
    (hb : (pw C (a - 2)).IsHadamard) (cop : a.natAbs.Coprime N) : PassageArray (Q.Rsq a) :=
  (Pab'_passageArray ha hb).compress Q.T Q.T_iso fun yh y => by
    simp only [Pab', rankOne, Matrix.mul_smul, Matrix.smul_mul, Q.T_proj]
    rw [commute_vecMulVec Q.eWL Q.eWL_iso _ (Q.sigma_range hC hN roots chord a cop y yh)]

/-- `p_x = √t S^* e_x`, in the basis `e^{(-1)}_J` of `W`. -/
def pv (x : ι) : Cl → ℂ := Q.st • ((Q.eWᴴ * Q.Sᴴ) *ᵥ Pi.single x 1)

/-- `q_y = √t S^* S e_y`, in the basis `e^{(-1)}_J` of `W`. -/
def qv (y : ι) : Cl → ℂ := Q.st • ((Q.eWᴴ * Q.Sᴴ * Q.S) *ᵥ Pi.single y 1)

theorem rho_self (hC : C.IsHadamard) (a : ℤ) (x y : ι) : rho C a (a - 2) x x y = star (pw C 2 x y) := by
  have u := habs hC x y
  have c0 : C x y ≠ 0 := by rintro h; rw [h] at u; simp at u
  simp only [rho, pw_apply]
  rw [star_zpow₀, star_zpow₀, star_eq_inv_of_unit u, zpow_sub₀ c0, inv_zpow, inv_zpow]
  field_simp

theorem sigma_self (hC : C.IsHadamard) (a : ℤ) (y x : ι) : sigma C a (a - 2) y y x = pw C 2 x y := by
  have u := habs hC x y
  have c0 : C x y ≠ 0 := by rintro h; rw [h] at u; simp at u
  simp only [sigma, pw_apply]
  rw [star_zpow₀, star_eq_inv_of_unit u, zpow_sub₀ (inv_ne_zero c0), inv_zpow, inv_zpow]
  field_simp

theorem S_adj_single [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (x : ι) :
    Q.Sᴴ *ᵥ Pi.single x 1 = (sn (ι := ι) * Q.st)⁻¹ • rho C a (a - 2) x x := by
  funext y
  rw [mulVec_single_one]
  simp only [col_apply, conjTranspose_apply, S, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀,
    star_sn (ι := ι), Q.star_st, Pi.smul_apply, rho_self hC a x y]

theorem S_single [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (y : ι) :
    Q.S *ᵥ Pi.single y 1 = (sn (ι := ι) * Q.st)⁻¹ • sigma C a (a - 2) y y := by
  funext x
  rw [mulVec_single_one]
  simp only [col_apply, S, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, sigma_self hC a y x]

theorem proj_S_adj [Nonempty ι] : Q.eW * Q.eWᴴ * Q.Sᴴ = Q.Sᴴ := by
  have h := congrArg Matrix.conjTranspose Q.S_proj
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
  exact h

/-- **`p_x = √t S^* e_x = n^{-1/2} ρ_{xx}`**, for every odd `a` (here: every `a`), as vectors of `W`. -/
theorem eW_pv [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (x : ι) :
    Q.eW *ᵥ Q.pv x = (sn (ι := ι))⁻¹ • rho C a (a - 2) x x := by
  have hn := sn_ne_zero' (ι := ι)
  unfold pv
  rw [mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Q.proj_S_adj, Q.S_adj_single hC a, smul_smul]
  congr 1
  field_simp [Q.st_ne_zero]

theorem pv_eq [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (x : ι) :
    Q.pv x = (sn (ι := ι))⁻¹ • (Q.eWᴴ *ᵥ rho C a (a - 2) x x) := by
  have h := congrArg (Q.eWᴴ *ᵥ ·) (Q.eW_pv hC a x)
  simp only [Matrix.mulVec_mulVec, Q.eW_iso, Matrix.one_mulVec, mulVec_smul] at h
  exact h

/-- **`q_y = √t S^* S e_y = β_y e^{(-1)}_{clR y}`**, in the basis of `W`. -/
theorem qv_eq [Nonempty ι] (y : ι) : Q.qv y = Q.β y • Pi.single (Q.clR y) 1 := by
  unfold qv
  rw [Matrix.mul_assoc, Q.sq_adj_sq, ← Matrix.mul_assoc, Q.eW_iso, Matrix.one_mul]
  funext J
  rw [Pi.smul_apply, mulVec_single_one]
  simp only [col_apply, conjTranspose_apply, eW, Matrix.of_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : Q.clR y = J
  · subst h; simp only [ite_true, star_mul', star_inv₀, Q.star_st, star_star]
    field_simp [Q.st_ne_zero]
  · simp [h, Ne.symm h]

theorem eW_qv [Nonempty ι] (y : ι) : Q.eW *ᵥ Q.qv y = Q.st • ((Q.eW * Q.eWᴴ) *ᵥ Pi.single y 1) := by
  have h : Q.eW * (Q.eWᴴ * Q.Sᴴ * Q.S) = Q.eW * Q.eWᴴ := by
    rw [Matrix.mul_assoc Q.eWᴴ, Q.sq_adj_sq, ← Matrix.mul_assoc, Q.proj_idem]
  unfold qv
  rw [mulVec_smul, Matrix.mulVec_mulVec, h]

theorem T_qv [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (y : ι) :
    Q.T *ᵥ Q.qv y = (sn (ι := ι))⁻¹ • sigma C a (a - 2) y y := by
  unfold T
  rw [← Matrix.mulVec_mulVec, Q.eW_qv, mulVec_smul, Matrix.mulVec_mulVec, Q.S_proj, Q.S_single hC a,
    smul_smul]
  congr 1
  have := sn_ne_zero' (ι := ι)
  field_simp [Q.st_ne_zero]

/-- **`p_x` is matched at the left colour `x`** for the passage `L^{(a)}`. -/
theorem matched_L [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (ha : (pw C a).IsHadamard)
    (hb : (pw C (a - 2)).IsHadamard) (x : ι) : StepsFiveWire.Matched (Q.Lsq a) (Q.pv x) x := fun z =>
  compress_mulVec Q.eW Q.eW_iso _ _ (z = x) (by
    rw [Q.eW_pv hC a x, mulVec_smul, Pab, rankOne_mulVec_self _ (rho_orth ha hb) x z x]
    split_ifs <;> simp)

/-- **`q_y` is matched at the right colour `y`** for the passage `R^{(a)}`. -/
theorem matched_R [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (ha : (pw C a).IsHadamard)
    (hb : (pw C (a - 2)).IsHadamard) (y : ι) : StepsFiveWire.Matched (Q.Rsq a) (Q.qv y) y := fun yh =>
  compress_mulVec Q.T Q.T_iso _ _ (yh = y) (by
    rw [Q.T_qv hC a y, mulVec_smul, Pab', rankOne_mulVec_self _ (sigma_orth ha hb) y yh y]
    split_ifs <;> simp)

theorem dot_single_smul (c : ℂ) (J : Cl) (v : Cl → ℂ) : star (c • (Pi.single J 1 : Cl → ℂ)) ⬝ᵥ v = star c * v J := by
  rw [star_smul, smul_dotProduct, Pi.star_single, star_one, single_one_dotProduct, smul_eq_mul]

/-- **The numbers `λ_{xy} = ⟨q_y, p_x⟩ = √(t/n) conj C(x, y)^2`**, which are not zero. -/
theorem lam_eq [Nonempty ι] (hC : C.IsHadamard) (x y : ι) :
    star (Q.qv y) ⬝ᵥ Q.pv x = Q.st * (sn (ι := ι))⁻¹ * star (pw C 2 x y) := by
  have hr : rho C 1 (1 - 2) x x = fun y' => star (Q.β y') * star (Q.α x * Q.K (Q.clL x) (Q.clR y')) :=
    funext fun y' => by rw [Q.rho_eq hC 1 x x y', habs' hC x y', one_zpow, one_mul]
  have unit : ∀ y, star (star (Q.β y)) * star (Q.β y) = 1 := fun y => by
    rw [star_star, mul_comm]; exact Q.β_unit y
  rw [Q.qv_eq, Q.pv_eq hC 1 x, hr, dot_single_smul, Pi.smul_apply, Q.eW_eq,
    Q.classMat_adj_mulVec Q.clR _ _ unit]
  rw [Finset.sum_congr rfl (fun y' hy' => by rw [(Finset.mem_filter.mp hy').2]), Finset.sum_const, Q.fibR,
    nsmul_eq_mul, Q.pw_two]
  have := Q.st_sq
  have hn := sn_ne_zero' (ι := ι)
  simp only [smul_eq_mul, star_mul']
  field_simp [Q.st_ne_zero]
  rw [this]

theorem lam_ne_zero [Nonempty ι] (hC : C.IsHadamard) (x y : ι) : star (Q.qv y) ⬝ᵥ Q.pv x ≠ 0 := by
  rw [Q.lam_eq hC x y]
  have u : star (pw C 2 x y) ≠ 0 := by
    rw [pw_apply, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, star_pow]
    have := habs hC x y
    exact pow_ne_zero _ (by rintro h; rw [h] at this; simp at this)
  exact mul_ne_zero (mul_ne_zero Q.st_ne_zero (inv_ne_zero (sn_ne_zero' (ι := ι)))) u

/-- **`p_x` is a unit vector.** -/
theorem pv_unit [Nonempty ι] (hC : C.IsHadamard) (a : ℤ) (ha : (pw C a).IsHadamard)
    (hb : (pw C (a - 2)).IsHadamard) (x : ι) : star (Q.pv x) ⬝ᵥ Q.pv x = 1 := by
  rw [← dot_isometry Q.eW Q.eW_iso, Q.eW_pv hC a x, star_smul, smul_dotProduct, dotProduct_smul,
    rho_orth ha hb x x x, if_pos rfl, smul_eq_mul, smul_eq_mul, star_inv₀, star_sn (ι := ι)]
  have := sn_sq' (ι := ι)
  have hn := sn_ne_zero' (ι := ι)
  rw [← this]
  field_simp

/-- **`q_y` is a unit vector.** -/
theorem qv_unit [Nonempty ι] (y : ι) : star (Q.qv y) ⬝ᵥ Q.qv y = 1 := by
  rw [Q.qv_eq, dot_single_smul, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact Q.β_unit y

end SquareClasses

end RangesRho

namespace SquareClasses

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ}

/-- **The orders of the factors divide `h`** (Lemma 14.12, the clause `α_x^h = β_y^h = 1`, with
`h = period/2`). -/
def HalfOrders (Q : SquareClasses C Cl) (h : ℕ) : Prop :=
  (∀ x, Q.α x ^ h = 1) ∧ ∀ y, Q.β y ^ h = 1

end SquareClasses

end SymPlGH.Paper.StepsSquareRange
