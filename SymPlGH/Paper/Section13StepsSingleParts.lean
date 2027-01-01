module

public import SymPlGH.Paper.Section13StepsNumberedAlgebra
public import SymPlGH.Evaluation.Odd.Record.ActionReaderTwoSided
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization

/-!
# Numbered parts are single (Lemma 13.23)

Let `N` be an algebra of numberings (`NumAlg`), written as the range of the projection `O` in
coordinates `K`, and let its simple summands be given explicitly by matrix units
(`Wedderburn`): for each summand `b` of size `s_b` the units `e_b(i, j)`, with
`e_b(i, j) e_b(j, l) = e_b(i, l)`, all other products zero, the sum of the `e_b(i, i)` being the unit
of `N`, and the units spanning `N`. The unit of the summand `b` is `z_b = ∑_i e_b(i, i)`.

For a subspace `V` of `N ⊗ Y` preserved by both actions, the multiplicity of a pair of summands
`(b, c)` is the dimension of the part of `V` on which `z_b` acts as the identity from the left and
`z_c` from the right, divided by `s_b s_c` (`pairMult`). `V` is *single* (`IsSingle`) if every
multiplicity is `0` or `1`, each summand lies in at most one pair of multiplicity `1` on the left and
at most one on the right, and the two summands of such a pair have the same size.

* `single_of_forms`: a projection `Θ` on `N ⊗ Y` commuting with both actions, of the form
  `∑_a rm(h_a) ⊗ Q_a` with `Q_a` projections of rank at most one, and carried by the passage to
  `∑_a Q'_a ⊗ lm(h'_a)` with `Q'_a` projections of rank at most one, has a single range.
* `traceForm_of_forms`: the same hypotheses give the trace form `tr(λ(e_b(0,0)) Θ) ≤ s_b`,
  `tr(ρ(e_c(0,0)) Θ) ≤ s_c` from which the multiplicities are bounded.
* `numberedParts_single`: Lemma 13.23 for a decomposition by a wire of a family of label wires, read
  in an algebra of numberings: the numbered parts are an orthogonal resolution of `N ⊗ Y`, and each
  is single.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSingleParts

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **The simple summands of an algebra of numberings**, given by matrix units: the summand `b`
of size `s_b` has the units `e_b(i, j)`, which multiply as matrix units, have the unit of `N` as the
sum of the diagonal ones, and span `N`. -/
structure Wedderburn (A : NumAlg K) where
  B : Type
  [fB : Fintype B]
  [dB : DecidableEq B]
  size : B → ℕ
  size_pos : ∀ b, 0 < size b
  e : ∀ b, Fin (size b) → Fin (size b) → K → ℂ
  inN : ∀ b i j, A.InNum (e b i j)
  ne : ∀ b i j, e b i j ≠ 0
  mul_same : ∀ b i j l, A.mul (e b i j) (e b j l) = e b i l
  mul_idx : ∀ b i j k l, j ≠ k → A.mul (e b i j) (e b k l) = 0
  mul_blk : ∀ b b' (i j : Fin (size b)) (k l : Fin (size b')), b ≠ b' →
    A.mul (e b i j) (e b' k l) = 0
  sum : ∑ b, ∑ i, e b i i = A.u
  span : ∀ x, A.InNum x → ∃ c : ∀ b, Fin (size b) → Fin (size b) → ℂ,
    x = ∑ b, ∑ i, ∑ j, c b i j • e b i j

attribute [instance] Wedderburn.fB Wedderburn.dB

variable (A : NumAlg K) {Y : Type} [Fintype Y] [DecidableEq Y]

/-! ### Multiplications -/

theorem lmul_vec (x v : K → ℂ) : leftMulM A.m x *ᵥ v = A.mul x v := by
  funext k
  simp only [Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply, NumAlg.mul, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem rmul_vec (x v : K → ℂ) : rightMulM A.m x *ᵥ v = A.mul v x := by
  funext k
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, NumAlg.mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lmul_mul (x y : K → ℂ) : leftMulM A.m x * leftMulM A.m y = leftMulM A.m (A.mul x y) :=
  StepsNumbering.leftMulM_mul_of_assoc A.m A.assoc x y

theorem lmul_sum {ι : Type} [Fintype ι] (f : ι → K → ℂ) :
    leftMulM A.m (∑ i, f i) = ∑ i, leftMulM A.m (f i) := by
  ext k' k
  simp only [leftMulM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem rmul_sum {ι : Type} [Fintype ι] (f : ι → K → ℂ) :
    rightMulM A.m (∑ i, f i) = ∑ i, rightMulM A.m (f i) := by
  ext k' k
  simp only [rightMulM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem lmul_zero_eq : leftMulM A.m (0 : K → ℂ) = 0 := by
  ext k' k; simp [leftMulM]

theorem rmul_zero' : rightMulM A.m (0 : K → ℂ) = 0 := by
  ext k' k; simp [rightMulM]

theorem lmul_unit_eq_O : leftMulM A.m A.u = A.O := by
  ext k b
  simp only [leftMulM, Matrix.of_apply]
  exact A.unit_left k b

theorem lmul_rmul_comm (w z : K → ℂ) :
    leftMulM A.m w * rightMulM A.m z = rightMulM A.m z * leftMulM A.m w :=
  (A.rmul_lmul_comm w z).symm

theorem inNum_sum {ι : Type} [Fintype ι] (f : ι → K → ℂ) (h : ∀ i, A.InNum (f i)) :
    A.InNum (∑ i, f i) := by
  unfold NumAlg.InNum
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem lact_mul (x y : K → ℂ) : A.lact (Y := Y) x * A.lact y = A.lact (A.mul x y) := by
  rw [NumAlg.lact, NumAlg.lact, NumAlg.lact, ← Matrix.mul_kronecker_mul, Matrix.mul_one, lmul_mul]

theorem lact_sum {ι : Type} [Fintype ι] (f : ι → K → ℂ) :
    A.lact (Y := Y) (∑ i, f i) = ∑ i, A.lact (f i) := by
  rw [NumAlg.lact, lmul_sum]
  exact SymPlGH.Evaluation.Odd.Record.sum_kronecker' Finset.univ _ _

theorem lact_zero : A.lact (Y := Y) (0 : K → ℂ) = 0 := by
  rw [NumAlg.lact, lmul_zero_eq, Matrix.zero_kronecker]

theorem lact_unit : A.lact (Y := Y) A.u = A.O ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [NumAlg.lact, lmul_unit_eq_O]

/-! ### The right action read through the passage -/

/-- `ρ(w) = Π^* (1 ⊗ rm_w) Π`: the right action of `w`, read through the passage `Π`. -/
def rhoPass (Pn : Matrix (Y × K) (K × Y) ℂ) (w : K → ℂ) : Matrix (K × Y) (K × Y) ℂ :=
  Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * Pn

variable {A} (W : Wedderburn A)
variable {Pn : Matrix (Y × K) (K × Y) ℂ} (iso : Pnᴴ * Pn = A.O ⊗ₖ (1 : Matrix Y Y ℂ))
  (coiso : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O)

include coiso in
theorem rho_mul (x y : K → ℂ) : rhoPass A Pn x * rhoPass A Pn y = rhoPass A Pn (A.mul y x) := by
  simp only [rhoPass, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pn Pnᴴ, coiso, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ A.O),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_rightMulM,
    ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m x), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, A.rightMulM_mul]

include iso coiso in
theorem rho_unit : rhoPass A Pn A.u = A.O ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [rhoPass, A.rmul_unit, ← coiso, ← Matrix.mul_assoc, iso, Matrix.mul_assoc, iso,
    ← Matrix.mul_kronecker_mul, A.O_idem, Matrix.mul_one]

theorem rho_sum {ι : Type} [Fintype ι] (f : ι → K → ℂ) :
    rhoPass A Pn (∑ i, f i) = ∑ i, rhoPass A Pn (f i) := by
  rw [rhoPass, rmul_sum, SymPlGH.Evaluation.Odd.Record.kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  rfl

theorem rho_zero : rhoPass A Pn (0 : K → ℂ) = 0 := by
  rw [rhoPass, rmul_zero', Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

/-! ### Multiplicities -/

/-- The vectors fixed by a matrix. -/
def fixSub {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Submodule ℂ (n → ℂ) :=
  LinearMap.ker (M.mulVecLin - LinearMap.id)

theorem mem_fixSub {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (v : n → ℂ) :
    v ∈ fixSub M ↔ M *ᵥ v = v := by
  simp [fixSub, sub_eq_zero]

/-- The unit `z_b = ∑_i e_b(i, i)` of the summand `b`. -/
def Wedderburn.z (W : Wedderburn A) (b : W.B) : K → ℂ := ∑ i, W.e b i i

/-- The first index of a summand. -/
def Wedderburn.i0 (W : Wedderburn A) (b : W.B) : Fin (W.size b) := ⟨0, W.size_pos b⟩

variable (A) in
/-- The part of `V ⊆ N ⊗ Y` on which `z_b` acts as the identity from the left and `z_c` from the
right. -/
def part (W : Wedderburn A) (Pn : Matrix (Y × K) (K × Y) ℂ) (V : Submodule ℂ (K × Y → ℂ))
    (b c : W.B) : Submodule ℂ (K × Y → ℂ) :=
  V ⊓ fixSub (A.lact (W.z b)) ⊓ fixSub (A.ract Pn (W.z c))

variable (A) in
/-- **The multiplicity of the pair `(b, c)` in `V`**: the dimension of its part divided by `s_b s_c`. -/
def pairMult (W : Wedderburn A) (Pn : Matrix (Y × K) (K × Y) ℂ) (V : Submodule ℂ (K × Y → ℂ))
    (b c : W.B) : ℚ :=
  (Module.finrank ℂ (part A W Pn V b c) : ℚ) / ((W.size b : ℚ) * W.size c)

variable (A) in
/-- **A single subspace**: every multiplicity of a pair is `0` or `1`; each summand lies in at most
one pair of multiplicity `1` on the left and at most one on the right; and the two summands of such a
pair have the same size. -/
def IsSingle (W : Wedderburn A) (Pn : Matrix (Y × K) (K × Y) ℂ) (V : Submodule ℂ (K × Y → ℂ)) :
    Prop :=
  (∀ b c, pairMult A W Pn V b c = 0 ∨ pairMult A W Pn V b c = 1) ∧
  (∀ b c c', pairMult A W Pn V b c = 1 → pairMult A W Pn V b c' = 1 → c = c') ∧
  (∀ b b' c, pairMult A W Pn V b c = 1 → pairMult A W Pn V b' c = 1 → b = b') ∧
  (∀ b c, pairMult A W Pn V b c = 1 → W.size b = W.size c)

/-! ### The units of the summands -/

theorem z_inN (b : W.B) : A.InNum (W.z b) := inNum_sum A _ fun i => W.inN b i i

theorem sum_z : ∑ b, W.z b = A.u := W.sum

theorem e_mul (b : W.B) (i j k l : Fin (W.size b)) :
    A.mul (W.e b i j) (W.e b k l) = if j = k then W.e b i l else 0 := by
  split_ifs with h
  · subst h; exact W.mul_same b i j l
  · exact W.mul_idx b i j k l h

theorem lact_e_mul (b : W.B) (i j k l : Fin (W.size b)) :
    A.lact (Y := Y) (W.e b i j) * A.lact (W.e b k l) = if j = k then A.lact (W.e b i l) else 0 := by
  rw [lact_mul, e_mul]
  split_ifs
  · rfl
  · exact lact_zero A

include coiso in
theorem rho_e_mul (b : W.B) (i j k l : Fin (W.size b)) :
    rhoPass A Pn (W.e b i j) * rhoPass A Pn (W.e b k l) = if l = i then rhoPass A Pn (W.e b k j) else 0 := by
  rw [rho_mul coiso, e_mul]
  split_ifs
  · rfl
  · exact rho_zero

theorem lact_z_idem (b : W.B) : A.lact (Y := Y) (W.z b) * A.lact (W.z b) = A.lact (W.z b) := by
  simp only [Wedderburn.z, lact_sum, Finset.sum_mul_sum, lact_e_mul]
  simp

include coiso in
theorem rho_z_idem (c : W.B) : rhoPass A Pn (W.z c) * rhoPass A Pn (W.z c) = rhoPass A Pn (W.z c) := by
  simp only [Wedderburn.z, rho_sum, Finset.sum_mul_sum, rho_e_mul W coiso]
  simp

/-! ### Traces of the corners -/

variable (hρ : ∀ w, A.InNum w → A.ract Pn w = rhoPass A Pn w)
variable {Θ : Matrix (K × Y) (K × Y) ℂ} (hcomm : A.Commutes Pn Pn Θ)

include hρ in
theorem lact_rho_comm {x w : K → ℂ} (hw : A.InNum w) :
    A.lact x * rhoPass A Pn w = rhoPass A Pn w * A.lact x := by
  rw [← hρ w hw]
  exact A.lact_ract Pn x w

include hcomm in
theorem theta_lact {x : K → ℂ} (hx : A.InNum x) : Θ * A.lact x = A.lact x * Θ :=
  (hcomm.2 x hx).1

include hρ hcomm in
theorem theta_rho {w : K → ℂ} (hw : A.InNum w) : Θ * rhoPass A Pn w = rhoPass A Pn w * Θ := by
  rw [← hρ w hw]
  exact (hcomm.2 w hw).2

include coiso hρ hcomm in
/-- `tr(λ(e_b(i,i)) ρ(e_c(k,k)) Θ) = tr(λ(e_b(0,0)) ρ(e_c(0,0)) Θ)`. -/
theorem trace_corner (b c : W.B) (i : Fin (W.size b)) (k : Fin (W.size c)) :
    (A.lact (W.e b i i) * rhoPass A Pn (W.e c k k) * Θ).trace =
      (A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).trace := by
  set o := W.i0 b
  set o' := W.i0 c
  have Lii : A.lact (Y := Y) (W.e b i i) = A.lact (W.e b i o) * A.lact (W.e b o i) := by
    rw [lact_mul, W.mul_same]
  have L00 : A.lact (Y := Y) (W.e b o o) = A.lact (W.e b o i) * A.lact (W.e b i o) := by
    rw [lact_mul, W.mul_same]
  have Rkk : rhoPass A Pn (W.e c k k) = rhoPass A Pn (W.e c o' k) * rhoPass A Pn (W.e c k o') := by
    rw [rho_mul coiso, W.mul_same]
  have R00 : rhoPass A Pn (W.e c o' o') = rhoPass A Pn (W.e c k o') * rhoPass A Pn (W.e c o' k) := by
    rw [rho_mul coiso, W.mul_same]
  set a := A.lact (Y := Y) (W.e b i o)
  set a' := A.lact (Y := Y) (W.e b o i)
  set r := rhoPass A Pn (W.e c o' k)
  set r' := rhoPass A Pn (W.e c k o')
  set R := rhoPass A Pn (W.e c k k)
  set L := A.lact (Y := Y) (W.e b o o)
  have aR : a * R = R * a := lact_rho_comm hρ (W.inN c k k)
  have aΘ : Θ * a = a * Θ := theta_lact hcomm (W.inN b i o)
  have Lr : L * r' = r' * L := lact_rho_comm hρ (W.inN c k o')
  have rΘ : Θ * r = r * Θ := theta_rho hρ hcomm (W.inN c o' k)
  have LΘ : Θ * L = L * Θ := theta_lact hcomm (W.inN b o o)
  have Lr' : L * r = r * L := lact_rho_comm hρ (W.inN c o' k)
  have step1 : (A.lact (W.e b i i) * R * Θ).trace = (L * R * Θ).trace := by
    rw [Lii, L00]
    calc (a * a' * R * Θ).trace = (a * (a' * R * Θ)).trace := by simp only [Matrix.mul_assoc]
      _ = (a' * R * Θ * a).trace := Matrix.trace_mul_comm _ _
      _ = (a' * a * R * Θ).trace := by
          congr 1
          calc a' * R * Θ * a = a' * (R * (Θ * a)) := by simp only [Matrix.mul_assoc]
            _ = a' * (R * (a * Θ)) := by rw [aΘ]
            _ = a' * ((R * a) * Θ) := by rw [Matrix.mul_assoc R a Θ]
            _ = a' * ((a * R) * Θ) := by rw [aR]
            _ = a' * a * R * Θ := by simp only [Matrix.mul_assoc]
  rw [step1, Rkk, R00]
  calc (L * (r * r') * Θ).trace = ((L * r) * (r' * Θ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((r' * Θ) * (L * r)).trace := Matrix.trace_mul_comm _ _
    _ = (L * (r' * r) * Θ).trace := by
        congr 1
        calc r' * Θ * (L * r) = r' * ((Θ * L) * r) := by simp only [Matrix.mul_assoc]
          _ = r' * ((L * Θ) * r) := by rw [LΘ]
          _ = r' * (L * (Θ * r)) := by rw [Matrix.mul_assoc L Θ r]
          _ = r' * (L * (r * Θ)) := by rw [rΘ]
          _ = (r' * L) * r * Θ := by simp only [Matrix.mul_assoc]
          _ = (L * r') * r * Θ := by rw [Lr]
          _ = L * (r' * r) * Θ := by simp only [Matrix.mul_assoc]

/-! ### The part of a pair as the range of a projection -/

variable (Θidem : Θ * Θ = Θ)

/-- The projection `λ(z_b) ρ(z_c) Θ` onto the part of the pair `(b, c)`. -/
def pairProj (Pn : Matrix (Y × K) (K × Y) ℂ) (Θ : Matrix (K × Y) (K × Y) ℂ) (b c : W.B) :
    Matrix (K × Y) (K × Y) ℂ :=
  A.lact (W.z b) * rhoPass A Pn (W.z c) * Θ

include coiso hρ hcomm Θidem in
theorem pairProj_idem (b c : W.B) : pairProj W Pn Θ b c * pairProj W Pn Θ b c =
    pairProj W Pn Θ b c := by
  have lr := lact_rho_comm (Y := Y) hρ (x := W.z b) (z_inN W c)
  have tl := theta_lact hcomm (z_inN W b)
  have tr := theta_rho hρ hcomm (z_inN W c)
  have Li := lact_z_idem (Y := Y) W b
  have Ri := rho_z_idem W coiso c
  unfold pairProj
  set L := A.lact (Y := Y) (W.z b)
  set R := rhoPass A Pn (W.z c)
  calc L * R * Θ * (L * R * Θ) = L * L * (R * R) * (Θ * Θ) := by
        rw [show L * R * Θ * (L * R * Θ) = L * R * (Θ * L) * R * Θ by simp only [Matrix.mul_assoc],
          tl, show L * R * (L * Θ) * R * Θ = L * (R * L) * (Θ * R) * Θ by simp only [Matrix.mul_assoc],
          tr, ← lr]
        simp only [Matrix.mul_assoc]
    _ = L * R * Θ := by rw [Li, Ri, Θidem]

include coiso hρ hcomm Θidem in
theorem range_pairProj (b c : W.B) :
    LinearMap.range (pairProj W Pn Θ b c).mulVecLin =
      part A W Pn (LinearMap.range Θ.mulVecLin) b c := by
  have lr := lact_rho_comm (Y := Y) hρ (x := W.z b) (z_inN W c)
  have tl := theta_lact hcomm (z_inN W b)
  have tr := theta_rho hρ hcomm (z_inN W c)
  have Li := lact_z_idem (Y := Y) W b
  have Ri := rho_z_idem W coiso c
  have hR := hρ _ (z_inN W c)
  unfold pairProj
  set L := A.lact (Y := Y) (W.z b)
  set R := rhoPass A Pn (W.z c)
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    simp only [Matrix.mulVecLin_apply, pairProj]
    refine ⟨⟨⟨(L * R * Θ) *ᵥ w, ?_⟩, ?_⟩, ?_⟩
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [show Θ * (L * R * Θ) = L * R * Θ by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tl, Matrix.mul_assoc L Θ R, tr,
          ← Matrix.mul_assoc, Matrix.mul_assoc _ Θ Θ, Θidem]]
    · rw [SetLike.mem_coe, mem_fixSub, Matrix.mulVec_mulVec]
      rw [show L * (L * R * Θ) = L * R * Θ by simp only [← Matrix.mul_assoc, Li]]
    · rw [SetLike.mem_coe, mem_fixSub, hR, Matrix.mulVec_mulVec]
      rw [show R * (L * R * Θ) = L * R * Θ by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← lr, Matrix.mul_assoc L R R, Ri]]
  · rintro v ⟨⟨⟨w, hw⟩, hl⟩, hr⟩
    simp only [Matrix.mulVecLin_apply] at hw
    rw [SetLike.mem_coe, mem_fixSub] at hl
    rw [SetLike.mem_coe, mem_fixSub, hR] at hr
    refine ⟨v, ?_⟩
    simp only [Matrix.mulVecLin_apply, pairProj]
    have hv : Θ *ᵥ v = v := by rw [← hw, Matrix.mulVec_mulVec, Θidem]
    rw [← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec, hr, hl]

include coiso hρ hcomm Θidem in
/-- The trace of the projection onto the part of a pair is `s_b s_c` times the trace of the corner. -/
theorem trace_pairProj (b c : W.B) :
    (pairProj W Pn Θ b c).trace =
      (W.size b : ℂ) * W.size c *
        (A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).trace := by
  unfold pairProj
  simp only [Wedderburn.z, lact_sum, rho_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  simp only [trace_corner W coiso hρ hcomm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The rank of the corner `λ(e_b(0,0)) ρ(e_c(0,0)) Θ`: the number of times the pair `(b, c)` occurs. -/
def cornerRank (Pn : Matrix (Y × K) (K × Y) ℂ) (Θ : Matrix (K × Y) (K × Y) ℂ) (b c : W.B) : ℕ :=
  (A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).rank

include coiso hρ hcomm Θidem in
theorem cornerProj_idem (b c : W.B) :
    A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ *
        (A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ) =
      A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ := by
  have lr := lact_rho_comm (Y := Y) hρ (x := W.e b (W.i0 b) (W.i0 b)) (W.inN c (W.i0 c) (W.i0 c))
  have tl := theta_lact hcomm (W.inN b (W.i0 b) (W.i0 b))
  have tr := theta_rho hρ hcomm (W.inN c (W.i0 c) (W.i0 c))
  have Li : A.lact (Y := Y) (W.e b (W.i0 b) (W.i0 b)) * A.lact (W.e b (W.i0 b) (W.i0 b)) =
      A.lact (W.e b (W.i0 b) (W.i0 b)) := by rw [lact_mul, W.mul_same]
  have Ri : rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) =
      rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) := by rw [rho_mul coiso, W.mul_same]
  set L := A.lact (Y := Y) (W.e b (W.i0 b) (W.i0 b))
  set R := rhoPass A Pn (W.e c (W.i0 c) (W.i0 c))
  calc L * R * Θ * (L * R * Θ) = L * L * (R * R) * (Θ * Θ) := by
        rw [show L * R * Θ * (L * R * Θ) = L * R * (Θ * L) * R * Θ by simp only [Matrix.mul_assoc],
          tl, show L * R * (L * Θ) * R * Θ = L * (R * L) * (Θ * R) * Θ by simp only [Matrix.mul_assoc],
          tr, ← lr]
        simp only [Matrix.mul_assoc]
    _ = L * R * Θ := by rw [Li, Ri, Θidem]

include coiso hρ hcomm Θidem in
/-- **The dimension of the part of a pair is `s_b s_c` times the corner rank.** -/
theorem finrank_part (b c : W.B) :
    Module.finrank ℂ (part A W Pn (LinearMap.range Θ.mulVecLin) b c) =
      W.size b * W.size c * cornerRank W Pn Θ b c := by
  rw [← range_pairProj W coiso hρ hcomm Θidem]
  have h1 := SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (pairProj_idem W coiso hρ hcomm Θidem b c)
  have h2 := SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (cornerProj_idem W coiso hρ hcomm Θidem b c)
  rw [trace_pairProj W coiso hρ hcomm Θidem, h2] at h1
  have e : ((pairProj W Pn Θ b c).rank : ℂ) =
      ((W.size b * W.size c * cornerRank W Pn Θ b c : ℕ) : ℂ) := by
    rw [← h1]; push_cast; rfl
  rw [Matrix.finrank_range_mulVecLin]
  exact Nat.cast_injective e

include coiso hρ hcomm Θidem in
theorem pairMult_eq (b c : W.B) :
    pairMult A W Pn (LinearMap.range Θ.mulVecLin) b c = cornerRank W Pn Θ b c := by
  rw [pairMult, finrank_part W coiso hρ hcomm Θidem]
  have hb : (W.size b : ℚ) ≠ 0 := by exact_mod_cast (W.size_pos b).ne'
  have hc : (W.size c : ℚ) ≠ 0 := by exact_mod_cast (W.size_pos c).ne'
  push_cast
  field_simp

/-! ### The multiplicities of single summands -/

include iso coiso hρ hcomm Θidem in
/-- `tr(λ(e_b(0,0)) Θ) = ∑_c s_c m(b, c)`. -/
theorem trace_left_count (b : W.B) :
    (A.lact (W.e b (W.i0 b) (W.i0 b)) * Θ).trace =
      ∑ c, (W.size c : ℂ) * cornerRank W Pn Θ b c := by
  have hΘ : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = Θ := hcomm.1.1
  have e : A.lact (W.e b (W.i0 b) (W.i0 b)) * Θ =
      ∑ c, ∑ k, A.lact (W.e b (W.i0 b) (W.i0 b)) * rhoPass A Pn (W.e c k k) * Θ := by
    rw [← hΘ]
    conv_lhs => rw [← rho_unit iso coiso, ← sum_z W]
    simp only [Wedderburn.z, rho_sum, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    simp only [hΘ]
  rw [e]
  simp only [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have t := fun k => trace_corner W coiso hρ hcomm b c (W.i0 b) k
  simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (cornerProj_idem W coiso hρ hcomm Θidem b c)]
  rfl

include iso coiso hρ hcomm Θidem in
/-- `tr(ρ(e_c(0,0)) Θ) = ∑_b s_b m(b, c)`. -/
theorem trace_right_count (c : W.B) :
    (rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).trace =
      ∑ b, (W.size b : ℂ) * cornerRank W Pn Θ b c := by
  have hΘ : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ = Θ := hcomm.1.1
  have lr := lact_rho_comm (Y := Y) hρ (x := A.u) (W.inN c (W.i0 c) (W.i0 c))
  have e : rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ =
      ∑ b, ∑ i, A.lact (W.e b i i) * rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ := by
    simp only [← Finset.sum_mul, ← lact_sum]
    change _ = A.lact (∑ b, W.z b) * _ * Θ
    rw [sum_z W, lr, Matrix.mul_assoc, lact_unit, hΘ]
  rw [e]
  simp only [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have t := fun i => trace_corner W coiso hρ hcomm b c i (W.i0 c)
  simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [SymPlGH.Core.matrixIdempotent_trace_eq_rank _ (cornerProj_idem W coiso hρ hcomm Θidem b c)]
  rfl

/-! ### The traces of the multiplications by a corner unit -/

theorem trace_lmul_corner (b : W.B) :
    (leftMulM A.m (W.e b (W.i0 b) (W.i0 b))).trace = W.size b := by
  have idem : leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) = leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) := by rw [lmul_mul, W.mul_same]
  rw [SymPlGH.Core.matrixIdempotent_trace_eq_rank _ idem]
  congr 1
  have hrange : LinearMap.range (leftMulM A.m (W.e b (W.i0 b) (W.i0 b))).mulVecLin =
      Submodule.span ℂ (Set.range fun j => W.e b (W.i0 b) j) := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← A.leftMulM_O, ← Matrix.mulVec_mulVec]
      obtain ⟨cf, hcf⟩ := W.span (A.O *ᵥ w) (by
        unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem])
      rw [hcf]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, lmul_vec]
      refine Submodule.sum_mem _ fun b' _ => Submodule.sum_mem _ fun i _ =>
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      by_cases hb : b = b'
      · subst hb
        rw [e_mul]
        split_ifs
        · exact Submodule.subset_span ⟨j, rfl⟩
        · exact Submodule.zero_mem _
      · rw [W.mul_blk b b' _ _ _ _ hb]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      refine ⟨W.e b (W.i0 b) j, ?_⟩
      simp only [Matrix.mulVecLin_apply, lmul_vec]
      exact W.mul_same b _ _ j
  rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_eq_card, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => rightMulM A.m (W.e b j j) *ᵥ v) hg
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, rmul_vec, e_mul, Matrix.mulVec_zero] at h
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact (smul_eq_zero.mp h).resolve_right (W.ne _ _ _)

theorem trace_rmul_corner (c : W.B) :
    (rightMulM A.m (W.e c (W.i0 c) (W.i0 c))).trace = W.size c := by
  have idem : rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) = rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) := by
    rw [A.rightMulM_mul, W.mul_same]
  rw [SymPlGH.Core.matrixIdempotent_trace_eq_rank _ idem]
  congr 1
  have hrange : LinearMap.range (rightMulM A.m (W.e c (W.i0 c) (W.i0 c))).mulVecLin =
      Submodule.span ℂ (Set.range fun j => W.e c j (W.i0 c)) := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← A.rightMulM_O, ← Matrix.mulVec_mulVec]
      obtain ⟨cf, hcf⟩ := W.span (A.O *ᵥ w) (by
        unfold NumAlg.InNum; rw [Matrix.mulVec_mulVec, A.O_idem])
      rw [hcf]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, rmul_vec]
      refine Submodule.sum_mem _ fun c' _ => Submodule.sum_mem _ fun i _ =>
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      by_cases hc : c' = c
      · subst hc
        rw [e_mul]
        split_ifs
        · exact Submodule.subset_span ⟨i, rfl⟩
        · exact Submodule.zero_mem _
      · rw [W.mul_blk c' c _ _ _ _ hc]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      refine ⟨W.e c j (W.i0 c), ?_⟩
      simp only [Matrix.mulVecLin_apply, rmul_vec]
      exact W.mul_same c j _ _
  rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_span_eq_card, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => leftMulM A.m (W.e c j j) *ᵥ v) hg
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, lmul_vec, e_mul, Matrix.mulVec_zero] at h
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact (smul_eq_zero.mp h).resolve_right (W.ne _ _ _)

/-! ### The trace form -/

/-- `re tr(∑_x F_x ⊗ P_x) ≤ re tr(∑_x P_x)` for idempotents `P_x` and projections `F_x` of rank at
most one. -/
theorem trace_kron_sum_le' {X M Z : Type} [Fintype X] [Fintype M] [DecidableEq M] [Fintype Z]
    [DecidableEq Z] (P : X → Matrix M M ℂ) (F : X → Matrix Z Z ℂ)
    (Pidem : ∀ x, P x * P x = P x) (Fidem : ∀ x, F x * F x = F x) (Frank : ∀ x, (F x).rank ≤ 1) :
    ((∑ x, F x ⊗ₖ P x).trace).re ≤ ((∑ x, P x).trace).re := by
  have e : (∑ x, F x ⊗ₖ P x).trace = (∑ x, P x ⊗ₖ F x).trace := by
    simp only [Matrix.trace_sum, Matrix.trace_kronecker, mul_comm]
  rw [e]
  exact SymPlGH.Evaluation.Odd.Record.ComplexRecordData.trace_kron_sum_le P F Pidem Fidem Frank

variable {X X' : Type} [Fintype X] [Fintype X']

include iso coiso hρ in
/-- **The trace form of the bounds**: if `Θ = ∑_a rm(h_a) ⊗ Q_a` with `h_a` idempotents of `N` of
sum `1` and `Q_a` projections of rank at most one, then `tr(λ(e_b(0,0)) Θ) ≤ s_b`; if
`Π Θ Π^* = ∑_a Q'_a ⊗ lm(h'_a)` likewise, then `tr(ρ(e_c(0,0)) Θ) ≤ s_c`. -/
theorem traceForm_of_forms
    (h : X → K → ℂ) (Q : X → Matrix Y Y ℂ) (hN : ∀ a, A.InNum (h a))
    (hidem : ∀ a, A.mul (h a) (h a) = h a) (hsum : ∑ a, h a = A.u)
    (Qidem : ∀ a, Q a * Q a = Q a) (Qrank : ∀ a, (Q a).rank ≤ 1)
    (left : Θ = ∑ a, rightMulM A.m (h a) ⊗ₖ Q a)
    (h' : X' → K → ℂ) (Q' : X' → Matrix Y Y ℂ) (hN' : ∀ a, A.InNum (h' a))
    (hidem' : ∀ a, A.mul (h' a) (h' a) = h' a) (hsum' : ∑ a, h' a = A.u)
    (Qidem' : ∀ a, Q' a * Q' a = Q' a) (Qrank' : ∀ a, (Q' a).rank ≤ 1)
    (right : Pn * Θ * Pnᴴ = ∑ a, Q' a ⊗ₖ (leftMulM A.m (h' a) * A.O)) :
    (∀ b, ((A.lact (W.e b (W.i0 b) (W.i0 b)) * Θ).trace).re ≤ (W.size b : ℝ)) ∧
      (∀ c, ((A.ract Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).trace).re ≤ (W.size c : ℝ)) := by
  refine ⟨fun b => ?_, fun c => ?_⟩
  · have eidem : leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) = leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) := by rw [lmul_mul, W.mul_same]
    have split : A.lact (W.e b (W.i0 b) (W.i0 b)) * Θ = ∑ a, (leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * rightMulM A.m (h a)) ⊗ₖ Q a := by
      rw [left, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [NumAlg.lact, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [split]
    refine le_trans (SymPlGH.Evaluation.Odd.Record.ComplexRecordData.trace_kron_sum_le _ _
      (fun a => ?_) Qidem Qrank) (le_of_eq ?_)
    · calc leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * rightMulM A.m (h a) * (leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * rightMulM A.m (h a))
          = leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * (rightMulM A.m (h a) * leftMulM A.m (W.e b (W.i0 b) (W.i0 b))) * rightMulM A.m (h a) := by
            simp only [Matrix.mul_assoc]
        _ = leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * leftMulM A.m (W.e b (W.i0 b) (W.i0 b)) * (rightMulM A.m (h a) * rightMulM A.m (h a)) := by
            rw [A.rmul_lmul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [eidem, A.rightMulM_mul, hidem]
    · rw [← Matrix.mul_sum, ← rmul_sum, hsum, A.rmul_unit, A.leftMulM_O, trace_lmul_corner]
      simp
  · have eidem : rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) = rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) := by
      rw [A.rightMulM_mul, W.mul_same]
    rw [hρ (W.e c (W.i0 c) (W.i0 c)) (W.inN c _ _)]
    have tr : (rhoPass A Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).trace =
        (∑ a, Q' a ⊗ₖ (rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * leftMulM A.m (h' a))).trace := by
      rw [rhoPass, show Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m (W.e c (W.i0 c) (W.i0 c))) * Pn * Θ =
          Pnᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m (W.e c (W.i0 c) (W.i0 c))) * Pn * Θ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pn,
        right, Matrix.mul_sum]
      refine congrArg Matrix.trace (Finset.sum_congr rfl fun a _ => ?_)
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.leftMulM_O]
    rw [tr]
    refine le_trans (trace_kron_sum_le' _ _ (fun a => ?_) Qidem' Qrank') (le_of_eq ?_)
    · calc rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * leftMulM A.m (h' a) * (rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * leftMulM A.m (h' a))
          = rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * (leftMulM A.m (h' a) * rightMulM A.m (W.e c (W.i0 c) (W.i0 c))) * leftMulM A.m (h' a) := by
            simp only [Matrix.mul_assoc]
        _ = rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * rightMulM A.m (W.e c (W.i0 c) (W.i0 c)) * (leftMulM A.m (h' a) * leftMulM A.m (h' a)) := by
            rw [lmul_rmul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [eidem, lmul_mul, hidem']
    · rw [← Matrix.mul_sum, ← lmul_sum, hsum', lmul_unit_eq_O, A.rightMulM_O, trace_rmul_corner]
      simp

/-! ### Single numbered parts -/

include iso coiso hρ hcomm Θidem in
/-- **The multiplicities from the trace form** (the integer argument of Lemma 13.23): if a projection
`Θ` commuting with both actions has `tr(λ(e_b(0,0)) Θ) ≤ s_b` and `tr(ρ(e_c(0,0)) Θ) ≤ s_c` for all
summands, then its range is single. -/
theorem single_of_traceForm
    (tl : ∀ b, ((A.lact (W.e b (W.i0 b) (W.i0 b)) * Θ).trace).re ≤ (W.size b : ℝ))
    (tr : ∀ c, ((A.ract Pn (W.e c (W.i0 c) (W.i0 c)) * Θ).trace).re ≤ (W.size c : ℝ)) :
    IsSingle A W Pn (LinearMap.range Θ.mulVecLin) := by
  have pm := pairMult_eq W coiso hρ hcomm Θidem
  have hL : ∀ b, ∑ c, cornerRank W Pn Θ b c * W.size c ≤ W.size b := by
    intro b
    have t := tl b
    rw [trace_left_count W iso coiso hρ hcomm Θidem] at t
    have e : (∑ c, (W.size c : ℂ) * (cornerRank W Pn Θ b c : ℂ)) =
        ((∑ c, cornerRank W Pn Θ b c * W.size c : ℕ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e, Complex.natCast_re] at t
    exact_mod_cast t
  have hR : ∀ c, ∑ b, cornerRank W Pn Θ b c * W.size b ≤ W.size c := by
    intro c
    have t := tr c
    rw [hρ _ (W.inN c _ _), trace_right_count W iso coiso hρ hcomm Θidem] at t
    have e : (∑ b, (W.size b : ℂ) * (cornerRank W Pn Θ b c : ℂ)) =
        ((∑ b, cornerRank W Pn Θ b c * W.size b : ℕ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e, Complex.natCast_re] at t
    exact_mod_cast t
  obtain ⟨le1, col⟩ := SymPlGH.Evaluation.Odd.Record.ComplexRecordData.partialPerm_of_bounds
    (cornerRank W Pn Θ) W.size W.size_pos hL hR
  obtain ⟨-, row⟩ := SymPlGH.Evaluation.Odd.Record.ComplexRecordData.partialPerm_of_bounds
    (fun c b => cornerRank W Pn Θ b c) W.size W.size_pos hR hL
  set m := cornerRank W Pn Θ
  have one : ∀ b c, pairMult A W Pn (LinearMap.range Θ.mulVecLin) b c = 1 ↔ 0 < m b c := by
    intro b c
    rw [pm]
    constructor
    · intro e
      have : m b c = 1 := by exact_mod_cast e
      omega
    · intro e
      have : m b c = 1 := by have := le1 b c; omega
      rw [this]; norm_num
  refine ⟨fun b c => ?_, fun b c c' hc hc' => ?_, fun b b' c hb hb' => ?_, fun b c hbc => ?_⟩
  · rw [pm]
    rcases Nat.eq_zero_or_pos (m b c) with e | e
    · left; rw [e]; norm_num
    · right; have : m b c = 1 := by have := le1 b c; omega
      rw [this]; norm_num
  · exact row c c' b ((one b c).1 hc) ((one b c').1 hc')
  · exact col b b' c ((one b c).1 hb) ((one b' c).1 hb')
  · have pos := (one b c).1 hbc
    have r1 : m b c * W.size c ≤ W.size b :=
      le_trans (Finset.single_le_sum (f := fun c => m b c * W.size c) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)) (hL b)
    have r2 : m b c * W.size b ≤ W.size c :=
      le_trans (Finset.single_le_sum (f := fun b => m b c * W.size b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)) (hR c)
    have a1 : W.size c ≤ m b c * W.size c := Nat.le_mul_of_pos_left _ pos
    have a2 : W.size b ≤ m b c * W.size b := Nat.le_mul_of_pos_left _ pos
    omega

include iso coiso hρ hcomm Θidem in
/-- **A projection with rank-one forms on both sides has a single range** (the proof of Lemma
13.23): if `Θ` commutes with both actions, `Θ = ∑_a rm(h_a) ⊗ Q_a` and `Π Θ Π^* = ∑_a Q'_a ⊗ lm(h'_a)`
with `h_a`, `h'_a` idempotents of `N` of sum `1` and `Q_a`, `Q'_a` projections of rank at most one,
then the range of `Θ` is single. -/
theorem single_of_forms
    (h : X → K → ℂ) (Q : X → Matrix Y Y ℂ) (hN : ∀ a, A.InNum (h a))
    (hidem : ∀ a, A.mul (h a) (h a) = h a) (hsum : ∑ a, h a = A.u)
    (Qidem : ∀ a, Q a * Q a = Q a) (Qrank : ∀ a, (Q a).rank ≤ 1)
    (left : Θ = ∑ a, rightMulM A.m (h a) ⊗ₖ Q a)
    (h' : X' → K → ℂ) (Q' : X' → Matrix Y Y ℂ) (hN' : ∀ a, A.InNum (h' a))
    (hidem' : ∀ a, A.mul (h' a) (h' a) = h' a) (hsum' : ∑ a, h' a = A.u)
    (Qidem' : ∀ a, Q' a * Q' a = Q' a) (Qrank' : ∀ a, (Q' a).rank ≤ 1)
    (right : Pn * Θ * Pnᴴ = ∑ a, Q' a ⊗ₖ (leftMulM A.m (h' a) * A.O)) :
    IsSingle A W Pn (LinearMap.range Θ.mulVecLin) :=
  single_of_traceForm W iso coiso hρ hcomm Θidem
    (traceForm_of_forms W iso coiso hρ h Q hN hidem hsum Qidem Qrank left h' Q' hN' hidem' hsum'
      Qidem' Qrank' right).1
    (traceForm_of_forms W iso coiso hρ h Q hN hidem hsum Qidem Qrank left h' Q' hN' hidem' hsum'
      Qidem' Qrank' right).2

/-! ### Lemma 13.23 for a decomposition by a wire of a family -/

section Parts

variable {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **Lemma 13.23 (numbered parts are single).** Let the wire `L_i` decompose `Y` by projections
`Q_a = θ(e_a ⊗ ·)` of rank at most one, and let the decomposition be carried by projections `Q'_a` of
rank at most one, the numbered parts commuting with both actions. With a numbering adjoined, `N ⊗ Y`
is the orthogonal sum of the ranges of the projections `Θ_j` over the numbers `j`, and each range is
single for the simple summands of `N`: the multiplicity of every pair of summands is `0` or `1`,
each summand lies in at most one pair of multiplicity `1` on the left and at most one on the right,
and the two summands of such a pair have the same size. -/
theorem numberedParts_single (Wn : NumWires A ι X J)
    (L : ListPass A Wn id (fun _ => Equiv.refl _) (fun _ j => j) Y)
    (hρL : ∀ w, A.InNum w → A.ract L.Pn w = rhoPass A L.Pn w) (iw : ι)
    (θ : Matrix Y (X iw × Y) ℂ) (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) (rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1)
    (hΘ : ∀ j, A.Commutes L.Pn L.Pn (Wn.Theta θ j))
    (Q' : X iw → Matrix Y Y ℂ) (carried : Wn.IsCarried L.Pn θ Q') (rank' : ∀ a, (Q' a).rank ≤ 1) :
    ((∀ j, A.IsMap (Wn.Theta θ j)) ∧ (∀ j, (Wn.Theta θ j)ᴴ = Wn.Theta θ j) ∧
      (∀ j j', Wn.Theta θ j * Wn.Theta θ j' = if j = j' then Wn.Theta θ j else 0) ∧
      ∑ j, Wn.Theta θ j = A.O ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    ∀ j, IsSingle A W L.Pn (LinearMap.range (Wn.Theta θ j).mulVecLin) := by
  have parts := Wn.Theta_parts θ herm idem sum
  refine ⟨parts, fun j => ?_⟩
  obtain ⟨h', hh', hs', right⟩ := carried.2.2 j
  have Θidem : Wn.Theta θ j * Wn.Theta θ j = Wn.Theta θ j := by
    rw [parts.2.2.1 j j, if_pos rfl]
  exact single_of_forms W L.iso L.coiso hρL (hΘ j) Θidem (Wn.γ iw j) (NumWires.decQ θ)
    (Wn.inN iw j) (fun a => by rw [Wn.mul_same, if_pos rfl]) (Wn.sum_x iw j) idem rank rfl
    h' Q' (fun a => (hh' a).1) (fun a => (hh' a).2) hs' (fun a => (carried.1 a).2) rank' right

end Parts

end SymPlGH.Paper.StepsSingleParts
