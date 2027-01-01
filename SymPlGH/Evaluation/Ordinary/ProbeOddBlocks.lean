module

public import SymPlGH.Evaluation.Ordinary.ProbeGoodRow
public import SymPlGH.Evaluation.Ordinary.Supports
public import SymPlGH.Evaluation.Ordinary.SumReorder

/-!
# The odd passage of the probe in the coordinates of the pair

Lemma 17.7. The
passage of the probe over one strand has blocks `M_y(x)`: projections whose rows and columns resolve
the identity, the passage being unitary (`StrandFamily`). Over the pair its blocks are
`M_(p₂)(q₂) M_(p₁)(q₁)` (`StrandFamily.pwb`). The odd strand is presented on the pair by an
isometry `j` with `j e_x` supported on the first strand `x` (`OddChart`); the blocks of the odd
passage are `N_(yx) = Σ_(p,q) conj j(p, y) j(q, x) M_(p₂)(q₂) M_(p₁)(q₁)` (`StrandFamily.odd`).

* `N_(yx) M_y(a) = [a = x] N_(yx)` with no hypothesis (`odd_mul_M`, Lemma 17.7, the right balanced
  action).
* The row identity of a state `t = j g` of the pair gives `Σ_x g(x) N_(yx) = g(y) T` on the probe
  (`odd_row`).
* If the passage over the pair commutes with `j j*` on the probe (`RangeInvariant`), the odd
  passage is an isometry there: `Σ_y N_(yx')* N_(yx) = [x = x'] P` (`odd_col`).
* Each `N_(yx) = A_(yx) M_y(x)` with `A_(yx)` a compression of the unitary strand passage between
  unit vectors, a contraction (`one_sub_contraction`), so the isometry forces
  `N_(yx)* N_(yx) = M_y(x)` on the probe (`odd_gram`, Lemma 17.7: `P_(yx)` is the initial projection
  of `M_(yx)`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The blocks of a unitary passage over one strand on the range of a projection `P`**: the
blocks are projections commuting with `P`, orthogonal and resolving the identity along rows, and the
passage is an isometry (`Σ_y M_y(x')* M_y(x) = [x = x']`). -/
structure StrandFamily (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) where
  P : Matrix ι ι ℂ
  M : Fin n → Fin n → Matrix ι ι ℂ
  P_idem : P * P = P
  P_herm : Pᴴ = P
  M_idem : ∀ y x, M y x * M y x = M y x
  M_herm : ∀ y x, (M y x)ᴴ = M y x
  M_P : ∀ y x, M y x * P = P * M y x
  row_orth : ∀ y x z, x ≠ z → M y z * M y x = 0
  row_sum : ∀ y, ∑ x, M y x = 1
  col_unit : ∀ x x', ∑ y, M y x' * M y x = if x = x' then 1 else 0

/-- **A presentation of the odd strand on the pair**: an isometry with `j e_x` supported on the
first strand `x`. -/
structure OddChart {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) : Prop where
  supp : ∀ q x, q.1 ≠ x → J q x = 0
  iso : Jᴴ * J = 1

namespace StrandFamily

variable {n : ℕ} (S : StrandFamily ι n)

/-- The block of the passage over the pair: the first strand first. -/
def pwb (p q : Fin n × Fin n) : Matrix ι ι ℂ := S.M p.2 q.2 * S.M p.1 q.1

/-- The blocks of the odd passage presented by `J`. -/
def odd (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (y x : Fin n) : Matrix ι ι ℂ :=
  ∑ p, ∑ q, (star (J p y) * J q x) • S.pwb p q

/-- The blocks `M y z` in a fixed row are orthogonal idempotents. -/
theorem rowM (y z x : Fin n) : S.M y z * S.M y x = if z = x then S.M y x else 0 := by
  split_ifs with h
  · subst h; exact S.M_idem y z
  · exact S.row_orth y x z (Ne.symm h)

/-- The blocks `M y x` in a fixed column sum to the identity. -/
theorem col_sum (x : Fin n) : ∑ y, S.M y x = 1 := by
  have h := S.col_unit x x
  simp only [ite_true, S.M_idem] at h
  exact h

/-- The pair blocks commute with the probe projection. -/
theorem pwb_P (p q : Fin n × Fin n) : S.pwb p q * S.P = S.P * S.pwb p q := by
  unfold pwb
  rw [Matrix.mul_assoc, S.M_P, ← Matrix.mul_assoc, S.M_P, Matrix.mul_assoc]

/-- The adjoint of a pair block is the product of the blocks of its two coordinates. -/
theorem pwb_herm (p q : Fin n × Fin n) : (S.pwb p q)ᴴ = S.M p.1 q.1 * S.M p.2 q.2 := by
  unfold pwb
  rw [conjTranspose_mul, S.M_herm, S.M_herm]

/-- The passage over the pair is an isometry. -/
theorem pwb_col (q q' : Fin n × Fin n) :
    ∑ p, (S.pwb p q')ᴴ * S.pwb p q = if q = q' then 1 else 0 := by
  have e : ∀ p : Fin n × Fin n, (S.pwb p q')ᴴ * S.pwb p q =
      S.M p.1 q'.1 * (S.M p.2 q'.2 * S.M p.2 q.2) * S.M p.1 q.1 := fun p => by
    rw [pwb_herm]; unfold pwb; simp only [Matrix.mul_assoc]
  simp only [e]
  rw [Fintype.sum_prod_type]
  have inner : ∀ p₁, ∑ p₂, S.M p₁ q'.1 * (S.M p₂ q'.2 * S.M p₂ q.2) * S.M p₁ q.1 =
      if q.2 = q'.2 then S.M p₁ q'.1 * S.M p₁ q.1 else 0 := by
    intro p₁
    rw [← Finset.sum_mul, ← Finset.mul_sum, S.col_unit]
    split_ifs <;> simp
  simp only [inner]
  by_cases h2 : q.2 = q'.2
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    rw [S.col_unit]
    by_cases h1 : q.1 = q'.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true (Prod.ext h1 h2))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (congrArg Prod.fst h)))]
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false h2), Finset.sum_const_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 (congrArg Prod.snd h)))]

/-- The odd passage blocks commute with the probe projection. -/
theorem odd_P (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (y x : Fin n) :
    S.odd J y x * S.P = S.P * S.odd J y x := by
  unfold odd
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, S.pwb_P]

variable {J : Matrix (Fin n × Fin n) (Fin n) ℂ}

/-- **Lemma 17.7**: `N_(yx) M_y(a) = [a = x] N_(yx)`. -/
theorem odd_mul_M (hJ : OddChart J) (y x a : Fin n) :
    S.odd J y x * S.M y a = if a = x then S.odd J y x else 0 := by
  have term : ∀ p q : Fin n × Fin n, ((star (J p y) * J q x) • S.pwb p q) * S.M y a =
      if a = x then (star (J p y) * J q x) • S.pwb p q else 0 := by
    intro p q
    by_cases hc : star (J p y) * J q x = 0
    · rw [hc, zero_smul, Matrix.zero_mul]; split_ifs <;> rfl
    · have hp : p.1 = y := by
        by_contra hp
        exact hc (by rw [hJ.supp p y hp, star_zero, zero_mul])
      have hq : q.1 = x := by
        by_contra hq
        exact hc (by rw [hJ.supp q x hq, mul_zero])
      rw [Matrix.smul_mul]
      unfold pwb
      rw [hp, hq, Matrix.mul_assoc]
      by_cases hax : a = x
      · subst hax; rw [S.M_idem, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · rw [S.row_orth y a x hax, ite_eq_right_of_eq_false _ _ (eq_false hax), Matrix.mul_zero, smul_zero]
  unfold odd
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul, term]
  split_ifs <;> simp

/-- **The row identity of the odd passage**: for a state `t = J g` of the pair with
`Σ_q t(q) M_(p₂)(q₂) M_(p₁)(q₁) P = t(p) A P`, `Σ_x g(x) N_(yx) P = g(y) A P`. -/
theorem odd_row (hJ : OddChart J) {t : Fin n × Fin n → ℂ} {g : Fin n → ℂ}
    (ht : ∀ p, t p = ∑ x, J p x * g x) {A : Matrix ι ι ℂ}
    (h : ∀ p, ∑ q, t q • (S.pwb p q * S.P) = t p • (A * S.P)) (y : Fin n) :
    ∑ x, g x • (S.odd J y x * S.P) = g y • (A * S.P) := by
  have hsum : ∑ p, star (J p y) • ∑ q, t q • (S.pwb p q * S.P) =
      ∑ p, star (J p y) • (t p • (A * S.P)) := Finset.sum_congr rfl fun p _ => by rw [h p]
  have lhs : ∑ p, star (J p y) • ∑ q, t q • (S.pwb p q * S.P) =
      ∑ x, g x • (S.odd J y x * S.P) := by
    have e1 : ∑ p, star (J p y) • ∑ q, t q • (S.pwb p q * S.P) =
        ∑ p, ∑ q, ∑ x, (star (J p y) * (J q x * g x)) • (S.pwb p q * S.P) := by
      simp only [ht, Finset.smul_sum, Finset.sum_smul, smul_smul]
    have e2 : ∑ x, g x • (S.odd J y x * S.P) =
        ∑ x, ∑ p, ∑ q, (g x * (star (J p y) * J q x)) • (S.pwb p q * S.P) := by
      simp only [odd, Finset.sum_mul, Finset.smul_sum, smul_smul, Matrix.smul_mul]
    rw [e1, e2, sum3_rot]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ring
  have coef : ∑ p, star (J p y) * t p = g y := by
    have e := congrFun (congrFun hJ.iso y) y
    simp only [ht, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ x, ∑ p, star (J p y) * (J p x * g x) = (if y = x then 1 else 0) * g x := fun x => by
      have ex := congrFun (congrFun hJ.iso y) x
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at ex
      rw [← ex, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← lhs, hsum]
  simp only [smul_smul]
  rw [← Finset.sum_smul, coef]

/-- **The passage over the pair commutes with the range projection `J J*` on the probe.** -/
def RangeInvariant (J : Matrix (Fin n × Fin n) (Fin n) ℂ) : Prop :=
  ∀ p q', ∑ q, (J * Jᴴ) q q' • (S.pwb p q * S.P) = ∑ p', (J * Jᴴ) p p' • (S.pwb p' q' * S.P)

/-- The column of `J e_x` passed over the pair. -/
def oddCol (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (x : Fin n) (p : Fin n × Fin n) : Matrix ι ι ℂ :=
  ∑ q, J q x • (S.pwb p q * S.P)

/-- For an odd chart with invariant range, the odd column at `x` is the chart-weighted sum of the
    odd blocks followed by `P`. -/
theorem oddCol_eq (hJ : OddChart J) (hinv : S.RangeInvariant J) (x : Fin n) (p : Fin n × Fin n) :
    S.oddCol J x p = ∑ y, J p y • (S.odd J y x * S.P) := by
  have hJJJ : J * Jᴴ * J = J := by rw [Matrix.mul_assoc, hJ.iso, Matrix.mul_one]
  have hJJ : ∀ q, J q x = ∑ q', (J * Jᴴ) q q' * J q' x := fun q => by
    have := congrFun (congrFun hJJJ q) x
    rw [Matrix.mul_apply] at this
    exact this.symm
  unfold oddCol
  calc ∑ q, J q x • (S.pwb p q * S.P)
      = ∑ q', J q' x • ∑ q, (J * Jᴴ) q q' • (S.pwb p q * S.P) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hJJ q, Finset.sum_smul]
        exact Finset.sum_congr rfl fun q' _ => by rw [mul_comm]
    _ = ∑ q', J q' x • ∑ p', (J * Jᴴ) p p' • (S.pwb p' q' * S.P) := by
        simp only [hinv p]
    _ = ∑ y, J p y • (S.odd J y x * S.P) := by
        have e1 : ∑ q', J q' x • ∑ p', (J * Jᴴ) p p' • (S.pwb p' q' * S.P) =
            ∑ q', ∑ p', ∑ y, (J q' x * (J p y * star (J p' y))) • (S.pwb p' q' * S.P) := by
          simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        have e2 : ∑ y, J p y • (S.odd J y x * S.P) =
            ∑ y, ∑ p', ∑ q', (J p y * (star (J p' y) * J q' x)) • (S.pwb p' q' * S.P) := by
          simp only [odd, Finset.sum_mul, Finset.smul_sum, smul_smul, Matrix.smul_mul]
        rw [e1, e2, sum3_rev]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p' _ =>
          Finset.sum_congr rfl fun q' _ => ?_
        congr 1
        ring

/-- **The odd passage is an isometry on the probe** (unitarity of `c_X` on its columns). -/
theorem odd_col (hJ : OddChart J) (hinv : S.RangeInvariant J) (x x' : Fin n) :
    ∑ y, (S.odd J y x')ᴴ * (S.odd J y x * S.P) = if x = x' then S.P else 0 := by
  -- the Gram of the passed columns, computed twice
  have G1 : ∑ p, (S.oddCol J x' p)ᴴ * S.oddCol J x p = if x = x' then S.P else 0 := by
    unfold oddCol
    have e : ∀ p, (∑ q', J q' x' • (S.pwb p q' * S.P))ᴴ * ∑ q, J q x • (S.pwb p q * S.P) =
        ∑ q', ∑ q, (star (J q' x') * J q x) • (S.P * ((S.pwb p q')ᴴ * S.pwb p q) * S.P) := by
      intro p
      rw [conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [conjTranspose_smul, conjTranspose_mul, S.P_herm, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      simp only [Matrix.mul_assoc]
    simp only [e]
    rw [Finset.sum_comm]
    have e2 : ∀ q', ∑ p, ∑ q, (star (J q' x') * J q x) • (S.P * ((S.pwb p q')ᴴ * S.pwb p q) * S.P) =
        ∑ q, (star (J q' x') * J q x) • (S.P * (if q = q' then 1 else 0) * S.P) := fun q' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, S.pwb_col]
    simp only [e2]
    have e3 : ∀ q', ∑ q, (star (J q' x') * J q x) • (S.P * (if q = q' then 1 else 0) * S.P) =
        (star (J q' x') * J q' x) • S.P := fun q' => by
      rw [Finset.sum_eq_single q']
      · simp [S.P_idem]
      · intro q _ hq; simp [hq]
      · simp
    simp only [e3, ← Finset.sum_smul]
    have hiso := congrFun (congrFun hJ.iso x') x
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hiso
    rw [hiso]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have G2 : ∑ p, (S.oddCol J x' p)ᴴ * S.oddCol J x p =
      ∑ y, (S.odd J y x')ᴴ * (S.odd J y x * S.P) := by
    simp only [S.oddCol_eq hJ hinv]
    have e : ∀ p, (∑ y, J p y • (S.odd J y x' * S.P))ᴴ * ∑ y', J p y' • (S.odd J y' x * S.P) =
        ∑ y, ∑ y', (star (J p y) * J p y') • ((S.odd J y x')ᴴ * (S.odd J y' x * S.P)) := by
      intro p
      rw [conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [conjTranspose_smul, conjTranspose_mul, S.P_herm, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      have hH : S.P * (S.odd J y x')ᴴ = (S.odd J y x')ᴴ * S.P := by
        have := congrArg conjTranspose (S.odd_P J y x')
        rw [conjTranspose_mul, conjTranspose_mul, S.P_herm] at this
        exact this
      rw [hH, Matrix.mul_assoc, ← Matrix.mul_assoc S.P, ← S.odd_P, Matrix.mul_assoc, S.P_idem]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    have hiso : ∀ y', ∑ p, star (J p y) * J p y' = if y = y' then 1 else 0 := fun y' => by
      have := congrFun (congrFun hJ.iso y) y'
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
    simp only [← Finset.sum_smul, hiso, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [← G2, G1]

/-- The odd block as the strand block followed by a compression `A_(kx)`. -/
def oddA (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (k x : Fin n) : Matrix ι ι ℂ :=
  ∑ p₂, ∑ q₂, (star (J (k, p₂) k) * J (x, q₂) x) • S.M p₂ q₂

/-- For an odd chart, the odd block is its `A` part times the control block. -/
theorem odd_eq_A (hJ : OddChart J) (k x : Fin n) : S.odd J k x = S.oddA J k x * S.M k x := by
  unfold odd oddA pwb
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Matrix.smul_mul]
    · intro q₁ _ hq
      refine Finset.sum_eq_zero fun q₂ _ => ?_
      rw [hJ.supp (q₁, q₂) x hq, mul_zero, zero_smul]
    · simp
  · intro p₁ _ hp
    refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q _ => ?_
    rw [hJ.supp (p₁, p₂) k hp, star_zero, zero_mul, zero_smul]
  · simp

/-- **The compression between unit vectors is a contraction**: `1 - A* A = Σ_p Y_p* Y_p` with
`Y_p = B_p - α(p) A`, `B_p = Σ_q β(q) M_p(q)`, `A = Σ_p conj α(p) B_p`. -/
theorem one_sub_contraction {α β : Fin n → ℂ} (hα : ∑ p, star (α p) * α p = 1)
    (hβ : ∑ q, star (β q) * β q = 1) :
    (1 : Matrix ι ι ℂ) - (∑ p, ∑ q, (star (α p) * β q) • S.M p q)ᴴ *
        (∑ p, ∑ q, (star (α p) * β q) • S.M p q) =
      ∑ p, (∑ q, β q • S.M p q - α p • ∑ p', ∑ q, (star (α p') * β q) • S.M p' q)ᴴ *
        (∑ q, β q • S.M p q - α p • ∑ p', ∑ q, (star (α p') * β q) • S.M p' q) := by
  set A := ∑ p, ∑ q, (star (α p) * β q) • S.M p q with hA
  set B : Fin n → Matrix ι ι ℂ := fun p => ∑ q, β q • S.M p q with hB
  have hAB : A = ∑ p, star (α p) • B p := by
    simp only [hA, hB, Finset.smul_sum, smul_smul]
  have hBB : ∑ p, (B p)ᴴ * B p = 1 := by
    have e : ∀ p, (B p)ᴴ * B p = ∑ q', ∑ q, (star (β q') * β q) • (S.M p q' * S.M p q) := fun p => by
      simp only [hB, conjTranspose_sum, conjTranspose_smul, S.M_herm, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
    simp only [e]
    rw [Finset.sum_comm]
    have e2 : ∀ q', ∑ p, ∑ q, (star (β q') * β q) • (S.M p q' * S.M p q) =
        (star (β q') * β q') • (1 : Matrix ι ι ℂ) := fun q' => by
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, S.col_unit]
      rw [Finset.sum_eq_single q']
      · simp
      · intro q _ hq; simp [hq]
      · simp
    simp only [e2, ← Finset.sum_smul, hβ, one_smul]
  have hBA : ∑ p, α p • (B p)ᴴ = Aᴴ := by
    rw [hAB, conjTranspose_sum]
    simp only [conjTranspose_smul, star_star]
  have expand : ∀ p, (B p - α p • A)ᴴ * (B p - α p • A) =
      (B p)ᴴ * B p - α p • ((B p)ᴴ * A) - star (α p) • (Aᴴ * B p) +
        (star (α p) * α p) • (Aᴴ * A) := fun p => by
    rw [conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    abel
  change 1 - Aᴴ * A = ∑ p, (B p - α p • A)ᴴ * (B p - α p • A)
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, hBB, hα,
    one_smul]
  have h1 : ∑ p, α p • ((B p)ᴴ * A) = Aᴴ * A := by
    rw [← hBA, Finset.sum_mul]
    simp only [Matrix.smul_mul]
  have h2 : ∑ p, star (α p) • (Aᴴ * B p) = Aᴴ * A := by
    calc ∑ p, star (α p) • (Aᴴ * B p) = Aᴴ * ∑ p, star (α p) • B p := by
          rw [Finset.mul_sum]; simp only [Matrix.mul_smul]
      _ = Aᴴ * A := by rw [← hAB]
  rw [h1, h2]
  abel

/-- **Lemma 17.7, the initial projection**: if the odd passage is an isometry on the probe, then
`N_(kx)* N_(kx) = M_k(x)` there. -/
theorem odd_gram (hJ : OddChart J) (hinv : S.RangeInvariant J) (k x : Fin n) :
    (S.odd J k x)ᴴ * (S.odd J k x * S.P) = S.M k x * S.P := by
  have hα : ∀ k, ∑ p, star (J (k, p) k) * J (k, p) k = 1 := fun k => by
    have := congrFun (congrFun hJ.iso k) k
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ite_true] at this
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k] at this
    · exact this
    · intro b _ hb
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hJ.supp (b, p) k hb, mul_zero]
    · simp
  -- the defects `Y_p M_k(x) P`
  let Y : Fin n → Fin n → Matrix ι ι ℂ := fun k p =>
    (∑ q, J (x, q) x • S.M p q - J (k, p) k • S.oddA J k x) * S.M k x * S.P
  have hdef : ∀ k, S.M k x * S.P - (S.odd J k x)ᴴ * (S.odd J k x * S.P) =
      ∑ p, (Y k p)ᴴ * Y k p := by
    intro k
    have hc := S.one_sub_contraction (α := fun p => J (k, p) k) (β := fun q => J (x, q) x)
      (hα k) (hα x)
    have hA : (∑ p, ∑ q, (star (J (k, p) k) * J (x, q) x) • S.M p q) = S.oddA J k x := rfl
    rw [hA] at hc
    have hYc : ∀ p, (Y k p)ᴴ * Y k p = S.P * S.M k x *
        ((∑ q, J (x, q) x • S.M p q - J (k, p) k • S.oddA J k x)ᴴ *
          (∑ q, J (x, q) x • S.M p q - J (k, p) k • S.oddA J k x)) * S.M k x * S.P := by
      intro p
      simp only [Y, conjTranspose_mul, S.P_herm, S.M_herm, Matrix.mul_assoc]
    have hAP : S.oddA J k x * S.P = S.P * S.oddA J k x := by
      unfold oddA
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, S.M_P]
    have hAsP : S.P * (S.oddA J k x)ᴴ = (S.oddA J k x)ᴴ * S.P := by
      have := congrArg conjTranspose hAP
      rw [conjTranspose_mul, conjTranspose_mul, S.P_herm] at this
      exact this
    have hPMP : S.P * (S.M k x * S.P) = S.M k x * S.P := by
      rw [← Matrix.mul_assoc, ← S.M_P, Matrix.mul_assoc, S.P_idem]
    have hsum : ∑ p, (Y k p)ᴴ * Y k p =
        S.P * S.M k x * (1 - (S.oddA J k x)ᴴ * S.oddA J k x) * S.M k x * S.P := by
      simp only [hYc, ← Finset.sum_mul, ← Finset.mul_sum, ← hc]
    rw [hsum, S.odd_eq_A hJ, conjTranspose_mul, S.M_herm]
    have r1 : S.P * S.M k x * (1 - (S.oddA J k x)ᴴ * S.oddA J k x) * S.M k x * S.P =
        S.P * (S.M k x * (S.M k x * S.P)) -
          S.P * (S.M k x * ((S.oddA J k x)ᴴ * (S.oddA J k x * (S.M k x * S.P)))) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have r2 : S.P * (S.M k x * (S.M k x * S.P)) = S.M k x * S.P := by
      rw [← Matrix.mul_assoc (S.M k x), S.M_idem, hPMP]
    have r3 : S.P * (S.M k x * ((S.oddA J k x)ᴴ * (S.oddA J k x * (S.M k x * S.P)))) =
        S.M k x * ((S.oddA J k x)ᴴ * (S.oddA J k x * (S.M k x * S.P))) := by
      rw [← Matrix.mul_assoc S.P, ← S.M_P, Matrix.mul_assoc, ← Matrix.mul_assoc S.P, hAsP,
        Matrix.mul_assoc, ← Matrix.mul_assoc S.P, ← hAP, Matrix.mul_assoc, hPMP]
    rw [r1, r2, r3]
    simp only [Matrix.mul_assoc]
  have total : ∑ k, (S.M k x * S.P - (S.odd J k x)ᴴ * (S.odd J k x * S.P)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, S.col_sum, Matrix.one_mul, S.odd_col hJ hinv x x,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), sub_self]
  have grams : ∑ kp ∈ (Finset.univ : Finset (Fin n × Fin n)), (Y kp.1 kp.2)ᴴ * Y kp.1 kp.2 = 0 := by
    rw [← total, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => (hdef k).symm
  have zero := eq_zero_of_sum_gram _ (fun kp : Fin n × Fin n => Y kp.1 kp.2) grams
  have hk := hdef k
  simp only [fun p => zero (k, p) (Finset.mem_univ _), conjTranspose_zero, Matrix.zero_mul,
    Finset.sum_const_zero] at hk
  exact (sub_eq_zero.mp hk).symm

end StrandFamily

end SymPlGH.Evaluation.Ordinary
