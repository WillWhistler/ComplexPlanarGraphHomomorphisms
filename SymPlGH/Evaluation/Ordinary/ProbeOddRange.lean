module

public import SymPlGH.Evaluation.Ordinary.ProbeOddBlocks
public import SymPlGH.Evaluation.Ordinary.ProbeTheta
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# The two supports of the odd passage agree on the probe

Lemma 17.7, in the coordinates of the
pair. `P_(yx)` are the strand blocks, `Q_(yx) = N_(yx) N_(yx)*` the final projections of the odd
blocks.

* **The test** (`proj_eq_of_good`). Take two families of projections resolving the identity along
  rows. Suppose the closed operator `B = Σ P_(yx) Q_(yx) P_(yx)` satisfies `B² = q B`, and one row
  has `P Q P = P` on each block. Then `Q = P`. As in the two-control test, `B` is positive, and the
  good row makes it invertible, so `B = q I`; then `P ≤ Q` block by block, and the rows sum to
  the identity, so `Q = P`.
  - The operator is `Σ P Q P`, not the `Σ P Q` of the text, so it is positive with no
    commutation of `P` and `Q`, and the finite type of the controlled compression is not needed.
* **On the probe** (`StrandFamily.odd_range`). Compress to the range of the probe by an isometry
  onto it (`exists_isometry_of_projection`). Then, if the passage over the pair commutes with
  `j j*`, the odd passage on the probe is unitary (`odd_rows`). With one row of the reference field
  good and the finite type of `(Σ M_y(x) N_(yx) N_(yx)* M_y(x)) P` on the probe, this gives
  `N_(yx) N_(yx)* = M_y(x)` on the probe (Section 17).
* **Rows of the reference field** (`odd_range_of_fixed`). A row `y` with `f(y) ≠ 0` of a field
  moved trivially, `Σ_x f(x) N_(yx) = f(y)` on the probe, is good: there
  `N_(yx) = (f(y)/f(x)) M_y(x)`, and the initial projection is `M_y(x)`.
* **Rows of a second field** (`good_of_odd_range`). On a row `y` with `g(y) ≠ 0` of a state whose
  transport `T` satisfies `Σ_x g(x) N_(yx) = g(y) T` on the probe,
  `T M_y(x) = (g(x)/g(y)) N_(yx)`. Once `N N* = M` on the row, the row is good for the two-control
  test of `T` (Section 17).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Matrix ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Test

variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}

/-- **The two-projection test.** -/
theorem proj_eq_of_good (P Q : Fin n → Fin n → Matrix E E ℂ)
    (hP : ∀ y x, IsOrthProjection (P y x)) (rowP : ∀ y, ∑ x, P y x = 1)
    (hQ : ∀ y x, IsOrthProjection (Q y x)) (rowQ : ∀ y, ∑ x, Q y x = 1)
    (hB : (∑ y, ∑ x, P y x * Q y x * P y x) * (∑ y, ∑ x, P y x * Q y x * P y x) =
      (n : ℂ) • ∑ y, ∑ x, P y x * Q y x * P y x)
    (y₀ : Fin n) (good : ∀ x, P y₀ x * Q y₀ x * P y₀ x = P y₀ x) (y x : Fin n) :
    Q y x = P y x := by
  set B := ∑ y, ∑ x, P y x * Q y x * P y x with hBdef
  have hq : (n : ℂ) ≠ 0 := by
    have : 0 < n := Fin.pos y₀
    exact_mod_cast this.ne'
  have term : ∀ y x, P y x * Q y x * P y x = (P y x * Q y x) * (P y x * Q y x)ᴴ := fun y x => by
    rw [conjTranspose_mul, (hP y x).hermitian, (hQ y x).hermitian]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q y x) (Q y x), (hQ y x).idempotent]
  set R := (1 : Matrix E E ℂ) - (n : ℂ)⁻¹ • B with hR
  have hBR : B * R = 0 := by
    rw [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hB, smul_smul, inv_mul_cancel₀ hq,
      one_smul, sub_self]
  have hsum : ∑ p : Fin n × Fin n, (Rᴴ * (P p.1 p.2 * Q p.1 p.2)) *
      (Rᴴ * (P p.1 p.2 * Q p.1 p.2))ᴴ = 0 := by
    have h0 : Rᴴ * B * R = 0 := by rw [Matrix.mul_assoc, hBR, Matrix.mul_zero]
    rw [← h0, Fintype.sum_prod_type, hBdef, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    first | rw [term, conjTranspose_mul, conjTranspose_conjTranspose] | (rw [term]; dsimp only; rw [conjTranspose_mul, conjTranspose_conjTranspose])
    simp only [Matrix.mul_assoc]
  have hY : ∀ y x, P y x * Q y x * P y x * R = 0 := by
    intro y x
    have h := eq_zero_of_sum_mul_conjTranspose _ hsum (y, x)
    have h2 := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h2
    first | rw [term, Matrix.mul_assoc, h2, Matrix.mul_zero] | (rw [term]; dsimp only; rw [Matrix.mul_assoc, h2, Matrix.mul_zero])
  have hR0 : R = 0 := by
    calc R = ∑ x, P y₀ x * R := by first | rw [← Finset.sum_mul, rowP, Matrix.one_mul] | (rw [← Finset.sum_mul, rowP]; dsimp only; rw [Matrix.one_mul])
      _ = ∑ x, P y₀ x * Q y₀ x * P y₀ x * R := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [good x]
      _ = 0 := Finset.sum_eq_zero fun x _ => hY y₀ x
  have hBq : B = (n : ℂ) • (1 : Matrix E E ℂ) := by
    have h := sub_eq_zero.mp hR0
    calc B = (n : ℂ) • ((n : ℂ)⁻¹ • B) := by rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
      _ = _ := by rw [← h]
  -- `P ≤ Q`
  let Z : Fin n × Fin n → Matrix E E ℂ := fun p => P p.1 p.2 * (1 - Q p.1 p.2)
  have hZZ : ∀ p : Fin n × Fin n, Z p * (Z p)ᴴ = P p.1 p.2 - P p.1 p.2 * Q p.1 p.2 * P p.1 p.2 := by
    intro p
    have hc : (1 - Q p.1 p.2) * (1 - Q p.1 p.2) = 1 - Q p.1 p.2 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, (hQ p.1 p.2).idempotent, sub_self, sub_zero]
    simp only [Z]
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, (hQ p.1 p.2).hermitian,
      (hP p.1 p.2).hermitian]
    calc P p.1 p.2 * (1 - Q p.1 p.2) * ((1 - Q p.1 p.2) * P p.1 p.2)
        = P p.1 p.2 * ((1 - Q p.1 p.2) * (1 - Q p.1 p.2)) * P p.1 p.2 := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, (hP p.1 p.2).idempotent]
  have hsumZ : ∑ p : Fin n × Fin n, Z p * (Z p)ᴴ = 0 := by
    simp only [hZZ]
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [show ∑ y, ∑ x, P y x * Q y x * P y x = B from rfl, hBq]
    simp only [rowP, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, sub_self]
  have hPQ : ∀ y x, P y x = P y x * Q y x := by
    intro y x
    have h := eq_zero_of_sum_mul_conjTranspose Z hsumZ (y, x)
    simp only [Z, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h
  have hQP : ∀ y x, Q y x * P y x = P y x := by
    intro y x
    have := congrArg conjTranspose (hPQ y x)
    rw [conjTranspose_mul, (hP y x).hermitian, (hQ y x).hermitian] at this
    exact this.symm
  -- `Q - P` are projections summing to zero along a row
  let W : Fin n → Matrix E E ℂ := fun x => Q y x - P y x
  have hWW : ∀ x, W x * (W x)ᴴ = W x := by
    intro x
    simp only [W]
    rw [conjTranspose_sub, (hQ y x).hermitian, (hP y x).hermitian, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, (hQ y x).idempotent, hQP, ← hPQ, (hP y x).idempotent]
    abel
  have hsumW : ∑ x, W x * (W x)ᴴ = 0 := by
    simp only [hWW, W, Finset.sum_sub_distrib, rowQ, rowP, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_mul_conjTranspose W hsumW x)

end Test

section Compress

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- **Finite power rays pass to a compression** by an isometry whose range projection commutes with
the operator. -/
theorem finitePowerRays_compress {H : Matrix ι ι ℂ} (hH : FinitePowerRays H)
    (Vm : Matrix ι (Fin r) ℂ) (iso : Vmᴴ * Vm = 1) (comm : H * (Vm * Vmᴴ) = Vm * Vmᴴ * H) :
    FinitePowerRays (Vmᴴ * H * Vm) := by
  have pw : ∀ k : ℕ, (Vmᴴ * H * Vm) ^ (k + 1) = Vmᴴ * H ^ (k + 1) * Vm := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      have hc : ∀ j : ℕ, H ^ j * (Vm * Vmᴴ) = Vm * Vmᴴ * H ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ, Matrix.mul_assoc, comm, ← Matrix.mul_assoc, ihj, Matrix.mul_assoc]
      calc Vmᴴ * H ^ (k + 1) * Vm * (Vmᴴ * H * Vm)
          = Vmᴴ * (H ^ (k + 1) * (Vm * Vmᴴ)) * H * Vm := by simp only [Matrix.mul_assoc]
        _ = Vmᴴ * (Vm * Vmᴴ * H ^ (k + 1)) * H * Vm := by rw [hc]
        _ = (Vmᴴ * Vm) * Vmᴴ * (H ^ (k + 1) * H) * Vm := by simp only [Matrix.mul_assoc]
        _ = Vmᴴ * (H ^ (k + 1) * H) * Vm := by rw [iso, Matrix.one_mul]
  let Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun Y => Vmᴴ * Y * Vm
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  unfold FinitePowerRays at *
  refine (hH.image (fun R => R.map Ψ)).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨projectiveRay ℂ (H ^ (k + 1)), ⟨k, rfl⟩, ?_⟩
  dsimp only
  rw [pw]
  simp only [projectiveRay]
  rw [Submodule.map_span, Set.image_singleton]
  rfl

end Compress

namespace StrandFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (S : StrandFamily ι n)
  {J : Matrix (Fin n × Fin n) (Fin n) ℂ}

/-- The adjoint odd blocks commute with the probe projection. -/
theorem oddH_P (y x : Fin n) : (S.odd J y x)ᴴ * S.P = S.P * (S.odd J y x)ᴴ := by
  have := congrArg conjTranspose (S.odd_P J y x)
  rw [conjTranspose_mul, conjTranspose_mul, S.P_herm] at this
  exact this.symm

/-- The probe projection is absorbed on the left of `M * P`. -/
theorem M_P' (y x : Fin n) : S.P * (S.M y x * S.P) = S.M y x * S.P := by
  rw [← Matrix.mul_assoc, ← S.M_P, Matrix.mul_assoc, S.P_idem]

/-- **A row of a field moved trivially is a row where `N N* = M`** (the step of Lemma 17.7 on the
support of the reference field). -/
theorem odd_range_of_fixed (hJ : OddChart J) (hinv : S.RangeInvariant J) {f : Fin n → ℂ}
    {y : Fin n} (hy : f y ≠ 0) (fixed : ∑ x, f x • (S.odd J y x * S.P) = f y • S.P) (x : Fin n) :
    S.odd J y x * (S.odd J y x)ᴴ * S.P = S.M y x * S.P := by
  -- `f(x) N P = f(y) M P`
  have hrow : f x • (S.odd J y x * S.P) = f y • (S.M y x * S.P) := by
    have h := congrArg (· * S.M y x) fixed
    simp only [Finset.sum_mul, Matrix.smul_mul] at h
    have e : ∀ x', S.odd J y x' * S.P * S.M y x = if x = x' then S.odd J y x * S.P else 0 := by
      intro x'
      rw [Matrix.mul_assoc, ← S.M_P, ← Matrix.mul_assoc, S.odd_mul_M hJ]
      by_cases h1 : x = x'
      · subst h1; simp
      · simp [h1]
    simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [h, ← S.M_P]
  have hgram := S.odd_gram hJ hinv y x
  have hOsP : (S.odd J y x)ᴴ * S.P = (S.odd J y x * S.P)ᴴ := by
    rw [conjTranspose_mul, S.P_herm, S.oddH_P]
  have hOM : S.odd J y x * S.M y x = S.odd J y x := by
    rw [S.odd_mul_M hJ, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  by_cases hfx : f x = 0
  · have hMP : S.M y x * S.P = 0 := by
      rw [hfx, zero_smul] at hrow
      exact (smul_eq_zero.mp hrow.symm).resolve_left hy
    have hOP : S.odd J y x * S.P = 0 := by
      rw [← hOM, Matrix.mul_assoc, hMP, Matrix.mul_zero]
    rw [Matrix.mul_assoc, hOsP, hOP, conjTranspose_zero, Matrix.mul_zero, hMP]
  · set c := f y / f x with hc
    have hOP : S.odd J y x * S.P = c • (S.M y x * S.P) := by
      rw [hc, div_eq_mul_inv, mul_comm, ← smul_smul, ← hrow, smul_smul, inv_mul_cancel₀ hfx,
        one_smul]
    have hOsP' : (S.odd J y x)ᴴ * S.P = star c • (S.M y x * S.P) := by
      rw [hOsP, hOP, conjTranspose_smul, conjTranspose_mul, S.P_herm, S.M_herm, ← S.M_P]
    have hMPM : S.M y x * S.P * S.M y x = S.M y x * S.P := by
      rw [Matrix.mul_assoc, ← S.M_P, ← Matrix.mul_assoc, S.M_idem]
    have hOsM : (S.odd J y x)ᴴ * (S.M y x * S.P) = star c • (S.M y x * S.P) := by
      calc (S.odd J y x)ᴴ * (S.M y x * S.P) = (S.odd J y x)ᴴ * S.P * S.M y x := by
            rw [S.M_P, Matrix.mul_assoc]
        _ = star c • (S.M y x * S.P) := by rw [hOsP', Matrix.smul_mul, hMPM]
    have hcc : (c * star c) • (S.M y x * S.P) = S.M y x * S.P := by
      have h := hgram
      rw [hOP, Matrix.mul_smul, hOsM, smul_smul] at h
      exact h
    calc S.odd J y x * (S.odd J y x)ᴴ * S.P = S.odd J y x * ((S.odd J y x)ᴴ * S.P) := by
          rw [Matrix.mul_assoc]
      _ = star c • (S.odd J y x * S.P) := by
          rw [hOsP', Matrix.mul_smul, ← Matrix.mul_assoc, hOM]
      _ = S.M y x * S.P := by rw [hOP, smul_smul, mul_comm, hcc]

/-- The blocks of the passage over the pair fix the cup on the diagonal. -/
theorem pwb_mulVec {ω : ι → ℂ} (hMω : ∀ y x, S.M y x *ᵥ ω = if x = y then ω else 0)
    (p q : Fin n × Fin n) : S.pwb p q *ᵥ ω = if q = p then ω else 0 := by
  unfold pwb
  rw [← mulVec_mulVec, hMω]
  by_cases h1 : q.1 = p.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), hMω]
    by_cases h2 : q.2 = p.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true (Prod.ext h1 h2))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (congrArg Prod.snd h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), mulVec_zero,
      ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (congrArg Prod.fst h))]

/-- The adjoint pair blocks send a vector `ω` fixed by the diagonal control blocks to `ω` when `q =
    p` and to zero otherwise. -/
theorem pwbH_mulVec {ω : ι → ℂ} (hMω : ∀ y x, S.M y x *ᵥ ω = if x = y then ω else 0)
    (p q : Fin n × Fin n) : (S.pwb p q)ᴴ *ᵥ ω = if q = p then ω else 0 := by
  rw [pwb_herm, ← mulVec_mulVec, hMω]
  by_cases h2 : q.2 = p.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), hMω]
    by_cases h1 : q.1 = p.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true (Prod.ext h1 h2))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (congrArg Prod.fst h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mulVec_zero,
      ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (congrArg Prod.snd h))]

/-- For an odd chart, the odd blocks send a vector `ω` fixed by the diagonal control blocks to `ω`
    on the diagonal `y = x` and to zero off it. -/
theorem odd_mulVec (hJ : OddChart J) {ω : ι → ℂ}
    (hMω : ∀ y x, S.M y x *ᵥ ω = if x = y then ω else 0) (y x : Fin n) :
    S.odd J y x *ᵥ ω = if y = x then ω else 0 := by
  have e : S.odd J y x *ᵥ ω = (∑ p, star (J p y) * J p x) • ω := by
    unfold odd
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, S.pwb_mulVec hMω, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => by simp [Finset.sum_ite_eq']
  rw [e]
  have h := congrFun (congrFun hJ.iso y) x
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  rw [h]
  split_ifs <;> simp

/-- For an odd chart, the adjoint odd blocks send a vector `ω` fixed by the diagonal control blocks
    to `ω` on the diagonal `y = x` and to zero off it. -/
theorem oddH_mulVec (hJ : OddChart J) {ω : ι → ℂ}
    (hMω : ∀ y x, S.M y x *ᵥ ω = if x = y then ω else 0) (y x : Fin n) :
    (S.odd J y x)ᴴ *ᵥ ω = if y = x then ω else 0 := by
  have e : (S.odd J y x)ᴴ *ᵥ ω = (∑ p, J p y * star (J p x)) • ω := by
    unfold odd
    simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mulVec, Matrix.smul_mulVec,
      S.pwbH_mulVec hMω, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_smul, star_mul', star_star]
    exact Finset.sum_congr rfl fun p _ => by simp [Finset.sum_ite_eq', mul_comm]
  rw [e]
  have h := congrFun (congrFun hJ.iso x) y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  have h' : ∑ p, J p y * star (J p x) = if x = y then 1 else 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  rw [h']
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

section Compressed

variable {r : ℕ} (Vm : Matrix ι (Fin r) ℂ) (iso : Vmᴴ * Vm = 1) (hV : Vm * Vmᴴ = S.P)
include iso hV

/-- Compression by `Vm` is multiplicative on maps commuting with the probe projection. -/
theorem cmp_mul {X Y : Matrix ι ι ℂ} (hX : X * S.P = S.P * X) :
    (Vmᴴ * X * Vm) * (Vmᴴ * Y * Vm) = Vmᴴ * (X * Y) * Vm := by
  calc (Vmᴴ * X * Vm) * (Vmᴴ * Y * Vm) = Vmᴴ * (X * (Vm * Vmᴴ)) * Y * Vm := by
        simp only [Matrix.mul_assoc]
    _ = Vmᴴ * (S.P * X) * Y * Vm := by rw [hV, hX]
    _ = (Vmᴴ * (Vm * Vmᴴ)) * X * Y * Vm := by rw [hV]; simp only [Matrix.mul_assoc]
    _ = Vmᴴ * (X * Y) * Vm := by
        rw [← Matrix.mul_assoc, iso, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Compressing `X * P` by `Vm` is compressing `X`. -/
theorem cmp_P (X : Matrix ι ι ℂ) : Vmᴴ * (X * S.P) * Vm = Vmᴴ * X * Vm := by
  have : S.P * Vm = Vm := by rw [← hV, Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, this, ← Matrix.mul_assoc]

/-- For `X` commuting with `P`, expanding the compression of `X` gives `X * P`. -/
theorem uncmp {X : Matrix ι ι ℂ} (hX : X * S.P = S.P * X) :
    Vm * (Vmᴴ * X * Vm) * Vmᴴ = X * S.P := by
  calc Vm * (Vmᴴ * X * Vm) * Vmᴴ = (Vm * Vmᴴ) * X * (Vm * Vmᴴ) := by simp only [Matrix.mul_assoc]
    _ = X * S.P := by rw [hV, ← hX, Matrix.mul_assoc, S.P_idem]

end Compressed

/-- **Lemma 17.7 on the probe**: one good row and the finite type of `(Σ M N N* M) P` give
`N_(yx) N_(yx)* = M_y(x)` on the probe on every row. -/
theorem odd_range (hJ : OddChart J) (hinv : S.RangeInvariant J) {ω : ι → ℂ}
    (hωP : S.P *ᵥ ω = ω) (hω0 : ω ≠ 0) (hMω : ∀ y x, S.M y x *ᵥ ω = if x = y then ω else 0)
    (rays : FinitePowerRays ((∑ y, ∑ x, S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x) * S.P))
    {y₀ : Fin n} (good : ∀ x, S.odd J y₀ x * (S.odd J y₀ x)ᴴ * S.P = S.M y₀ x * S.P)
    (y x : Fin n) : S.odd J y x * (S.odd J y x)ᴴ * S.P = S.M y x * S.P := by
  obtain ⟨r, Vm, iso, hV⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection S.P
    S.P_herm S.P_idem
  have hOP := S.odd_P (J := J)
  have hOHP := S.oddH_P (J := J)
  have hMP := S.M_P
  have hQP : ∀ y x, S.odd J y x * (S.odd J y x)ᴴ * S.P = S.P * (S.odd J y x * (S.odd J y x)ᴴ) :=
    fun y x => by rw [Matrix.mul_assoc, hOHP, ← Matrix.mul_assoc, hOP, Matrix.mul_assoc]
  let cP : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ := fun y x => Vmᴴ * S.M y x * Vm
  let cO : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ := fun y x => Vmᴴ * S.odd J y x * Vm
  let cQ : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ := fun y x => cO y x * (cO y x)ᴴ
  have cOH : ∀ y x, (cO y x)ᴴ = Vmᴴ * (S.odd J y x)ᴴ * Vm := fun y x => by
    simp only [cO, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hcQ : ∀ y x, cQ y x = Vmᴴ * (S.odd J y x * (S.odd J y x)ᴴ) * Vm := fun y x => by
    simp only [cQ, cOH, cO]
    exact S.cmp_mul Vm iso hV (hOP y x)
  have hcP : ∀ y x, IsOrthProjection (cP y x) := fun y x => by
    refine ⟨?_, ?_⟩
    · simp only [cP]; rw [S.cmp_mul Vm iso hV (hMP y x), S.M_idem]
    · simp only [cP, conjTranspose_mul, conjTranspose_conjTranspose, S.M_herm, Matrix.mul_assoc]
  have rowP : ∀ y, ∑ x, cP y x = 1 := fun y => by
    simp only [cP]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, S.row_sum, Matrix.mul_one, iso]
  -- the compressed odd passage is unitary
  have colO : ∀ x x', ∑ y, (cO y x')ᴴ * cO y x = if x = x' then 1 else 0 := fun x x' => by
    have e : ∀ y, (cO y x')ᴴ * cO y x = Vmᴴ * ((S.odd J y x')ᴴ * (S.odd J y x * S.P)) * Vm := by
      intro y
      rw [cOH]
      simp only [cO]
      rw [S.cmp_mul Vm iso hV (hOHP y x'), ← Matrix.mul_assoc (S.odd J y x')ᴴ,
        S.cmp_P Vm iso hV]
    rw [Finset.sum_congr rfl fun y _ => e y, ← Matrix.sum_mul, ← Matrix.mul_sum,
      S.odd_col hJ hinv x x']
    split_ifs
    · rw [← hV]
      calc Vmᴴ * (Vm * Vmᴴ) * Vm = (Vmᴴ * Vm) * (Vmᴴ * Vm) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [iso, Matrix.one_mul]
    · simp
  let BO : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := Matrix.of fun a b => cO a.1 b.1 a.2 b.2
  have hBO : BOᴴ * BO = 1 := by
    ext ⟨x, i⟩ ⟨x', j⟩
    have h := congrFun (congrFun (colO x' x) i) j
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at h
    simp only [Matrix.mul_apply, conjTranspose_apply, BO, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq]
    rw [h]
    by_cases hx : x' = x
    · subst hx; simp [Matrix.one_apply]
    · simp [hx, Ne.symm hx]
  have hBO' : BO * BOᴴ = 1 := mul_eq_one_comm.mp hBO
  have rowQ : ∀ y, ∑ x, cQ y x = 1 := fun y => by
    ext i j
    have := congrFun (congrFun hBO' (y, i)) (y, j)
    simp only [Matrix.mul_apply, conjTranspose_apply, BO, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq, true_and] at this
    simp only [cQ, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    rw [← this]
  have gramC : ∀ y x, (cO y x)ᴴ * cO y x = cP y x := fun y x => by
    rw [cOH]
    simp only [cO, cP]
    rw [S.cmp_mul Vm iso hV (hOHP y x), ← S.cmp_P Vm iso hV, Matrix.mul_assoc (S.odd J y x)ᴴ,
      S.odd_gram hJ hinv y x, S.cmp_P Vm iso hV]
  have hOM : ∀ y x, S.odd J y x * S.M y x = S.odd J y x := fun y x => by
    rw [S.odd_mul_M hJ, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hcQ' : ∀ y x, IsOrthProjection (cQ y x) := fun y x => by
    refine ⟨?_, ?_⟩
    · simp only [cQ]
      calc cO y x * (cO y x)ᴴ * (cO y x * (cO y x)ᴴ) = cO y x * ((cO y x)ᴴ * cO y x) * (cO y x)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = cO y x * (cO y x)ᴴ := by
            rw [gramC]
            simp only [cO, cP]
            rw [S.cmp_mul Vm iso hV (hOP y x), hOM]
    · simp only [cQ, conjTranspose_mul, conjTranspose_conjTranspose]
  -- the closed operator
  set H := ∑ y, ∑ x, S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x with hH
  have hcomm : ∀ y x, S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.P =
      S.P * (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ)) := fun y x => by
    calc S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.P
        = S.M y x * (S.odd J y x * (S.odd J y x)ᴴ * S.P) := by rw [Matrix.mul_assoc]
      _ = S.M y x * (S.P * (S.odd J y x * (S.odd J y x)ᴴ)) := by rw [hQP]
      _ = S.M y x * S.P * (S.odd J y x * (S.odd J y x)ᴴ) := by rw [Matrix.mul_assoc]
      _ = S.P * S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) := by rw [hMP]
      _ = S.P * (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ)) := by rw [Matrix.mul_assoc]
  have hcomm2 : ∀ y x, S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x * S.P =
      S.P * (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x) := fun y x => by
    calc S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x * S.P
        = S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * (S.M y x * S.P) := by rw [Matrix.mul_assoc]
      _ = S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * (S.P * S.M y x) := by rw [hMP]
      _ = S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.P * S.M y x := by
          rw [← Matrix.mul_assoc]
      _ = S.P * (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ)) * S.M y x := by rw [hcomm]
      _ = S.P * (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x) := by
          rw [Matrix.mul_assoc]
  have termC : ∀ y x, cP y x * cQ y x * cP y x =
      Vmᴴ * (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x) * Vm := by
    intro y x
    rw [hcQ]
    simp only [cP]
    rw [S.cmp_mul Vm iso hV (hMP y x), S.cmp_mul Vm iso hV (hcomm y x)]
  have hBC : ∑ y, ∑ x, cP y x * cQ y x * cP y x = Vmᴴ * H * Vm := by
    simp only [termC, hH]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
  have hHP : H * S.P = S.P * H := by
    simp only [hH, Finset.sum_mul, Finset.mul_sum, hcomm2]
  have raysC : FinitePowerRays (∑ y, ∑ x, cP y x * cQ y x * cP y x) := by
    rw [hBC, ← S.cmp_P Vm iso hV]
    refine finitePowerRays_compress rays Vm iso ?_
    rw [hV, Matrix.mul_assoc, S.P_idem, ← Matrix.mul_assoc S.P H S.P, ← hHP, Matrix.mul_assoc,
      S.P_idem]
  have hpos : (∑ y, ∑ x, cP y x * cQ y x * cP y x).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun y _ => Matrix.posSemidef_sum _ fun x _ => ?_
    have e : cP y x * cQ y x * cP y x = (cP y x * cO y x) * (cP y x * cO y x)ᴴ := by
      rw [conjTranspose_mul, (hcP y x).hermitian]
      simp only [cQ, Matrix.mul_assoc]
    rw [e]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hPV : S.P * Vm = Vm := by rw [← hV, Matrix.mul_assoc, iso, Matrix.mul_one]
  have hv0 : Vmᴴ *ᵥ ω ≠ 0 := by
    intro h0
    have : Vm *ᵥ (Vmᴴ *ᵥ ω) = ω := by rw [mulVec_mulVec, hV, hωP]
    rw [h0, mulVec_zero] at this
    exact hω0 this.symm
  have term : ∀ y x, (S.M y x * (S.odd J y x * (S.odd J y x)ᴴ) * S.M y x) *ᵥ ω =
      if x = y then ω else 0 := by
    intro y x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMω]
    by_cases h : x = y
    · subst h
      simp only [ite_true, S.oddH_mulVec hJ hMω, S.odd_mulVec hJ hMω, hMω]
    · simp [h]
  have hHω : H *ᵥ ω = (n : ℂ) • ω := by
    rw [hH, Matrix.sum_mulVec]
    simp only [Matrix.sum_mulVec, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  have hfix : (∑ y, ∑ x, cP y x * cQ y x * cP y x) *ᵥ (Vmᴴ *ᵥ ω) =
      ((n : ℝ) : ℂ) • (Vmᴴ *ᵥ ω) := by
    rw [hBC, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec ω Vm Vmᴴ, hV, hωP, hHω, mulVec_smul]
    push_cast; rfl
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos y₀
  have hB := sq_eq_smul_of_rays hpos hn hv0 hfix raysC
  have hB' : (∑ y, ∑ x, cP y x * cQ y x * cP y x) * (∑ y, ∑ x, cP y x * cQ y x * cP y x) =
      (n : ℂ) • ∑ y, ∑ x, cP y x * cQ y x * cP y x := by
    rw [hB]; push_cast; rfl
  have good' : ∀ x, cP y₀ x * cQ y₀ x * cP y₀ x = cP y₀ x := fun x => by
    rw [termC, ← S.cmp_P Vm iso hV]
    have e : S.M y₀ x * (S.odd J y₀ x * (S.odd J y₀ x)ᴴ) * S.M y₀ x * S.P = S.M y₀ x * S.P := by
      calc S.M y₀ x * (S.odd J y₀ x * (S.odd J y₀ x)ᴴ) * S.M y₀ x * S.P
          = S.M y₀ x * (S.odd J y₀ x * (S.odd J y₀ x)ᴴ * S.P) * S.M y₀ x := by
            rw [Matrix.mul_assoc _ (S.M y₀ x), hMP, ← Matrix.mul_assoc]
            simp only [Matrix.mul_assoc]
        _ = S.M y₀ x * S.P := by
            rw [good, ← Matrix.mul_assoc, S.M_idem, Matrix.mul_assoc, ← hMP, ← Matrix.mul_assoc,
              S.M_idem]
    rw [e, S.cmp_P Vm iso hV]
  have hQ := proj_eq_of_good cP cQ hcP rowP hcQ' rowQ hB' y₀ good' y x
  rw [← S.uncmp Vm iso hV (hQP y x), ← hcQ, hQ]
  exact S.uncmp Vm iso hV (hMP y x)

/-- **Lemma 17.7 on the probe**: on a row `y` with `g(y) ≠ 0` of a state whose transport `T` moves the
odd passage, `Σ_x g(x) N_(yx) = g(y) T` on the probe, and where `N N* = M`, the row is good for the
two-control test of `T`. -/
theorem good_of_odd_range (hJ : OddChart J) (hinv : S.RangeInvariant J) {T : Matrix ι ι ℂ}
    (Tstar_P : Tᴴ * S.P = S.P * Tᴴ * S.P)
    (Tiso : Tᴴ * T * S.P = S.P) {g : Fin n → ℂ} {y : Fin n} (hy : g y ≠ 0)
    (moved : ∑ x, g x • (S.odd J y x * S.P) = g y • (T * S.P))
    (range : ∀ x, S.odd J y x * (S.odd J y x)ᴴ * S.P = S.M y x * S.P) (x : Fin n) :
    S.M y x * T * S.M y x * Tᴴ * S.M y x * S.P = S.M y x * S.P := by
  set Mx := S.M y x
  set O := S.odd J y x
  have hMP : Mx * S.P = S.P * Mx := S.M_P y x
  have hPMP : S.P * (Mx * S.P) = Mx * S.P := S.M_P' y x
  have hOM : O * Mx = O := by
    simp only [Mx, O]; rw [S.odd_mul_M hJ, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  -- `g(x) N P = g(y) T M P`
  have hrow : g x • (O * S.P) = g y • (T * (Mx * S.P)) := by
    have h := congrArg (· * Mx) moved
    simp only [Finset.sum_mul, Matrix.smul_mul] at h
    have e : ∀ x', S.odd J y x' * S.P * Mx = if x = x' then O * S.P else 0 := by
      intro x'
      rw [Matrix.mul_assoc, ← hMP, ← Matrix.mul_assoc, S.odd_mul_M hJ]
      by_cases h1 : x = x'
      · subst h1; simp [O]
      · simp [h1]
    simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [h, Matrix.mul_assoc, ← hMP]
  set c := g x / g y with hc
  have hX : T * (Mx * S.P) = c • (O * S.P) := by
    rw [hc, div_eq_mul_inv, mul_comm, ← smul_smul, hrow, smul_smul, inv_mul_cancel₀ hy, one_smul]
  -- `|c|² M P = M P`, from the isometry of `T` and the initial projection of `N`
  have hgram := S.odd_gram hJ hinv y x
  have hiso2 : Tᴴ * (T * (Mx * S.P)) = Mx * S.P := by
    calc Tᴴ * (T * (Mx * S.P)) = Tᴴ * T * S.P * (Mx * S.P) := by
          conv_lhs => rw [← hPMP]
          simp only [Matrix.mul_assoc]
      _ = Mx * S.P := by rw [Tiso, hPMP]
  have hOsP : Oᴴ * S.P = (O * S.P)ᴴ := by
    rw [conjTranspose_mul, S.P_herm, S.oddH_P]
  have hcc : (star c * c) • (Mx * S.P) = Mx * S.P := by
    have e1 : (T * (Mx * S.P))ᴴ * (T * (Mx * S.P)) = Mx * S.P := by
      rw [conjTranspose_mul, conjTranspose_mul, S.P_herm, S.M_herm, Matrix.mul_assoc, hiso2, ← hMP,
        Matrix.mul_assoc, hPMP, ← Matrix.mul_assoc, S.M_idem]
    rw [hX, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hOsP,
      Matrix.mul_assoc, ← Matrix.mul_assoc S.P, ← S.odd_P, Matrix.mul_assoc, S.P_idem, hgram] at e1
    exact e1
  -- the term
  have hTs : Tᴴ * (Mx * S.P) = S.P * (Tᴴ * (Mx * S.P)) := by
    calc Tᴴ * (Mx * S.P) = Tᴴ * S.P * (Mx * S.P) := by
          conv_lhs => rw [← hPMP]
          simp only [Matrix.mul_assoc]
      _ = S.P * Tᴴ * S.P * (Mx * S.P) := by rw [Tstar_P]
      _ = S.P * (Tᴴ * (Mx * S.P)) := by
          conv_rhs => rw [← hPMP]
          simp only [Matrix.mul_assoc]
  have factA : O * S.P * (Oᴴ * S.P) = O * Oᴴ * S.P := by
    calc O * S.P * (Oᴴ * S.P) = O * (S.P * (S.P * Oᴴ)) := by
          rw [S.oddH_P]; simp only [Matrix.mul_assoc]; rfl
      _ = O * Oᴴ * S.P := by
          rw [← Matrix.mul_assoc S.P, S.P_idem, ← S.oddH_P, Matrix.mul_assoc]
  have hXX : T * (Mx * S.P) * (T * (Mx * S.P))ᴴ * (Mx * S.P) = (star c * c) • (Mx * S.P) := by
    rw [hX, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hOsP,
      Matrix.smul_mul, factA, range x]
    rw [Matrix.mul_assoc, hPMP, ← Matrix.mul_assoc, S.M_idem, mul_comm]
  have hk : Mx * S.P * (S.P * Mx) = Mx * S.P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.P S.P, S.P_idem, ← hMP, ← Matrix.mul_assoc, S.M_idem]
  have h3 : Mx * (T * (Mx * S.P) * (T * (Mx * S.P))ᴴ * (Mx * S.P)) =
      Mx * (T * (Mx * (S.P * (Tᴴ * (Mx * S.P))))) := by
    rw [conjTranspose_mul, conjTranspose_mul, S.P_herm, S.M_herm]
    calc Mx * (T * (Mx * S.P) * (S.P * Mx * Tᴴ) * (Mx * S.P))
        = Mx * (T * (Mx * S.P * (S.P * Mx)) * Tᴴ * (Mx * S.P)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk]; simp only [Matrix.mul_assoc]
  calc Mx * T * Mx * Tᴴ * Mx * S.P = Mx * (T * (Mx * (Tᴴ * (Mx * S.P)))) := by
        simp only [Matrix.mul_assoc]
    _ = Mx * (T * (Mx * (S.P * (Tᴴ * (Mx * S.P))))) := by rw [← hTs]
    _ = Mx * (T * (Mx * S.P) * (T * (Mx * S.P))ᴴ * (Mx * S.P)) := h3.symm
    _ = Mx * S.P := by
        rw [hXX, hcc, ← Matrix.mul_assoc, S.M_idem]

end StrandFamily

end SymPlGH.Evaluation.Ordinary
