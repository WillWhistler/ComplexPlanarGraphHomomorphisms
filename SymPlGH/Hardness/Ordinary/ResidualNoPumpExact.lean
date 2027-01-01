module

public import SymPlGH.Hardness.Ordinary.ResidualTorsionProof

@[expose] public section

attribute [local simp] Function.swap

/-!
# No real binary of the residual calculus is a pump, from the exact crossed test

Section 36, with Lemma 31.2 (second
sentence) applied only to exact binaries.

The crossed test of 2.2 needs an exactly adjoinable binary on the outer
code. Members of `Σ` are limits of actual tensors, so the test is applied
to exact approximants and passed to the limit: the rank-one equation
`M(i,j)² = M(i,i) M(j,j)` at a nonzero entry is a closed condition
(`rankOne_of_approximants`). Exact real nonnegative positive semidefinite
approximants exist for Gram squares `W = (Q Qᵀ)^{∘2}` Lemma 34.2, so the argument of Lemma 36.4
is run on `W` and `W ∘ W`:

1. `W` and `W ∘ W` satisfy the rank-one equation on their `O`-averages;
2. with Lemmas 31.1 and 36.3 for `W`, its entries are `0` or `δ_W`
   (`entries_of_rankOne`);
3. hence the entries of `Q²` are `0` or `√δ_W`, `Q²` is a direct sum of
   blocks of one constant on its nonzero rows, and by Lemma 31.1 on `Q⁴` the block
   sizes agree: `Q⁴ = s Q²` (`sq_eq_smul_of_entries`);
4. a positive semidefinite `Q` with `Q⁴ = s Q²` has one positive eigenvalue,
   so it is not a pump (`not_isPump_of_four`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators Matrix ComplexConjugate
open NoPump

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The `O`-average of a class binary: the sum over the colours of two outer
classes. -/
def physOuterAvg (C : SeparatedChart P L X) (Y : Matrix (Fin L.order) (Fin L.order) ℝ) :
    Matrix (Fin C.h) (Fin C.h) ℝ :=
  fun i j => ∑ u, ∑ v, if (C.label u).1 = i ∧ (C.label v).1 = j then Y u v else 0

/-- **The crossed test on exact binaries** (Lemma 31.2, with
the literal `O`-crossing of Section 34): the `O`-average of every class actual
nonnegative positive semidefinite binary satisfies the rank-one equation at
every nonzero entry. -/
def ExactOCrossedTest (C : SeparatedChart P L X) : Prop :=
  ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L Y → (∀ u v, 0 ≤ Y u v) →
    Y.PosSemidef → ∀ i j, physOuterAvg C Y i j ≠ 0 →
      physOuterAvg C Y i j * physOuterAvg C Y j i = physOuterAvg C Y i i * physOuterAvg C Y j j

/-- The physical outer average of an `F`-lift is `(h 2 ^ e) ^ 2` times the outer average. -/
theorem physOuterAvg_fLift (C : SeparatedChart P L X)
    (W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ) (i j : Fin C.h) :
    physOuterAvg C (fLift C W) i j = ((C.h * 2 ^ C.e : ℕ) : ℝ) ^ 2 * outerAvg C W i j := by
  set κ : ℝ := ((C.h * 2 ^ C.e : ℕ) : ℝ)
  set hh : Fin C.h × Fin C.s → Fin C.h × Fin C.s → ℝ := fun z z' =>
    if z.1 = i ∧ z'.1 = j then W z z' else 0 with hhdef
  have e1 : physOuterAvg C (fLift C W) i j = ∑ u, ∑ v, hh (fClass C u) (fClass C v) := rfl
  have e2 : ∀ z, ∑ v, hh z (fClass C v) = κ * ∑ z', hh z z' := fun z =>
    sum_comp_fClassR C (fun z' => hh z z')
  have e3 : ∑ u, κ * ∑ z', hh (fClass C u) z' = κ * (κ * ∑ z, ∑ z', hh z z') := by
    rw [← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    exact sum_comp_fClassR C (fun z => ∑ z', hh z z')
  have e4 : ∑ z, ∑ z', hh z z' = outerAvg C W i j := by
    simp only [hhdef, outerAvg, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun i' _ hi => by simp [hi]) (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j (fun j' _ hj => by simp [hj]) (by simp)]
    simp
  rw [e1]
  simp_rw [e2]
  rw [e3, e4]
  ring

/-- **The rank-one equation passes to limits of exact approximants.** -/
theorem rankOne_of_approximants (C : SeparatedChart P L X) (cross : ExactOCrossedTest C)
    {Y : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ} (hact : ∀ k, ClassActual P L (Y k))
    (hnn : ∀ k u v, 0 ≤ Y k u v) (hpsd : ∀ k, (Y k).PosSemidef)
    {W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (lim : ∀ u v, Tendsto (fun k => Y k u v) atTop (𝓝 (κ * fLift C W u v))) :
    ∀ i j, outerAvg C W i j ≠ 0 →
      outerAvg C W i j * outerAvg C W j i = outerAvg C W i i * outerAvg C W j j := by
  intro i j hij
  set c : ℝ := κ * ((C.h * 2 ^ C.e : ℕ) : ℝ) ^ 2
  have hc : 0 < c := by
    have : 0 < C.h := by have := C.two_le_h; omega
    have : (0 : ℝ) < ((C.h * 2 ^ C.e : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos this (Nat.two_pow_pos _)
    positivity
  have limA : ∀ i' j', Tendsto (fun k => physOuterAvg C (Y k) i' j') atTop
      (𝓝 (c * outerAvg C W i' j')) := by
    intro i' j'
    have h : c * outerAvg C W i' j' = ∑ u, ∑ v,
        (if (C.label u).1 = i' ∧ (C.label v).1 = j' then κ * fLift C W u v else 0) := by
      rw [show c * outerAvg C W i' j' = κ * physOuterAvg C (fLift C W) i' j' by
        rw [physOuterAvg_fLift]; ring]
      simp only [physOuterAvg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [h]
    refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ?_
    split_ifs
    · exact lim u v
    · exact tendsto_const_nhds
  have hne : c * outerAvg C W i j ≠ 0 := mul_ne_zero hc.ne' hij
  have ev : ∀ᶠ k in atTop, physOuterAvg C (Y k) i j ≠ 0 :=
    (limA i j).eventually (isOpen_ne.mem_nhds hne)
  have eqev : ∀ᶠ k in atTop, physOuterAvg C (Y k) i j * physOuterAvg C (Y k) j i =
      physOuterAvg C (Y k) i i * physOuterAvg C (Y k) j j :=
    ev.mono fun k hk => cross (Y k) (hact k) (hnn k) (hpsd k) i j hk
  have l1 := (limA i j).mul (limA j i)
  have l2 := (limA i i).mul (limA j j)
  have := tendsto_nhds_unique (l1.congr' (eqev.mono fun k hk => hk)) l2
  have hc2 : c * c ≠ 0 := mul_ne_zero hc.ne' hc.ne'
  have e : c * c * (outerAvg C W i j * outerAvg C W j i) =
      c * c * (outerAvg C W i i * outerAvg C W j j) := by linear_combination this
  exact mul_left_cancel₀ hc2 e

/-- **(for Lemma 36.4), the outer localisation, on one binary**: if on every outer
block the nonzero entries of `Q` are `δ`, and the `O`-averages of `Q` and of
`Q ∘ Q` satisfy the rank-one equation at their nonzero entries, then every
entry of `Q` is `0` or `δ`. At a nonzero entry `M₁(i, j)` the rank-one
equation makes the diagonal entries `M₁(i,i)`, `M₁(j,j)` nonzero; the
diagonals satisfy `M₂(i,i) = δ M₁(i,i)` by the blocks, so `M₂ = δ M₁` and
`Σ_{p,r} Q (δ - Q) = 0` with nonnegative terms. -/
theorem entries_of_rankOne (C : SeparatedChart P L X)
    {Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ} (nn : ∀ a b, 0 ≤ Q a b)
    (psd : Q.PosSemidef) {δ : ℝ} (hδ : 0 < δ) (hdg : ∀ a, Q a a = 0 ∨ Q a a = δ)
    (hblk : ∀ a b, a.1 = b.1 → Q a b ≠ 0 → Q a b = δ)
    (c1 : ∀ i j, outerAvg C Q i j ≠ 0 →
      outerAvg C Q i j * outerAvg C Q j i = outerAvg C Q i i * outerAvg C Q j j)
    (c2 : ∀ i j, outerAvg C (Q ⊙ Q) i j ≠ 0 →
      outerAvg C (Q ⊙ Q) i j * outerAvg C (Q ⊙ Q) j i =
        outerAvg C (Q ⊙ Q) i i * outerAvg C (Q ⊙ Q) j j) :
    ∀ a b, Q a b = 0 ∨ Q a b = δ := by
  have hsymm : ∀ a b, Q b a = Q a b := fun a b => psd_symm psd a b
  have hle : ∀ a b, Q a b ≤ δ := fun a b => psd_entry_le psd hδ.le hdg a b
  have nn2 : ∀ a b, 0 ≤ (Q ⊙ Q) a b := fun a b => mul_nonneg (nn a b) (nn a b)
  set M1 := outerAvg C Q
  set M2 := outerAvg C (Q ⊙ Q)
  have hM1nn : ∀ i j, 0 ≤ M1 i j := fun i j =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => nn _ _
  have hM2nn : ∀ i j, 0 ≤ M2 i j := fun i j =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => nn2 _ _
  have hM1s : ∀ i j, M1 j i = M1 i j := fun i j => by
    simp only [M1, outerAvg]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => hsymm _ _
  have hM2s : ∀ i j, M2 j i = M2 i j := fun i j => by
    simp only [M2, outerAvg, Matrix.hadamard_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by rw [hsymm]
  have hsq_blk : ∀ a b, a.1 = b.1 → Q a b * Q a b = δ * Q a b := by
    intro a b hab
    by_cases h : Q a b = 0
    · rw [h]; ring
    · rw [hblk a b hab h]
  have hdiagM : ∀ i, M2 i i = δ * M1 i i := by
    intro i
    simp only [M2, M1, outerAvg, Matrix.hadamard_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => hsq_blk _ _ rfl
  have hsupp : ∀ i j, M1 i j = 0 → ∀ p r, Q (i, p) (j, r) = 0 := by
    intro i j h p r
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun r _ => nn _ _).mp h
      p (Finset.mem_univ p)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => nn _ _).mp this r (Finset.mem_univ r)
  have hM : ∀ i j, M2 i j = δ * M1 i j := by
    intro i j
    by_cases h1 : M1 i j = 0
    · have : M2 i j = 0 := by
        simp only [M2, outerAvg, Matrix.hadamard_apply, hsupp i j h1, mul_zero,
          Finset.sum_const_zero]
      rw [this, h1, mul_zero]
    · have h2 : M2 i j ≠ 0 := by
        intro h0
        apply h1
        simp only [M1, outerAvg]
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
        have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun r _ =>
          nn2 _ _).mp h0 p (Finset.mem_univ p)
        have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => nn2 _ _).mp this r (Finset.mem_univ r)
        simpa [Matrix.hadamard_apply] using this
      have e1 := c1 i j h1
      have e2 := c2 i j h2
      rw [hM1s i j] at e1
      rw [hM2s i j, hdiagM, hdiagM] at e2
      have hsq : M2 i j ^ 2 = (δ * M1 i j) ^ 2 := by
        have : M2 i j * M2 i j = δ ^ 2 * (M1 i j * M1 i j) := by rw [e2, e1]; ring
        nlinarith [this]
      exact (pow_left_inj₀ (hM2nn i j) (mul_nonneg hδ.le (hM1nn i j)) two_ne_zero).mp hsq
  intro a b
  have hsum : ∑ p, ∑ r, Q (a.1, p) (b.1, r) * (δ - Q (a.1, p) (b.1, r)) = 0 := by
    have := hM a.1 b.1
    simp only [M2, M1, outerAvg, Matrix.hadamard_apply] at this
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at this ⊢
    rw [show ∑ p, ∑ r, Q (a.1, p) (b.1, r) * δ = ∑ p, ∑ r, δ * Q (a.1, p) (b.1, r) by
      simp only [mul_comm]]
    linarith
  have hterm : ∀ p r, 0 ≤ Q (a.1, p) (b.1, r) * (δ - Q (a.1, p) (b.1, r)) := fun p r =>
    mul_nonneg (nn _ _) (by linarith [hle (a.1, p) (b.1, r)])
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun r _ =>
    hterm p r).mp hsum a.2 (Finset.mem_univ _)
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hterm a.2 r).mp h b.2 (Finset.mem_univ _)
  rcases mul_eq_zero.mp h' with h0 | h0
  · left; simpa using h0
  · right; simp only [Prod.mk.eta] at h0; linarith

/-- **Blocks of one constant** (Section 36, last sentence): a nonnegative
positive semidefinite matrix with entries `0` or `c` whose square has one
diagonal value on the nonzero rows is a scaled idempotent. -/
theorem sq_eq_smul_of_entries {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (nn : ∀ a b, 0 ≤ Q a b) (psd : Q.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hent : ∀ a b, Q a b = 0 ∨ Q a b = c) {a0 : ι}
    (hd2 : ∀ a, Q a a = c → (Q * Q) a a = (Q * Q) a0 a0) : ∃ s : ℝ, Q * Q = s • Q := by
  have hsymm : ∀ a b, Q b a = Q a b := fun a b => psd_symm psd a b
  have hdg : ∀ a, Q a a = 0 ∨ Q a a = c := fun a => hent a a
  set R : Matrix ι ι ℝ := c⁻¹ • Q with hRdef
  have hR : Normalised R := by
    refine ⟨psd.smul (inv_nonneg.mpr hc.le), fun x y => mul_nonneg (inv_nonneg.mpr hc.le) (nn x y),
      fun x => ?_⟩
    show c⁻¹ * Q x x = 0 ∨ c⁻¹ * Q x x = 1
    rcases hdg x with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, inv_mul_cancel₀ hc.ne']
  have hrows : ∀ a b, Q a b = c → Q a = Q b := by
    intro a b h
    have h1 : R a b = 1 := by show c⁻¹ * Q a b = 1; rw [h, inv_mul_cancel₀ hc.ne']
    have := hR.rows_eq h1
    funext x
    have := congrFun this x
    simp only [hRdef, Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (inv_ne_zero hc.ne') this
  refine ⟨(Q * Q) a0 a0 / c, ?_⟩
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul]
  rcases hdg a with ha | ha
  · rw [psd_eq_zero_of_diag psd ha b, mul_zero]
    simp only [Matrix.mul_apply, psd_eq_zero_of_diag psd ha, zero_mul, Finset.sum_const_zero]
  · rcases hent a b with hb | hb
    · rw [hb, mul_zero]
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases hent a x with hax | hax
      · rw [hax, zero_mul]
      · rcases hent x b with hxb | hxb
        · rw [hxb, mul_zero]
        · exfalso
          have hrow := hrows a x hax
          rw [congrFun hrow b, hxb] at hb
          exact hc.ne' hb
    · have hrow := hrows a b hb
      have e : (Q * Q) a b = (Q * Q) a a := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        rw [hsymm b x, ← congrFun hrow x, ← hsymm a x]
      rw [e, hd2 a ha, hb]
      field_simp

/-- **One positive eigenvalue** (Lemma 34.2, last sentence): a positive
semidefinite `Q` with `Q⁴ = s Q²` is not a pump. -/
theorem not_isPump_of_four {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    {s : ℝ} (h : (Q * Q) * (Q * Q) = s • (Q * Q)) : ¬ IsPump Q := by
  rintro ⟨-, psd', i, j, hi, hj, hij⟩
  have key : ∀ k, 0 < psd'.isHermitian.eigenvalues k → psd'.isHermitian.eigenvalues k ^ 2 = s := by
    intro k hk
    set hN := psd'.isHermitian
    let v : ι → ℝ := ⇑(hN.eigenvectorBasis k)
    have hv : Q *ᵥ v = hN.eigenvalues k • v := hN.mulVec_eigenvectorBasis k
    have hvne : v ≠ 0 := by
      intro h0
      apply (hN.eigenvectorBasis).orthonormal.ne_zero k
      ext x
      exact congrFun h0 x
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hvne
    have e := congrArg (fun w => w x) (congrArg (· *ᵥ v) h)
    simp only [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul] at e
    set μ := hN.eigenvalues k
    have e2 : μ * (μ * (μ * (μ * v x))) = s * (μ * (μ * v x)) := e
    have hμ : μ ≠ 0 := hk.ne'
    have : μ ^ 2 * (μ ^ 2 - s) * v x = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h2) hμ
      · linarith
    · exact absurd h1 hx
  have := (key i hi).trans (key j hj).symm
  exact hij ((pow_left_inj₀ hi.le hj.le two_ne_zero).mp this)

/-- **(Lemma 36.4): no real binary of the residual calculus is a pump**,
from the crossed test on exact binaries. -/
theorem residualNoPump_of_exact (I1 : ActualNonnegativeClassTheorem)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) (cross : ExactOCrossedTest C) :
    ResidualNoPump C ι := by
  classical
  intro f hf Q hQ hpump
  have nn := hpump.1
  obtain ⟨psd, -⟩ := hpump.2
  have hsymm : ∀ a b, Q b a = Q a b := fun a b => psd_symm psd a b
  have hQne : Q ≠ 0 := by
    rintro rfl
    exact (isPump_iff nn psd).mp hpump ⟨0, by simp⟩
  set Sc := residualCalculus C ι
  have hQb : Sc.IsBin (Q.map (fun r : ℝ => (r : ℂ))) := ⟨f, hf, fun x y => (hQ x y).trans rfl⟩
  -- `Q²`, `W = (Q²)^{∘2}`, `W ∘ W` are binaries of `Σ`
  set Q2 : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ := Q * Q with hQ2
  set W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ := Q2 ⊙ Q2 with hW
  have hmap_mul : (Q.map (fun r : ℝ => (r : ℂ))) * (Q.map (fun r : ℝ => (r : ℂ))) =
      Q2.map (fun r : ℝ => (r : ℂ)) := by
    ext a b; simp [hQ2, Matrix.mul_apply]
  have hQ2b : Sc.IsBin (Q2.map (fun r : ℝ => (r : ℂ))) := hmap_mul ▸ Sc.isBin_mul hQb hQb
  have hWb : Sc.IsBin (W.map (fun r : ℝ => (r : ℂ))) := by
    obtain ⟨g, hg, hgr⟩ := Sc.isBin_hadamard hQ2b hQ2b
    exact ⟨g, hg, fun x y => by rw [hgr]; simp [hW, Matrix.hadamard_apply]⟩
  have hQ4b : Sc.IsBin ((Q2 * Q2).map (fun r : ℝ => (r : ℂ))) := by
    obtain ⟨g, hg, hgr⟩ := Sc.isBin_mul hQ2b hQ2b
    exact ⟨g, hg, fun x y => by rw [hgr]; simp [Matrix.mul_apply]⟩
  have nn2 : ∀ a b, 0 ≤ Q2 a b := fun a b =>
    Finset.sum_nonneg fun c _ => mul_nonneg (nn _ _) (nn _ _)
  have psd2 : Q2.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self Q
    have hT : Qᴴ = Q := by ext a b; simp [Matrix.conjTranspose_apply, hsymm]
    rwa [hT] at this
  have nnW : ∀ a b, 0 ≤ W a b := fun a b => mul_nonneg (nn2 a b) (nn2 a b)
  have psdW : W.PosSemidef := psd2.hadamard psd2
  -- exact approximants of the lift of `W`
  have hlift := residualCalculus_lift C ι (approxEven_fIndicator nh hX C) hf
  set Bq : Matrix (Fin L.order) (Fin L.order) ℝ := Matrix.of fun u v => Q (fClass C u) (fClass C v)
    with hBq
  have hBqa : binOf (Bq.map (fun r : ℝ => (r : ℂ))) ∈ ApproxEven P L 2 := by
    refine ApproxEven.congr hlift fun x => ?_
    have e : (List.ofFn fun j => fClass C (x j)) = [fClass C (x 0), fClass C (x 1)] := by
      simp [List.ofFn_succ]
    show _ = ((Bq (x 0) (x 1) : ℝ) : ℂ)
    simp only [e, hQ, hBq, Matrix.of_apply]
  have hBq0 : Bq ≠ 0 := by
    intro h
    apply hQne
    ext a b
    have := congrFun (congrFun h (fRep C a)) (fRep C b)
    simpa [hBq, fClass_fRep] using this
  obtain ⟨Y, hYact, hYnn, hYpsd, hYlim⟩ := exists_real_approximants hBqa hBq0
  set κF : ℝ := ((C.h * 2 ^ C.e : ℕ) : ℝ) with hκF
  have hκF : 0 < κF := by
    have : 0 < C.h := by have := C.two_le_h; omega
    rw [hκF]; exact_mod_cast Nat.mul_pos this (Nat.two_pow_pos _)
  have hYl : ∀ u v, ((Bq * Bqᵀ) u v) ^ 2 = κF ^ 2 * fLift C W u v := by
    intro u v
    have e : (Bq * Bqᵀ) u v = κF * Q2 (fClass C u) (fClass C v) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hBq, Matrix.of_apply, hQ2]
      rw [sum_comp_fClassR C (fun z => Q (fClass C u) z * Q (fClass C v) z)]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hsymm (fClass C v) z]
    rw [e]
    simp only [fLift, Matrix.of_apply, hW, Matrix.hadamard_apply]
    ring
  have cW := rankOne_of_approximants C cross hYact hYnn hYpsd (pow_pos hκF 2)
    (fun u v => by rw [← hYl]; exact hYlim u v)
  have cWW := rankOne_of_approximants C cross (Y := fun k => Y k ⊙ Y k)
    (fun k => ClassActual.hadamard (hYact k) (hYact k))
    (fun k u v => mul_nonneg (hYnn k u v) (hYnn k u v)) (fun k => (hYpsd k).hadamard (hYpsd k))
    (W := W ⊙ W) (pow_pos hκF 4) (fun u v => by
      have h := (hYlim u v).mul (hYlim u v)
      have e : (Bq * Bqᵀ) u v ^ 2 * (Bq * Bqᵀ) u v ^ 2 = κF ^ 4 * fLift C (W ⊙ W) u v := by
        rw [hYl]; simp only [fLift, Matrix.of_apply, Matrix.hadamard_apply]; ring
      rw [e] at h
      exact h)
  -- the diagonal of `W`
  obtain ⟨α0, hα0⟩ : ∃ α, 0 < W α α := by
    obtain ⟨a, b, hab⟩ : ∃ a b, Q a b ≠ 0 := by
      by_contra h; push Not at h; exact hQne (Matrix.ext h)
    refine ⟨a, ?_⟩
    have h1 : 0 < Q2 a a := by
      have : Q a b * Q a b ≤ Q2 a a := by
        simp only [hQ2, Matrix.mul_apply]
        have := Finset.single_le_sum (f := fun c => Q a c * Q c a)
          (fun c _ => mul_nonneg (nn _ _) (nn _ _)) (Finset.mem_univ b)
        simpa [hsymm a b] using this
      have : 0 < Q a b * Q a b := mul_pos (lt_of_le_of_ne (nn a b) (Ne.symm hab))
        (lt_of_le_of_ne (nn a b) (Ne.symm hab))
      linarith
    exact mul_pos h1 h1
  obtain ⟨gW, hgW, hgWr⟩ := hWb
  set δ := W α0 α0
  have hdgW : ∀ a, W a a = 0 ∨ W a a = δ := by
    intro a
    by_cases h : W a a = 0
    · exact Or.inl h
    · exact Or.inr (residual_diag_eq nh hX C ι hgW (fun x y => hgWr x y)
        (lt_of_le_of_ne (nnW a a) (Ne.symm h)) hα0)
  have hblkW := residual_amplify I1 hdiag nh hX C ι hgW (fun x y => hgWr x y) nnW psdW hα0 hdgW
  have hentW := entries_of_rankOne C nnW psdW hα0 hdgW hblkW cW cWW
  -- entries of `Q²`
  set c := Real.sqrt δ
  have hc : 0 < c := Real.sqrt_pos.mpr hα0
  have hentQ2 : ∀ a b, Q2 a b = 0 ∨ Q2 a b = c := by
    intro a b
    rcases hentW a b with h | h
    · left
      have : Q2 a b * Q2 a b = 0 := h
      exact mul_self_eq_zero.mp this
    · right
      have : Q2 a b ^ 2 = δ := by rw [sq]; exact h
      show Q2 a b = Real.sqrt δ
      rw [← this, Real.sqrt_sq (nn2 a b)]
  -- `Q⁴ = s Q²` by 3.1 on `Q⁴`
  obtain ⟨g4, hg4, hg4r⟩ := hQ4b
  obtain ⟨a0, ha0⟩ : ∃ a, Q2 a a = c := by
    refine ⟨α0, ?_⟩
    rcases hentQ2 α0 α0 with h | h
    · exfalso; have : W α0 α0 = 0 := by simp [hW, Matrix.hadamard_apply, h]
      exact hα0.ne' this
    · exact h
  have hpos4 : ∀ a, Q2 a a = c → 0 < (Q2 * Q2) a a := by
    intro a ha
    simp only [Matrix.mul_apply]
    have : Q2 a a * Q2 a a ≤ ∑ x, Q2 a x * Q2 x a :=
      Finset.single_le_sum (f := fun x => Q2 a x * Q2 x a)
        (fun x _ => mul_nonneg (nn2 _ _) (nn2 _ _)) (Finset.mem_univ a)
    rw [ha] at this
    nlinarith
  obtain ⟨s, hs⟩ := sq_eq_smul_of_entries nn2 psd2 hc hentQ2 (a0 := a0) (fun a ha =>
    residual_diag_eq nh hX C ι hg4 (fun x y => hg4r x y) (hpos4 a ha) (hpos4 a0 ha0))
  exact not_isPump_of_four hs hpump

/-- **(Theorem 36.5): residual finite type**, from `residualNoPump_of_exact` and
`residualTorsion`. -/
theorem residualCalculus_finiteRays_of (I1 : ActualNonnegativeClassTheorem)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z)) (cross : ExactOCrossedTest C) (w : ℕ) :
    (projectiveRay ℂ '' {F : (Fin w → Fin C.h × Fin C.s) → ℂ |
      ∃ f ∈ (residualCalculus C ι).mem w, ∀ a, F a = f (List.ofFn a)}).Finite :=
  residualCalculus_finiteRays C ι conjι (residualNoPump_of_exact I1 hdiag nh hX C ι cross)
    (residualTorsion nh hX C ι) w

end SymPlGH.Hardness.Ordinary
