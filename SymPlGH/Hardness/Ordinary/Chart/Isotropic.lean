module

public import SymPlGH.Hardness.Ordinary.Chart.IsingKernel
public import SymPlGH.Hardness.Ordinary.Chart.PowerSums
public import SymPlGH.Hardness.Ordinary.Chart.LogSpan

/-!
# The isotropic family in the closure of the stacking monoid

Theorem 34.5: a series word in the
`B_{a_u}` with multiplicities `n_u ≥ 1` is on `Γ` the same Kronecker product
with `t` replaced by `T_r := ∏_u t_r(a_u)^{n_u}`; so the Zariski closure of
this stacking monoid contains the word at every value of the `T_r`, and at
`T_r = (1 − z)/(1 + z)`, multiplied by `(1 + z)^e`, it is `R(z)`.

Setting: a matrix `N` that on the classes of a cube chart is
`c · ∏_l (1 or ρ_l)`, with slopes `ρ` constant on classes and in `(0, 1)`,
and with equal row sums of its Hadamard powers. The slopes take values among
distinct `r_1, …, r_g`; as in the proof of Lemma 34.7, these are all slopes of
all classes together.

* `powerKernel`: `σ_a⁻¹ N^{∘a} = kern (t(a))`, `t_r(a) = (1 − r^a)/(1 + r^a)`;
* `word_eq_kern`: a stacking word is the kernel with the products of the
  parameters;
* `isotropic_mem_closure`: exponents `a_k ≥ 1` such that for every `z ≠ −1`,
  `R(z)/(1 + z)^e` lies in the polynomial closure of the stacking words,
  where `R(z)(u, v) = [F u v] h⁻¹ z^{d(φ u, φ v)}` (`isoKernel`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix
open Classical

namespace CubeChart

variable {C : Type} [Fintype C] {e : ℕ} (K : CubeChart C e)

/-- Parameters constant on the classes. -/
def ClassConst (T : C → Fin e → ℝ) : Prop := ∀ u w, K.F u w → T u = T w

/-- The product of two class-constant parameter families is class constant. -/
theorem ClassConst.mul {T T' : C → Fin e → ℝ} (h : K.ClassConst T) (h' : K.ClassConst T') :
    K.ClassConst (T * T') := fun u w huw => by
  show T u * T' u = T w * T' w
  rw [h u w huw, h' u w huw]

/-- A power of a class-constant parameter family is class constant. -/
theorem ClassConst.pow {T : C → Fin e → ℝ} (h : K.ClassConst T) (m : ℕ) :
    K.ClassConst (T ^ m) := fun u w huw => by
  show T u ^ m = T w ^ m
  rw [h u w huw]

/-- The `(m + 1)`-st power of a class-constant kernel is the kernel of the entrywise power of its
    parameters. -/
theorem kern_pow {T : C → Fin e → ℝ} (h : K.ClassConst T) (m : ℕ) :
    K.kern T ^ (m + 1) = K.kern (T ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, K.kern_mul _ _ h, ← pow_succ]

/-- **A stacking word is a kernel.** -/
theorem word_eq_kern : ∀ (g : ℕ) (T : Fin (g + 1) → C → Fin e → ℝ),
    (∀ k, K.ClassConst (T k)) → ∀ n : Fin (g + 1) → ℕ,
      (List.ofFn fun k => K.kern (T k) ^ (n k + 1)).prod =
        K.kern (∏ k, T k ^ (n k + 1))
  | 0, T, hT, n => by
    simp [K.kern_pow (hT 0)]
  | g + 1, T, hT, n => by
    rw [List.ofFn_succ, List.prod_cons,
      word_eq_kern g (fun k => T k.succ) (fun k => hT k.succ) (fun k => n k.succ),
      K.kern_pow (hT 0), K.kern_mul _ _]
    · congr 1
      simp only [Fin.prod_univ_succ]
    · have : ∀ (s : Finset (Fin (g + 1))), K.ClassConst (∏ k ∈ s, T k.succ ^ (n k.succ + 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro u w _; simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact CubeChart.ClassConst.mul K (CubeChart.ClassConst.pow K (hT a.succ) _) ih
      exact this Finset.univ

/-- The kernel `R(z)/(1+z)^e`-type entries: `R(z)(u, v) = [F u v] h⁻¹ z^{d}`. -/
def isoKernel (z : ℝ) : Matrix C C ℝ := fun u v =>
  if K.F u v then (K.h : ℝ)⁻¹ * ∏ l, (if K.φ u l = K.φ v l then 1 else z) else 0

/-- For `z ≠ -1`, the kernel with parameters `(1 - z) / (1 + z)` is `(1 + z) ^ (-e)` times the
    isotropic kernel. -/
theorem kern_isotropic (z : ℝ) (hz : z ≠ -1) :
    K.kern (fun _ _ => (1 - z) / (1 + z)) = ((1 + z) ^ e)⁻¹ • K.isoKernel z := by
  have h1 : (1 + z) ≠ 0 := fun h => hz (by linarith)
  ext u v
  simp only [kern, isoKernel, Matrix.smul_apply, smul_eq_mul]
  split_ifs with huv
  · have hfac : ∀ l, (1 + agree (K.φ u l) (K.φ v l) * ((1 - z) / (1 + z))) / 2 =
        (if K.φ u l = K.φ v l then 1 else z) / (1 + z) := by
      intro l
      unfold agree
      split_ifs <;> field_simp <;> ring
    rw [Finset.prod_congr rfl (fun l _ => hfac l), Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    field_simp
  · simp

end CubeChart

variable {C : Type} [Fintype C] {e : ℕ} (K : CubeChart C e)

/-- An Ising matrix on the classes of a cube chart. -/
structure IsingOn (N : Matrix C C ℝ) where
  c : ℝ
  c_pos : 0 < c
  ρ : C → Fin e → ℝ
  ρ_pos : ∀ u l, 0 < ρ u l
  ρ_lt_one : ∀ u l, ρ u l < 1
  ρ_const : K.ClassConst ρ
  form : ∀ u v, N u v = if K.F u v then c * isingEntry (ρ u) (K.φ u) (K.φ v) else 0

namespace IsingOn

variable {K} {N : Matrix C C ℝ} (I : IsingOn K N)

/-- A sum over `ZMod 2` is the sum of the two values. -/
theorem sum_zmod2 (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- Summing `1` at `x` and `r` elsewhere over `ZMod 2` gives `1 + r`. -/
theorem sum_if_eq (x : ZMod 2) (r : ℝ) : ∑ b : ZMod 2, (if x = b then 1 else r) = 1 + r := by
  rw [sum_zmod2]
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 x with rfl | rfl
  all_goals (simp (config := {decide := true}); try ring)

/-- The entries of a Hadamard power on the support. -/
theorem pow_entry (a : ℕ) (u v : C) :
    N u v ^ (a + 1) = if K.F u v then I.c ^ (a + 1) *
      ∏ l, (if K.φ u l = K.φ v l then 1 else I.ρ u l ^ (a + 1)) else 0 := by
  rw [I.form u v]
  split_ifs with h
  · unfold isingEntry
    rw [mul_pow, ← Finset.prod_pow]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  · simp

/-- The row sum of `N^{∘(a+1)}`. -/
theorem rowSum_pow (a : ℕ) (u : C) :
    ∑ v, N u v ^ (a + 1) = I.c ^ (a + 1) * K.h * ∏ l, (1 + I.ρ u l ^ (a + 1)) := by
  simp only [I.pow_entry a u]
  rw [K.sum_class u (fun x => I.c ^ (a + 1) *
    ∏ l, (if K.φ u l = x l then 1 else I.ρ u l ^ (a + 1)))]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun l (b : ZMod 2) =>
    if K.φ u l = b then (1 : ℝ) else I.ρ u l ^ (a + 1))]
  simp only [sum_if_eq]
  ring

/-- The normalized Hadamard power `B_a = σ_a⁻¹ N^{∘a}`, with `σ_a` the row
sum at a base colour. -/
def powerMatrix (N : Matrix C C ℝ) (u₀ : C) (a : ℕ) : Matrix C C ℝ :=
  (∑ v, N u₀ v ^ (a + 1))⁻¹ • Matrix.of fun u v => N u v ^ (a + 1)

/-- **`B_a` is the kernel with parameters `t_ρ(a)`**, given equal row sums. -/
theorem powerMatrix_eq_kern (u₀ : C) (a : ℕ)
    (rows : ∀ u, ∑ v, N u v ^ (a + 1) = ∑ v, N u₀ v ^ (a + 1)) :
    powerMatrix N u₀ a = K.kern (fun u l => stackRatio (I.ρ u l) (a + 1)) := by
  ext u v
  simp only [powerMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, CubeChart.kern]
  rw [← rows u, I.rowSum_pow a u, I.pow_entry a u v]
  have hc : I.c ^ (a + 1) ≠ 0 := pow_ne_zero _ I.c_pos.ne'
  have hh : (K.h : ℝ) ≠ 0 := by exact_mod_cast K.h_pos.ne'
  have hp : ∀ l, (1 + I.ρ u l ^ (a + 1)) ≠ 0 := fun l => by
    have := pow_pos (I.ρ_pos u l) (a + 1); linarith
  have hfac : ∀ l, (1 + CubeChart.agree (K.φ u l) (K.φ v l) * stackRatio (I.ρ u l) (a + 1)) / 2 =
      (if K.φ u l = K.φ v l then 1 else I.ρ u l ^ (a + 1)) / (1 + I.ρ u l ^ (a + 1)) := by
    intro l
    have := hp l
    unfold stackRatio CubeChart.agree
    split_ifs <;> field_simp <;> ring
  have hprod : ∏ l, (1 + I.ρ u l ^ (a + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hp l
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun l _ => hfac l), Finset.prod_div_distrib]
    field_simp
  · simp

end IsingOn

/-- **(Lemma 34.7), the isotropic family**: there are exponents `a_k ≥ 1` such
that, for every `z ≠ −1`, `R(z)/(1 + z)^e` lies in the polynomial closure of
the stacking words `∏_k B_{a_k}^{n_k + 1}`. The slopes take values among the
distinct `r_1, …, r_{g+1}` in `(0, 1)`. -/
theorem isotropic_mem_closure {N : Matrix C C ℝ} (I : IsingOn K N) (u₀ : C) {g : ℕ}
    (r : Fin (g + 1) → ℝ) (hr : ∀ j, 0 < r j ∧ r j < 1) (hinj : Function.Injective r)
    (hcover : ∀ u l, ∃ j, r j = I.ρ u l)
    (rows : ∀ m : ℕ, ∀ u, ∑ v, N u v ^ (m + 1) = ∑ v, N u₀ v ^ (m + 1)) :
    ∃ a : Fin (g + 1) → ℕ, ∀ z : ℝ, z ≠ -1 →
      (fun p : C × C => ((1 + z) ^ e)⁻¹ * K.isoKernel z p.1 p.2) ∈
        SymPlGH.polynomialClosure (Set.range fun n : Fin (g + 1) → ℕ => fun p : C × C =>
          (List.ofFn fun k => IsingOn.powerMatrix N u₀ (a k) ^ (n k + 1)).prod p.1 p.2) := by
  obtain ⟨a, ha, hdet⟩ := exists_logDet_ne_zero r hr hinj
  -- `a k ≥ 1`; write `a k = b k + 1`
  let b : Fin (g + 1) → ℕ := fun k => a k - 1
  have hab : ∀ k, a k = b k + 1 := fun k => by have := ha k; show a k = a k - 1 + 1; omega
  refine ⟨b, fun z hz => ?_⟩
  -- the slope index
  let idx : C → Fin e → Fin (g + 1) := fun u l => Classical.choose (hcover u l)
  have hidx : ∀ u l, r (idx u l) = I.ρ u l := fun u l => Classical.choose_spec (hcover u l)
  have idx_const : ∀ u w, K.F u w → idx u = idx w := by
    intro u w huw
    funext l
    apply hinj
    rw [hidx, hidx, I.ρ_const u w huw]
  -- the parameters of the stacking words
  let t : Fin (g + 1) → Fin (g + 1) → ℝ := fun j k => stackRatio (r j) (a k)
  have ht : ∀ j k, 0 < t j k := by
    intro j k
    have h1 : 0 < r j ^ a k := pow_pos (hr j).1 _
    have h2 : r j ^ a k < 1 := pow_lt_one₀ (hr j).1.le (hr j).2 (by have := ha k; omega)
    exact div_pos (by linarith) (by linarith)
  let pts : (Fin (g + 1) → ℕ) → Fin (g + 1) → ℝ := fun n j => ∏ k, t j k ^ (n k + 1)
  have dense : ∀ P : MvPolynomial (Fin (g + 1)) ℝ, (∀ n, MvPolynomial.eval (pts n) P = 0) → P = 0 :=
    fun P hP => eq_zero_of_eval_powers t ht hdet P hP
  -- the entry polynomials
  let poly : C × C → MvPolynomial (Fin (g + 1)) ℝ := fun p =>
    if K.F p.1 p.2 then MvPolynomial.C ((K.h : ℝ)⁻¹) * ∏ l, (MvPolynomial.C (1 / 2 : ℝ) *
      (1 + MvPolynomial.C (CubeChart.agree (K.φ p.1 l) (K.φ p.2 l)) *
        MvPolynomial.X (idx p.1 l))) else 0
  have eval_poly : ∀ (y : Fin (g + 1) → ℝ) (p : C × C),
      MvPolynomial.eval y (poly p) = K.kern (fun u l => y (idx u l)) p.1 p.2 := by
    intro y p
    simp only [poly, CubeChart.kern]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, map_prod, map_add, map_one, MvPolynomial.eval_X]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      ring
    · simp
  have hclos := mem_polynomialClosure_of_dense pts dense poly (fun _ => (1 - z) / (1 + z))
  -- identify the two sides
  have hleft : (fun p : C × C => MvPolynomial.eval (fun _ => (1 - z) / (1 + z)) (poly p)) =
      fun p => ((1 + z) ^ e)⁻¹ * K.isoKernel z p.1 p.2 := by
    funext p
    rw [eval_poly]
    have := congrFun (congrFun (K.kern_isotropic z hz) p.1) p.2
    simpa [Matrix.smul_apply] using this
  have hT : ∀ k, K.ClassConst (fun u l => stackRatio (I.ρ u l) (b k + 1)) := by
    intro k u w huw
    funext l
    show stackRatio (I.ρ u l) _ = stackRatio (I.ρ w l) _
    rw [I.ρ_const u w huw]
  have hright : (fun n => fun p : C × C => MvPolynomial.eval (pts n) (poly p)) =
      fun n => fun p : C × C =>
        (List.ofFn fun k => IsingOn.powerMatrix N u₀ (b k) ^ (n k + 1)).prod p.1 p.2 := by
    funext n p
    rw [eval_poly]
    have hw : (List.ofFn fun k => IsingOn.powerMatrix N u₀ (b k) ^ (n k + 1)) =
        List.ofFn fun k => K.kern (fun u l => stackRatio (I.ρ u l) (b k + 1)) ^ (n k + 1) := by
      congr 1
      funext k
      rw [I.powerMatrix_eq_kern u₀ (b k) (rows (b k))]
    rw [hw, K.word_eq_kern g _ hT n]
    congr 1
    funext u l
    simp only [pts, t, Finset.prod_apply, Pi.pow_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hidx, hab]
  rw [hleft, hright] at hclos
  exact hclos


end SymPlGH.Hardness.Ordinary.Chart
