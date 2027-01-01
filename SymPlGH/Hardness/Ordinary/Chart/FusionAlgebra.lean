module

public import SymPlGH.Hardness.Ordinary.Chart.StationaryWalsh
public import SymPlGH.Hardness.Ordinary.QuadPhase

@[expose] public section

attribute [local simp] Function.swap

/-!
# Moving blocks and the fusion phases

See Lemma 35.10. If
`F(x, y) = f_p(x) g_q(y) (-1)^{xᵀ P y}` has its two-variable Walsh transform
supported on the labels `(v, τ v)` for a coordinate permutation `τ`, then
`F(x, y) = f(x + ψ y)` for a coordinate permutation `ψ`; so `f_p` does not
depend on `p` (`fusion_functional`), and `f(x + w) = f(x) f(w) (-1)^{xᵀ B w}`
for a permutation matrix `B`, which makes `f` a proper `ℤ/4` quadratic phase
(`isQuadPhase_of_functional`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {e : ℕ}

/-- Coordinate permutation of a cube label: `(permCube π x) c = x (π⁻¹ c)`. -/
def permCube (π : Equiv.Perm (Fin e)) (x : Cube e) : Cube e := fun c => x (π.symm c)

/-- Permuting coordinates fixes the origin of the cube. -/
@[simp] theorem permCube_zero (π : Equiv.Perm (Fin e)) : permCube π 0 = 0 := rfl

/-- Permuting by `π⁻¹` after `π` is the identity. -/
theorem permCube_symm' (π : Equiv.Perm (Fin e)) (x : Cube e) :
    permCube π.symm (permCube π x) = x := by
  funext c; simp [permCube]

/-- The character of a permuted point is the character at the inversely permuted argument. -/
theorem walsh_permCube (π : Equiv.Perm (Fin e)) (v y : Cube e) :
    walsh (permCube π v) y = walsh v (permCube π.symm y) := by
  unfold walsh permCube
  congr 1
  rw [← Equiv.sum_comp π]
  simp

/-- **Two-variable Walsh inversion.** -/
theorem walsh2_inversion (F : Cube e → Cube e → ℂ) (x y : Cube e) :
    F x y = ((2 : ℂ) ^ e)⁻¹ * ((2 : ℂ) ^ e)⁻¹ *
      ∑ v, ∑ v', walsh2 F v v' * walsh v x * walsh v' y := by
  rw [walsh_inversion (F x) y]
  have hG : ∀ v', wcoef (F x) v' = ((2 : ℂ) ^ e)⁻¹ * ∑ v, walsh2 F v v' * walsh v x := by
    intro v'
    have := walsh_inversion (fun x' => wcoef (F x') v') x
    rw [this]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    unfold wcoef walsh2
    rw [Finset.sum_congr rfl fun x' _ => Finset.sum_mul _ _ _]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring
  simp_rw [hG]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring

/-- **(Lemma 35.10)**: support on matching labels makes the endpoint factor
independent of the residual label and gives its functional equation. -/
theorem fusion_functional {s : ℕ} (f g : Fin s → Cube e → ℂ) (P τ : Equiv.Perm (Fin e))
    (hf0 : ∀ p, f p 0 = 1) (hg0 : ∀ q, g q 0 = 1)
    (hsupp : ∀ p q v v', v' ≠ permCube τ v →
      walsh2 (fun x y => f p x * g q y * (-1 : ℂ) ^ (permPairing P x y).val) v v' = 0) :
    (∀ p p' x, f p x = f p' x) ∧
      ∀ p x w, f p (x + w) = f p x * f p w * (-1 : ℂ) ^ (permPairing P x (permCube τ w)).val := by
  have hP0 : ∀ x, (-1 : ℂ) ^ (permPairing P x 0).val = 1 := fun x => by simp [permPairing]
  have hform : ∀ p q x y, f p x * g q y * (-1 : ℂ) ^ (permPairing P x y).val =
      f p (x + permCube τ.symm y) := by
    intro p q
    set F : Cube e → Cube e → ℂ := fun x y => f p x * g q y * (-1 : ℂ) ^ (permPairing P x y).val
    set Φ : Cube e → ℂ := fun w => ((2 : ℂ) ^ e)⁻¹ * ((2 : ℂ) ^ e)⁻¹ *
      ∑ v, walsh2 F v (permCube τ v) * walsh v w
    have key : ∀ x y, F x y = Φ (x + permCube τ.symm y) := by
      intro x y
      rw [walsh2_inversion F x y]
      simp only [Φ]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (permCube τ v)]
      · rw [walsh_permCube, walsh_add_right]; ring
      · intro v' _ hv'; rw [hsupp p q v v' hv']; ring
      · simp
    have hΦ : ∀ x, Φ x = f p x := by
      intro x
      have := key x 0
      simp only [F, hg0, hP0, mul_one, permCube_zero, add_zero] at this
      exact this.symm
    intro x y
    change F x y = _
    rw [key, hΦ]
  have hg : ∀ p q y, g q y = f p (permCube τ.symm y) := by
    intro p q y
    have := hform p q 0 y
    rw [hf0, one_mul, zero_add] at this
    simpa [permPairing] using this
  refine ⟨fun p p' x => ?_, fun p x w => ?_⟩
  · have h1 := hg p p (permCube τ x)
    have h2 := hg p' p (permCube τ x)
    rw [show permCube τ.symm (permCube τ x) = x from permCube_symm' τ x] at h1 h2
    rw [← h1, h2]
  · have h := hform p p x (permCube τ w)
    rw [show permCube τ.symm (permCube τ w) = w from permCube_symm' τ w] at h
    rw [← h, hg p p (permCube τ w), show permCube τ.symm (permCube τ w) = w from permCube_symm' τ w]

/-! ### Quadratic phases from the functional equation -/

/-- Flipping a zero coordinate `d` adds `l_d` to the linear sum. -/
theorem linSum_add_unitVec (l : Fin e → ZMod 4) {x : Cube e} {d : Fin e} (hx : x d = 0) :
    linSum l (x + unitVec d) = linSum l x + l d := by
  unfold linSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), ← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
  have hrest : ∑ c ∈ Finset.univ.erase d, l c * (((x + unitVec d) c).val : ZMod 4) =
      ∑ c ∈ Finset.univ.erase d, l c * ((x c).val : ZMod 4) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [add_unitVec_apply, ite_eq_right (Finset.ne_of_mem_erase hc)]
  rw [hrest, add_unitVec_apply, ite_eq_left rfl, hx]
  have h1 : ((0 + 1 : ZMod 2).val : ZMod 4) = 1 := rfl
  have h0 : ((0 : ZMod 2).val : ZMod 4) = 0 := rfl
  rw [h1, h0]; ring

/-- Flipping coordinate `d` changes the quadratic sum by its polar with `x` plus `Q_dd`. -/
theorem quadSum_add_unitVec (Q : Fin e → Fin e → ZMod 2) (x : Cube e) (d : Fin e) :
    quadSum Q (x + unitVec d) = quadSum Q x + ∑ c, (Q c d + Q d c) * x c + Q d d := by
  unfold quadSum
  have hterm : ∀ c c', Q c c' * (x + unitVec d) c * (x + unitVec d) c' =
      Q c c' * x c * x c' + Q c c' * x c * unitVec d c' + Q c c' * unitVec d c * x c' +
        Q c c' * unitVec d c * unitVec d c' := by
    intro c c'; simp only [Pi.add_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∀ c, ∑ c', Q c c' * x c * unitVec d c' = Q c d * x c := by
    intro c
    rw [Finset.sum_eq_single d]
    · rw [unitVec_self, mul_one]
    · intro b _ hb; rw [unitVec_ne hb, mul_zero]
    · simp
  have h2 : ∑ c, ∑ c', Q c c' * unitVec d c * x c' = ∑ c', Q d c' * x c' := by
    rw [Finset.sum_eq_single d]
    · exact Finset.sum_congr rfl fun c' _ => by rw [unitVec_self, mul_one]
    · intro b _ hb; exact Finset.sum_eq_zero fun c' _ => by rw [unitVec_ne hb, mul_zero, zero_mul]
    · simp
  have h3 : ∑ c, ∑ c', Q c c' * unitVec d c * unitVec d c' = Q d d := by
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single d]
      · rw [unitVec_self, mul_one, mul_one]
      · intro b _ hb; rw [unitVec_ne hb, mul_zero]
      · simp
    · intro b _ hb; exact Finset.sum_eq_zero fun c' _ => by rw [unitVec_ne hb, mul_zero, zero_mul]
    · simp
  simp_rw [h1]
  rw [h2, h3]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- A complex number whose square is `±1` is a power of `i`. -/
theorem exists_ipow_of_sq {z : ℂ} (h : z ^ 2 = 1 ∨ z ^ 2 = -1) : ∃ l : ZMod 4, ipow l = z := by
  rcases h with h | h
  · have : (z - 1) * (z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact ⟨0, by rw [ipow_zero]; linear_combination -h1⟩
    · refine ⟨2, ?_⟩
      have : ipow 2 = -1 := by
        simp only [ipow]; rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
      rw [this]; linear_combination -h1
  · have : (z - Complex.I) * (z + Complex.I) = 0 := by linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp this with h1 | h1
    · refine ⟨1, ?_⟩
      have : ipow 1 = Complex.I := by
        simp only [ipow]; rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
      rw [this]; linear_combination -h1
    · refine ⟨3, ?_⟩
      have : ipow 3 = -Complex.I := by
        simp only [ipow]
        rw [show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.I_sq]; ring
      rw [this]; linear_combination -h1

/-- Equal signs come from equal bits. -/
theorem sign_val_inj {a b : ZMod 2} (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · change (-1 : ℂ) ^ 0 = (-1) ^ 1 at h; norm_num at h
  · change (-1 : ℂ) ^ 1 = (-1) ^ 0 at h; norm_num at h
  · rfl

/-- **A phase with a permutation-bilinear defect is in `Q_e`** (Lemma 35.10). -/
theorem isQuadPhase_of_functional (f : Cube e → ℂ) (ρ : Equiv.Perm (Fin e)) (h0 : f 0 = 1)
    (hfun : ∀ x w, f (x + w) = f x * f w * (-1 : ℂ) ^ (permPairing ρ x w).val) :
    IsQuadPhase f := by
  set β := fun x w => permPairing ρ x w
  have hsq : ∀ b : ZMod 2, (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := fun b => by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hne : ∀ x, f x ≠ 0 := by
    intro x hx
    have := hfun x x
    rw [cube_add_self, h0, hx] at this
    simp at this
  have hsymm : ∀ x w, β x w = β w x := by
    intro x w
    have h1 := hfun x w
    have h2 := hfun w x
    rw [add_comm, h1] at h2
    apply sign_val_inj
    have : f x * f w * ((-1 : ℂ) ^ (β x w).val - (-1 : ℂ) ^ (β w x).val) = 0 := by
      linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (hne x) (hne w)))
  have hl : ∀ c, ∃ l : ZMod 4, ipow l = f (unitVec c) := by
    intro c
    apply exists_ipow_of_sq
    have h := hfun (unitVec c) (unitVec c)
    rw [cube_add_self, h0] at h
    rcases zmod2_cases (β (unitVec c) (unitVec c)) with hb | hb
    · left
      have : (-1 : ℂ) ^ (β (unitVec c) (unitVec c)).val = 1 := by
        rw [hb, show (0 : ZMod 2).val = 0 from rfl, pow_zero]
      rw [this] at h; linear_combination -h
    · right
      have : (-1 : ℂ) ^ (β (unitVec c) (unitVec c)).val = -1 := by
        rw [hb, show (1 : ZMod 2).val = 1 from rfl, pow_one]
      rw [this] at h; linear_combination h
  choose l hlc using hl
  set Q : Fin e → Fin e → ZMod 2 := fun c d => if c < d then β (unitVec c) (unitVec d) else 0
  have hβunit : ∀ x d, β x (unitVec d) = ∑ c, x c * β (unitVec c) (unitVec d) := by
    intro x d
    simp only [β, permPairing]
    refine Finset.sum_congr rfl fun c _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    rw [Finset.sum_eq_single c]
    · simp [unitVec_self]
    · intro b _ hb; simp [unitVec_ne hb]
    · simp
  have hQ : ∀ x d, x d = 0 → ∑ c, (Q c d + Q d c) * x c + Q d d = β x (unitVec d) := by
    intro x d hxd
    rw [hβunit]
    have hdd : Q d d = 0 := by simp [Q]
    rw [hdd, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcd : c = d
    · subst hcd; rw [hxd]; ring
    · rcases lt_or_gt_of_ne hcd with hlt | hgt
      · simp only [Q, ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]; ring
      · simp only [Q, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add, hsymm (unitVec d)]; ring
  rw [isQuadPhase_iff]
  refine ⟨l, Q, ?_⟩
  have main : ∀ n, ∀ x : Cube e, hamming x = n → f x = ipow (linSum l x + twoEmb (quadSum Q x)) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [eq_zero_of_hamming_eq_zero hx, h0]
      simp [linSum, quadSum, ipow_zero]
    | succ n ih =>
      intro x hx
      obtain ⟨d, hd⟩ : ∃ d, x d ≠ 0 := by
        by_contra hno; push Not at hno
        rw [show x = 0 from funext hno, hamming_zero] at hx
        exact absurd hx (Nat.succ_ne_zero n).symm
      have hd1 := zmod2_eq_one_of_ne_zero hd
      have hxn : hamming (x + unitVec d) = n := by
        have := hamming_add_unitVec_of_one hd1; omega
      obtain ⟨x', hx'd, hx'n, rfl⟩ : ∃ x', x' d = 0 ∧ hamming x' = n ∧ x = x' + unitVec d := by
        refine ⟨x + unitVec d, ?_, hxn, by simp [add_assoc, cube_add_self]⟩
        simp only [add_unitVec_apply, hd1]; decide
      rw [hfun, ih x' hx'n, linSum_add_unitVec l hx'd, quadSum_add_unitVec, add_assoc (quadSum Q x'),
        hQ x' d hx'd,
        ← hlc d, SymPlGH.Hardness.Ordinary.neg_one_pow_val, ← ipow_add, ← ipow_add, map_add]
      congr 1; ring
  exact fun x => main (hamming x) x rfl

end SymPlGH.Hardness.Ordinary.Chart
