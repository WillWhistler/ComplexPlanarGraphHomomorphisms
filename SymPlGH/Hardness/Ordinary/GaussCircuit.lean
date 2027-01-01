module

public import SymPlGH.Hardness.Ordinary.Conditioning
public import SymPlGH.Hardness.Ordinary.GaussSum
public import SymPlGH.Hardness.Ordinary.TraceUnits
public import SymPlGH.Hardness.Ordinary.ChartAssemblyProof
public import SymPlGH.Hardness.Ordinary.QuadPhase

/-!
# Gauss circuits and their traces (Lemma 38.6)

Lemma 38.6, with Lemma 31.4 for the squared norm.

A **phase form** on a finite set of Boolean variables is
`Q(v) = c + Σ_j l_j v_j + 2 Σ_{j,j'} B_{jj'} v_j v_{j'}` modulo four, with
`l_j ∈ ℤ/4` and `B` over `𝔽₂`: constant, linear and even mixed terms (Section 34: the members of `Q_e` are `i^{Q}` for
such `Q`). Phase forms are closed
under substitution of variables (`PhaseForm.pull`), including
identification, and under sums; their polar form is twice an `𝔽₂`-bilinear
form (`PhaseForm.polar`). A **pure Gauss circuit** is a matrix on the cube
whose entries are `Σ_z i^{Q(x, y, z)}`. Products of pure circuits are pure
circuits and the trace of a pure circuit is a Boolean Gauss sum. By the
Lemma 10.8 squared norm, a nonzero Gauss sum `A` satisfies
`A Ā = 2^m`, so it is a unit of any ring containing `i` and `1/2`
(`gaussSumK_isRingUnit`). Hence `pureCircuit_word_trace_unit`, the
statement of C4 for words of length at least one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Matrix ComplexConjugate

/-! ### Phase forms -/

/-- A phase form modulo four on the Boolean variables `V`. -/
structure PhaseForm (V : Type) where
  l : V → ZMod 4
  B : V → V → ZMod 2
  c : ZMod 4

namespace PhaseForm

variable {V W : Type} [Fintype V] [Fintype W]

/-- Its value. -/
def eval (Q : PhaseForm V) (v : V → ZMod 2) : ZMod 4 :=
  Q.c + ∑ j, Q.l j * ((v j).val : ZMod 4) + twoEmb (∑ j, ∑ j', Q.B j j' * v j * v j')

/-- The sum of two phase forms. -/
def add (Q Q' : PhaseForm V) : PhaseForm V := ⟨Q.l + Q'.l, Q.B + Q'.B, Q.c + Q'.c⟩

/-- The evaluation of a sum of phase forms is the sum of the evaluations. -/
theorem eval_add (Q Q' : PhaseForm V) (v : V → ZMod 2) :
    (Q.add Q').eval v = Q.eval v + Q'.eval v := by
  simp only [eval, add, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
  ring

/-- The negated phase form. -/
def neg (Q : PhaseForm V) : PhaseForm V := ⟨-Q.l, Q.B, -Q.c⟩

/-- Twice a bit is its own negative in `ZMod 4`. -/
alias twoEmb_neg := SymPlGH.Hardness.Ordinary.twoEmb_neg'

/-- The evaluation of a negated phase form is the negated evaluation. -/
theorem eval_neg (Q : PhaseForm V) (v : V → ZMod 2) : Q.neg.eval v = -Q.eval v := by
  simp only [eval, neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linear_combination (-1 : ZMod 4) * twoEmb_neg (∑ j, ∑ j', Q.B j j' * v j * v j')

variable [DecidableEq W]

/-- Substitution of variables along `σ : V → W` (identifications allowed). -/
def pull (Q : PhaseForm V) (σ : V → W) : PhaseForm W where
  l w := ∑ j ∈ Finset.univ.filter (fun j => σ j = w), Q.l j
  B w w' := ∑ j ∈ Finset.univ.filter (fun j => σ j = w),
    ∑ j' ∈ Finset.univ.filter (fun j' => σ j' = w'), Q.B j j'
  c := Q.c

/-- The evaluation of a pulled-back phase form is the evaluation at the composed vector. -/
theorem eval_pull (Q : PhaseForm V) (σ : V → W) (v : W → ZMod 2) :
    (Q.pull σ).eval v = Q.eval (v ∘ σ) := by
  simp only [eval, pull, Function.comp_apply]
  congr 1
  · congr 1
    simp only [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ σ (fun j => Q.l j * ((v (σ j)).val : ZMod 4))]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  · congr 1
    symm
    calc ∑ j, ∑ j', Q.B j j' * v (σ j) * v (σ j')
        = ∑ w, ∑ j ∈ Finset.univ.filter (fun j => σ j = w), ∑ j', Q.B j j' * v (σ j) * v (σ j') :=
          (Finset.sum_fiberwise Finset.univ σ _).symm
      _ = ∑ w, ∑ j ∈ Finset.univ.filter (fun j => σ j = w), ∑ w',
            ∑ j' ∈ Finset.univ.filter (fun j' => σ j' = w'), Q.B j j' * v w * v w' := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_fiberwise Finset.univ σ]
          refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun j' hj' => ?_
          rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj').2]
      _ = ∑ w, ∑ w', (∑ j ∈ Finset.univ.filter (fun j => σ j = w),
            ∑ j' ∈ Finset.univ.filter (fun j' => σ j' = w'), Q.B j j') * v w * v w' := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]

end PhaseForm

/-! ### The polar form -/

section Polar

variable {V : Type} [Fintype V]

/-- The polar of a linear term `r · a` in `ZMod 4` is twice the product of the reduction of `r`
    with `a b`. -/
theorem lin_polar : ∀ (r : ZMod 4) (a b : ZMod 2),
    r * ((a + b).val : ZMod 4) - r * (a.val : ZMod 4) - r * (b.val : ZMod 4) =
      twoEmb ((r.val : ZMod 2) * a * b) := by
  decide

/-- The bilinear form of the polar identity. -/
def polarFun (Q : PhaseForm V) (z h : V → ZMod 2) : ZMod 2 :=
  ∑ j, ((Q.l j).val : ZMod 2) * z j * h j + ∑ j, ∑ j', Q.B j j' * (z j * h j' + h j * z j')

/-- The polar of a phase form at `z, h` is twice its bilinear polar function. -/
theorem PhaseForm.polar (Q : PhaseForm V) (z h : V → ZMod 2) :
    Q.eval (z + h) - Q.eval z - Q.eval h + Q.eval 0 = twoEmb (polarFun Q z h) := by
  simp only [PhaseForm.eval, Pi.add_apply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
    Finset.sum_const_zero, map_zero, add_zero, polarFun, map_add, map_sum]
  have hlin : ∀ j, Q.l j * (((z j + h j).val : ℕ) : ZMod 4) - Q.l j * ((z j).val : ZMod 4) -
      Q.l j * ((h j).val : ZMod 4) = twoEmb (((Q.l j).val : ZMod 2) * z j * h j) :=
    fun j => lin_polar _ _ _
  have hq : ∀ j j', twoEmb (Q.B j j' * (z j + h j) * (z j' + h j')) - twoEmb (Q.B j j' * z j * z j') -
      twoEmb (Q.B j j' * h j * h j') = twoEmb (Q.B j j' * (z j * h j' + h j * z j')) := by
    intro j j'
    rw [← map_sub, ← map_sub]
    congr 1
    ring
  rw [← Finset.sum_congr rfl fun j _ => hlin j, ← Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun j' _ => hq j j']
  simp only [Finset.sum_sub_distrib]
  ring

end Polar

/-! ### Gauss sums in a number field -/

section Field

variable {K : Type} [Field K] (iK : K)

/-- `i` to a residue modulo four, in `K`. -/
def kpow (a : ZMod 4) : K := iK ^ a.val

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The Gauss sum `Σ_v i^{Q(v)}` in `K`. -/
def gaussSumK (Q : PhaseForm V) : K := ∑ v : V → ZMod 2, kpow iK (Q.eval v)

variable {iK}

/-- A ring homomorphism sending `iK` to `i` sends `iK ^ a` to `i ^ a`. -/
theorem map_kpow (φ : K →+* ℂ) (hφ : φ iK = Complex.I) (a : ZMod 4) :
    φ (kpow iK a) = ipow a := by
  simp [kpow, ipow, hφ]

/-- The powers of `iK` are additive in the exponent. -/
theorem kpow_add (hφ' : ∃ φ : K →+* ℂ, φ iK = Complex.I) (a b : ZMod 4) :
    kpow iK (a + b) = kpow iK a * kpow iK b := by
  obtain ⟨φ, hφ⟩ := hφ'
  apply φ.injective
  rw [map_mul, map_kpow φ hφ, map_kpow φ hφ, map_kpow φ hφ, ipow_add]

/-- The Gaussian sum in `K` maps to the complex Gaussian sum of the phase form. -/
theorem map_gaussSumK (φ : K →+* ℂ) (hφ : φ iK = Complex.I) (Q : PhaseForm V) :
    φ (gaussSumK iK Q) = ∑ v : V → ZMod 2, ipow (Q.eval v) := by
  simp [gaussSumK, map_kpow φ hφ]

/-- The matrix of the polar bilinear form. -/
def polarMatrix (Q : PhaseForm V) : Matrix V V (ZMod 2) :=
  fun j j' => (if j = j' then ((Q.l j).val : ZMod 2) else 0) + Q.B j j' + Q.B j' j

/-- The polar function is the bilinear form of the polar matrix. -/
theorem polarFun_eq (Q : PhaseForm V) (z h : V → ZMod 2) :
    polarFun Q z h = ∑ j, ∑ j', z j * polarMatrix Q j j' * h j' := by
  simp only [polarFun, polarMatrix, mul_add, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ j, ∑ j', z j * (if j = j' then ((Q.l j).val : ZMod 2) else 0) * h j' =
      ∑ j, ((Q.l j).val : ZMod 2) * z j * h j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have e2 : ∑ j, ∑ j', Q.B j j' * (h j * z j') = ∑ j, ∑ j', z j * Q.B j' j * h j' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have e3 : ∑ j, ∑ j', Q.B j j' * (z j * h j') = ∑ j, ∑ j', z j * Q.B j j' * h j' :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [e1, e2, e3]
  ring

/-- The squared norm in `ℂ` over `Fin n` Lemma 10.8. -/
theorem gaussSum_eval_mul_conj {n : ℕ} (Q : PhaseForm (Fin n)) :
    ∃ m : ℕ, gaussSum Q.eval * conj (gaussSum Q.eval) = 0 ∨
      gaussSum Q.eval * conj (gaussSum Q.eval) = (2 : ℂ) ^ m := by
  let D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun z h => ∑ j, ∑ j', z j * polarMatrix Q j j' * h j')
      (fun z z' h => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c z h => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring)
      (fun z h h' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c z h => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring)
  have hQ : PolarForm Q.eval D := by
    intro z h
    rw [Q.polar z h, polarFun_eq]
    rfl
  exact ⟨_, gaussSum_mul_conj_eq hQ⟩

/-- **The squared norm of a Gauss sum of a phase form, in `K`**: zero or a
power of two Lemma 10.8. -/
theorem gaussSumK_mul_neg (φ : K →+* ℂ) (hφ : φ iK = Complex.I) (Q : PhaseForm V) :
    ∃ m : ℕ, gaussSumK iK Q * gaussSumK iK Q.neg = 0 ∨
      gaussSumK iK Q * gaussSumK iK Q.neg = 2 ^ m := by
  classical
  let e := Fintype.equivFin V
  let Q' : PhaseForm (Fin (Fintype.card V)) := Q.pull e
  have hre : ∀ R : PhaseForm V, gaussSumK iK R = gaussSumK iK (R.pull e) := by
    intro R
    simp only [gaussSumK]
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun v => ?_
    rw [PhaseForm.eval_pull]
    congr 2
    funext j
    simp [Equiv.arrowCongr]
  have hneg : (Q.neg).pull e = (Q.pull e).neg := by
    simp only [PhaseForm.pull, PhaseForm.neg, Pi.neg_apply, Finset.sum_neg_distrib]
    rfl
  obtain ⟨m, hm⟩ := gaussSum_eval_mul_conj Q'
  refine ⟨m, ?_⟩
  rw [hre Q, hre Q.neg, hneg]
  have hφQ : φ (gaussSumK iK Q') = gaussSum Q'.eval := map_gaussSumK φ hφ Q'
  have hφN : φ (gaussSumK iK Q'.neg) = conj (gaussSum Q'.eval) := by
    rw [map_gaussSumK φ hφ, gaussSum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [PhaseForm.eval_neg, ipow_neg]
  rcases hm with h | h
  · left
    apply φ.injective
    rw [map_mul, hφQ, hφN, h, map_zero]
  · right
    apply φ.injective
    rw [map_mul, hφQ, hφN, h, map_pow, map_ofNat]

/-- **A nonzero Gauss sum is a unit** of every ring containing `i` and `1/2`. -/
theorem gaussSumK_isRingUnit (φ : K →+* ℂ) (hφ : φ iK = Complex.I) (Q : PhaseForm V)
    {R : Subring K} (hi : iK ∈ R) (hhalf : (2 : K)⁻¹ ∈ R) (hne : gaussSumK iK Q ≠ 0) :
    IsRingUnit R (gaussSumK iK Q) := by
  have hmem : ∀ P : PhaseForm V, gaussSumK iK P ∈ R := fun P =>
    R.sum_mem fun v _ => R.pow_mem hi _
  obtain ⟨m, hm⟩ := gaussSumK_mul_neg φ hφ Q
  have h2 : (2 : K) ≠ 0 := by
    have : CharZero K := RingHom.charZero φ
    exact two_ne_zero
  rcases hm with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h' | h'
    · exact hne h'
    · have : φ (gaussSumK iK Q.neg) = conj (φ (gaussSumK iK Q)) := by
        rw [map_gaussSumK φ hφ, map_gaussSumK φ hφ, map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [PhaseForm.eval_neg, ipow_neg]
      rw [h', map_zero] at this
      apply hne
      apply φ.injective
      rw [map_zero]
      have := congrArg conj this
      simpa using this.symm
  · refine ⟨hne, hmem Q, ?_⟩
    have hinv : (gaussSumK iK Q)⁻¹ = gaussSumK iK Q.neg * ((2 : K)⁻¹) ^ m := by
      rw [eq_comm, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ h2), ← h]
      field_simp
    rw [hinv]
    exact R.mul_mem (hmem _) (R.pow_mem hhalf _)

end Field

/-! ### Pure Gauss circuits -/

section Circuit

variable {K : Type} [Field K] {iK : K} {e : ℕ}

/-- A **pure Gauss circuit** on the cube: `G(x, y) = Σ_z i^{Q(x, y, z)}` for a
phase form `Q` on the coordinates of `x`, of `y` and on extra variables. -/
def PureCircuit (iK : K) (G : Matrix (Cube e) (Cube e) K) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Q : PhaseForm (Fin e ⊕ Fin e ⊕ V)),
    ∀ x y, G x y = ∑ z : V → ZMod 2, kpow iK (Q.eval (Sum.elim x (Sum.elim y z)))

/-- Products of pure circuits are pure circuits (the middle label becomes a
summed variable). -/
theorem PureCircuit.mul (hφ' : ∃ φ : K →+* ℂ, φ iK = Complex.I) {G1 G2 : Matrix (Cube e) (Cube e) K}
    (h1 : PureCircuit iK G1) (h2 : PureCircuit iK G2) : PureCircuit iK (G1 * G2) := by
  classical
  obtain ⟨V1, _, _, Q1, hG1⟩ := h1
  obtain ⟨V2, _, _, Q2, hG2⟩ := h2
  let W := V1 ⊕ V2 ⊕ Fin e
  let σ1 : Fin e ⊕ Fin e ⊕ V1 → Fin e ⊕ Fin e ⊕ W
    | .inl c => .inl c
    | .inr (.inl c) => .inr (.inr (.inr (.inr c)))
    | .inr (.inr v) => .inr (.inr (.inl v))
  let σ2 : Fin e ⊕ Fin e ⊕ V2 → Fin e ⊕ Fin e ⊕ W
    | .inl c => .inr (.inr (.inr (.inr c)))
    | .inr (.inl c) => .inr (.inl c)
    | .inr (.inr v) => .inr (.inr (.inr (.inl v)))
  refine ⟨W, inferInstance, inferInstance, (Q1.pull σ1).add (Q2.pull σ2), fun x y => ?_⟩
  let e3 : (V1 → ZMod 2) × (V2 → ZMod 2) × (Fin e → ZMod 2) ≃ (W → ZMod 2) :=
    ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow V2 (Fin e) (ZMod 2)).symm).trans
      (Equiv.sumArrowEquivProdArrow V1 (V2 ⊕ Fin e) (ZMod 2)).symm
  simp only [Matrix.mul_apply, hG1, hG2, Finset.sum_mul_sum]
  symm
  rw [← e3.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc ∑ z1, ∑ z2, ∑ m, kpow iK (((Q1.pull σ1).add (Q2.pull σ2)).eval
          (Sum.elim x (Sum.elim y (e3 (z1, z2, m)))))
      = ∑ z1, ∑ m, ∑ z2, kpow iK (((Q1.pull σ1).add (Q2.pull σ2)).eval
          (Sum.elim x (Sum.elim y (e3 (z1, z2, m))))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ z1, ∑ z2, kpow iK (((Q1.pull σ1).add (Q2.pull σ2)).eval
          (Sum.elim x (Sum.elim y (e3 (z1, z2, m))))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z1 _ =>
        Finset.sum_congr rfl fun z2 _ => ?_
      rw [PhaseForm.eval_add, kpow_add hφ', PhaseForm.eval_pull, PhaseForm.eval_pull]
      congr 3
      · funext u
        rcases u with c | c | v <;> rfl
      · funext u
        rcases u with c | c | v <;> rfl

/-- The trace of a pure circuit is a Gauss sum of a phase form. -/
theorem PureCircuit.trace {G : Matrix (Cube e) (Cube e) K} (h : PureCircuit iK G) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Q : PhaseForm V),
      Matrix.trace G = gaussSumK iK Q := by
  classical
  obtain ⟨V, _, _, Q, hG⟩ := h
  let τ : Fin e ⊕ Fin e ⊕ V → Fin e ⊕ V
    | .inl c => .inl c
    | .inr (.inl c) => .inl c
    | .inr (.inr v) => .inr v
  refine ⟨Fin e ⊕ V, inferInstance, inferInstance, Q.pull τ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, hG, gaussSumK]
  rw [← (Equiv.sumArrowEquivProdArrow (Fin e) V (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [PhaseForm.eval_pull]
  congr 2
  funext u
  rcases u with c | c | v <;> rfl

omit [Field K] in
/-- The word product of scaled matrices is the product of the scalars times the word product. -/
theorem wordProd_smul {R : Type} [CommRing R] {n ι : Type} [Fintype n] [DecidableEq n]
    (c : ι → R) (T : ι → Matrix n n R) :
    ∀ (k : ℕ) (w : Fin k → ι), CompilerFactorization.wordProd (fun a => c a • T a) k w =
      (∏ t, c (w t)) • CompilerFactorization.wordProd T k w
  | 0, w => by simp [CompilerFactorization.wordProd]
  | k + 1, w => by
    simp only [CompilerFactorization.wordProd]
    rw [wordProd_smul c T k, Fin.prod_univ_castSucc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Every word product of pure circuits is a pure circuit. -/
theorem wordProd_pure (hφ' : ∃ φ : K →+* ℂ, φ iK = Complex.I) {ι : Type}
    (GP : ι → Matrix (Cube e) (Cube e) K) (hP : ∀ a, PureCircuit iK (GP a)) :
    ∀ (k : ℕ) (w : Fin (k + 1) → ι), PureCircuit iK (CompilerFactorization.wordProd GP (k + 1) w)
  | 0, w => by simpa [CompilerFactorization.wordProd] using hP (w (Fin.last 0))
  | k + 1, w => by
    rw [CompilerFactorization.wordProd]
    exact (wordProd_pure hφ' GP hP k _).mul hφ' (hP _)

/-- **(Lemma 38.6) (active words)**: if every `G_a` is a nonzero constant times a
pure Gauss circuit, every nonzero trace of a word in the `G_a` is a unit of
any ring containing `i`, `1/2` and the constants with their inverses. -/
theorem activeTrace_isRingUnit (φ : K →+* ℂ) (hφ : φ iK = Complex.I) {ι : Type}
    (G GP : ι → Matrix (Cube e) (Cube e) K) (c : ι → K) (hc : ∀ a, c a ≠ 0)
    (hG : ∀ a, G a = c a • GP a) (hP : ∀ a, PureCircuit iK (GP a)) {R : Subring K}
    (hi : iK ∈ R) (hhalf : (2 : K)⁻¹ ∈ R) (hcR : ∀ a, c a ∈ R ∧ (c a)⁻¹ ∈ R) :
    ∀ (k : ℕ) (w : Fin k → ι), Matrix.trace (CompilerFactorization.wordProd G k w) ≠ 0 →
      IsRingUnit R (Matrix.trace (CompilerFactorization.wordProd G k w)) := by
  have hφ' : ∃ φ : K →+* ℂ, φ iK = Complex.I := ⟨φ, hφ⟩
  have : CharZero K := RingHom.charZero φ
  intro k w hne
  have hGw : CompilerFactorization.wordProd G k w = (∏ t, c (w t)) •
      CompilerFactorization.wordProd GP k w := by
    rw [show G = fun a => c a • GP a from funext hG]; exact wordProd_smul c GP k w
  rw [hGw, Matrix.trace_smul, smul_eq_mul] at hne ⊢
  have hcu : IsRingUnit R (∏ t, c (w t)) := by
    refine ⟨Finset.prod_ne_zero_iff.mpr fun t _ => hc _, R.prod_mem fun t _ => (hcR _).1, ?_⟩
    rw [← Finset.prod_inv_distrib]
    exact R.prod_mem fun t _ => (hcR _).2
  have htr : Matrix.trace (CompilerFactorization.wordProd GP k w) ≠ 0 := right_ne_zero_of_mul hne
  refine isRingUnit_mul hcu ?_
  rcases k with _ | k
  · have e1 : Matrix.trace (CompilerFactorization.wordProd GP 0 w) = (2 : K) ^ e := by
      simp [CompilerFactorization.wordProd, Matrix.trace_one, Cube]
    rw [e1]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    refine isRingUnit_pow ⟨h2, ?_, hhalf⟩ e
    have : (2 : K) = 1 + 1 := by norm_num
    rw [this]; exact R.add_mem R.one_mem R.one_mem
  · obtain ⟨V, _, _, Q, hQ⟩ := (wordProd_pure hφ' GP hP k w).trace
    rw [hQ] at htr ⊢
    exact gaussSumK_isRingUnit φ hφ Q hi hhalf htr

end Circuit

end SymPlGH.Hardness.Ordinary
