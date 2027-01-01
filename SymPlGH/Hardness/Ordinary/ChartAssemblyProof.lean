module

public import SymPlGH.Hardness.Ordinary.ChartData

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace expansion from the compiler factorization (Section 38)

See Section 38.

With `T_a = E_{j(a)} (R_a ⊗ G_a) E_{i(a)}ᵀ` and `E_iᵀ E_j = [i = j] h I`
(`fibreInclusion_gram`), the trace of a word of the `T_a` vanishes unless
the word is matching, and then equals `h^k Tr(R-word) Tr(G-word)`
(`traceTable_eq`). Expanding `(Σ_a T_a)^k` over words (`sum_pow_eq`) gives
`Tr(M^k) = c₀^k Σ_w Tr(T-word)`, and `chartAssembly` proves `ChartAssembly`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix

open CompilerFactorization

section Words

variable {R : Type} [CommRing R] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The `k`-th power of a sum is the sum of the words of length `k`. -/
theorem sum_pow_eq (T : ι → Matrix n n R) :
    ∀ k : ℕ, (∑ a, T a) ^ k = ∑ w : Fin k → ι, wordProd T k w
  | 0 => by simp [wordProd]
  | k + 1 => by
    rw [pow_succ, sum_pow_eq T k, Finset.sum_mul_sum]
    symm
    rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
    simp [Fin.snocEquiv, wordProd]

omit [Fintype n] [DecidableEq n] [Fintype ι] in
/-- Words of Kronecker products are Kronecker products of words. -/
theorem wordProd_kronecker {m p : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (A : ι → Matrix m m R) (B : ι → Matrix p p R) :
    ∀ (k : ℕ) (w : Fin k → ι), wordProd (fun a => Matrix.kroneckerMap (· * ·) (A a) (B a)) k w =
      Matrix.kroneckerMap (· * ·) (wordProd A k w) (wordProd B k w)
  | 0, w => by simp [wordProd]
  | k + 1, w => by
    simp only [wordProd]
    rw [wordProd_kronecker A B k]
    exact (Matrix.mul_kronecker_mul _ _ _ _).symm

end Words

section Fibre

variable {K : Type} [Field K] {n h s e : ℕ} (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h)

/-- `E_iᵀ E_j = [i = j] h I`. -/
theorem fibreInclusion_gram (i j : Fin h) :
    (fibreInclusion (K := K) label i).transpose * fibreInclusion (K := K) label j =
      if i = j then (h : K) • (1 : Matrix (Fin s × Cube e) (Fin s × Cube e) K) else 0 := by
  ext px py
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fibreInclusion]
  rw [← label.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  by_cases hij : i = j <;> by_cases hp : px = py
  · subst hij hp
    simp [ite_and, Finset.sum_ite_eq']
  · subst hij
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hp, smul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases h1 : a = i ∧ b = px.1 ∧ c = px.2
    · have h2 : ¬ (a = i ∧ b = py.1 ∧ c = py.2) := by
        rintro ⟨-, hb, hc⟩
        exact hp (Prod.ext (h1.2.1.symm.trans hb) (h1.2.2.symm.trans hc))
      simp [h2]
    · simp [h1]
  all_goals
    simp only [hij, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases h1 : a = i
    · simp [h1, hij]
    · simp [h1]

end Fibre

section Trace

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K}
  (F : CompilerFactorization C M)

/-- The factor `T_a`. -/
def tFactor (a : F.Tag) : Matrix (Fin L.order) (Fin L.order) F.K' :=
  (fibreInclusion (K := F.K') C.label (F.outLabel a) *
    Matrix.kroneckerMap (· * ·) (F.R a) (F.G a)) *
      (fibreInclusion (K := F.K') C.label (F.inLabel a)).transpose

/-- The Kronecker factor `R_a ⊗ G_a`. -/
def kFactor (a : F.Tag) : Matrix (Fin C.s × Cube C.e) (Fin C.s × Cube C.e) F.K' :=
  Matrix.kroneckerMap (· * ·) (F.R a) (F.G a)

/-- The matching factors along a word, without the closing one. -/
def chainFactor (k : ℕ) (w : Fin (k + 1) → F.Tag) : F.K' :=
  ∏ t : Fin k, if F.inLabel (w t.castSucc) = F.outLabel (w t.succ) then (C.h : F.K') else 0

/-- The word product of the tag factors is the fibre inclusion of the residual and active word
    products. -/
theorem wordProd_tFactor :
    ∀ (k : ℕ) (w : Fin (k + 1) → F.Tag), wordProd (tFactor F) (k + 1) w =
      (fibreInclusion (K := F.K') C.label (F.outLabel (w 0)) *
        (chainFactor F k w • wordProd (kFactor F) (k + 1) w)) *
          (fibreInclusion (K := F.K') C.label (F.inLabel (w (Fin.last k)))).transpose
  | 0, w => by
    simp [wordProd, chainFactor, tFactor, kFactor]
  | k + 1, w => by
    rw [wordProd, wordProd_tFactor k (fun t => w t.castSucc)]
    simp only [wordProd, tFactor, Matrix.mul_assoc]
    have hg := fibreInclusion_gram (K := F.K') C.label (F.inLabel (w (Fin.last k).castSucc))
      (F.outLabel (w (Fin.last (k + 1))))
    rw [← Matrix.mul_assoc ((fibreInclusion C.label (F.inLabel (w (Fin.last k).castSucc))).transpose), hg]
    have hc : chainFactor F (k + 1) w = chainFactor F k (fun t => w t.castSucc) *
        (if F.inLabel (w (Fin.last k).castSucc) = F.outLabel (w (Fin.last (k + 1)))
          then (C.h : F.K') else 0) := by
      simp only [chainFactor]
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hc]
    by_cases hm : F.inLabel (w (Fin.last k).castSucc) = F.outLabel (w (Fin.last (k + 1)))
    · simp only [hm, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        Matrix.smul_mul, kFactor, Matrix.mul_assoc]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      ring
    · simp [hm, kFactor]

/-- **The matching entries** (for Theorem 38.8): the trace of a word of the `T_a`
is the closing matching factor times the chain factor times the residual
trace times the active trace. -/
theorem traceTable_eq (k : ℕ) (w : Fin (k + 1) → F.Tag) :
    F.traceTable (k + 1) w =
      (if F.inLabel (w (Fin.last k)) = F.outLabel (w 0) then (C.h : F.K') else 0) *
        chainFactor F k w * (Matrix.trace (wordProd F.R (k + 1) w) *
          Matrix.trace (wordProd F.G (k + 1) w)) := by
  have e := wordProd_tFactor F k w
  change Matrix.trace (wordProd (tFactor F) (k + 1) w) = _
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    fibreInclusion_gram (K := F.K') C.label (F.inLabel (w (Fin.last k))) (F.outLabel (w 0))]
  have hk : wordProd (kFactor F) (k + 1) w =
      Matrix.kroneckerMap (· * ·) (wordProd F.R (k + 1) w) (wordProd F.G (k + 1) w) :=
    wordProd_kronecker F.R F.G (k + 1) w
  by_cases hm : F.inLabel (w (Fin.last k)) = F.outLabel (w 0)
  · simp only [hm, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, hk,
      Matrix.trace_kronecker]
    ring
  · simp [hm]

/-- A tag word with nonzero trace table is matching. -/
theorem matching_of_ne_zero {k : ℕ} {w : Fin (k + 1) → F.Tag} (hne : F.traceTable (k + 1) w ≠ 0) :
    F.Matching w := by
  rw [traceTable_eq] at hne
  have h1 : F.inLabel (w (Fin.last k)) = F.outLabel (w 0) := by
    by_contra h; simp [h] at hne
  have h2 : ∀ t : Fin k, F.inLabel (w t.castSucc) = F.outLabel (w t.succ) := by
    intro t
    by_contra h
    apply hne
    have : chainFactor F k w = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [h]
    rw [this]; ring
  intro t t' ht
  by_cases hlast : t.val = k
  · have : t = Fin.last k := Fin.ext hlast
    subst this
    have : t' = 0 := Fin.ext (by rw [ht]; simp)
    subst this
    exact h1
  · have hlt : t.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt) hlast
    have e1 : t = (⟨t.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
    have e2 : t' = (⟨t.val, hlt⟩ : Fin k).succ := Fin.ext (by
      rw [ht, Fin.val_succ, Nat.mod_eq_of_lt (by omega)])
    rw [e1, e2]
    exact h2 _

end Trace

/-- **S6, Theorem 38.8**: a compiler factorization with its units gives the
trace expansion. -/
theorem chartAssembly : ChartAssembly := by
  intro q P L X C M F hU
  classical
  obtain ⟨T1, hR, hG, htor⟩ := hU
  have hh : (C.h : F.K') ≠ 0 := Nat.cast_ne_zero.mpr (by have := C.two_le_h; omega)
  have hord : (Fintype.card (Fin L.order) : F.K') ≠ 0 := by
    rw [Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr L.order_pos.ne'
  let T0 : Finset F.K' := T1 ∪ {(C.h : F.K'), (C.h : F.K')⁻¹,
    (Fintype.card (Fin L.order) : F.K'), (Fintype.card (Fin L.order) : F.K')⁻¹}
  let R := Subring.closure (T0 : Set F.K')
  have hR1 : Subring.closure (T1 : Set F.K') ≤ R := Subring.closure_mono (by
    intro z hz; simp [T0, Finset.mem_coe.mp hz])
  have hhu : IsRingUnit R (C.h : F.K') :=
    ⟨hh, Subring.subset_closure (by simp [T0]), Subring.subset_closure (by simp [T0])⟩
  refine ⟨F.Tag, inferInstance, T0, F.c0, F.traceTable, F.c0_ne_zero, ?_, ?_, htor⟩
  · intro k _
    rw [F.factor, smul_pow, Matrix.trace_smul, smul_eq_mul, sum_pow_eq, Matrix.trace_sum]
    rfl
  · intro k w hw
    rcases k with _ | k
    · have e : F.traceTable 0 w = (Fintype.card (Fin L.order) : F.K') := by
        simp [CompilerFactorization.traceTable, wordProd, Matrix.trace_one]
      rw [e]
      exact ⟨hord, Subring.subset_closure (by simp [T0]), Subring.subset_closure (by simp [T0])⟩
    · have hm := matching_of_ne_zero F hw
      rw [traceTable_eq] at hw ⊢
      have hl : F.inLabel (w (Fin.last k)) = F.outLabel (w 0) := by
        by_contra h; simp [h] at hw
      have hchain : chainFactor F k w = (C.h : F.K') ^ k := by
        simp only [chainFactor]
        have hall : ∀ t : Fin k, F.inLabel (w t.castSucc) = F.outLabel (w t.succ) := fun t =>
          hm t.castSucc t.succ (by
            rw [Fin.val_succ, Fin.val_castSucc, Nat.mod_eq_of_lt (by omega)])
        simp [hall]
      simp only [hl, ↓reduceIte, hchain] at hw ⊢
      have hRt : Matrix.trace (wordProd F.R (k + 1) w) ≠ 0 := by
        intro h0; apply hw; rw [h0]; ring
      have hGt : Matrix.trace (wordProd F.G (k + 1) w) ≠ 0 := by
        intro h0; apply hw; rw [h0]; ring
      exact isRingUnit_mul (isRingUnit_mul hhu (isRingUnit_pow hhu k))
        (isRingUnit_mul (isRingUnit_mono hR1 (hR (k + 1) w hm hRt))
          (isRingUnit_mono hR1 (hG (k + 1) w hGt)))

end SymPlGH.Hardness.Ordinary
