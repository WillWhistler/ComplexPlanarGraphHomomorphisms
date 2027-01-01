module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLits
public import SymPlGH.Decision.Compile.Bal.OrdPal.PaletteReps
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertFacts

/-!
# The literal of the encoding of the odd sort

Section 43: `A` is encoded identically and `X` isometrically in `A A`, and summing the
resulting monomials over a tuple class gives the displayed weight by distributing the sums, with the **same**
`n,j` at every digit; the encoding is `J_f x = T^* vec(x f^*)/‖f‖`.

The encoding `J` of `X` in `A A` at a tuple lift (`oddEncJ`, at the reference field `φ = U conj W(r₀) / ‖W(r₀)‖` of
an odd residue `r₀`) is computed from the code up to one nonzero scalar.

* **The literal** (`ordJLit`): the entry at the pair of colours `(y₁, y₂)` and the colour `y` is zero unless
  `y₁ = y`, and otherwise the product over the digits `t` of `conj H'(y_t, y₂_t)^{e_t} · Σ_x H'(y₂_t, x)^{e_t}
  conj w(r₀, x)`, with the edge `H'` and the weights `w` read from the code at the digit exponents `e_t`
  (`jDigitN`, `jEntN`); the residue is read modulo the period.
* **Values** (`oddEncJ_ordJLit`): `J = s · ordJLit c r₀` with `s = (‖W(r₀)‖ √n)⁻¹ ∏_t ξ_{r_0}^{-e_t r₀}`, `n` the
  number of classes of the tuple lift. The gauges of the representatives in the edge and in the weights cancel
  against the gauge of `J`, the reference field at a tuple class is a product over the digits of sums over the
  classes (`probeRefPhi_tuple`), and the weights are periodic in the degree. The entries have nonvanishing
  denominators (`litGood_ordJLit`).
* **Computability and size** (`ordJLit_computable`, `ordJNorm`, `tyNorm_ordJLit_le`, `ordJNorm_computable`): the
  literal is a program of the embedded language, and its size at every residue is at most the sum of its sizes at
  the residues below the period, a computable function of the code. The size bound of the literal leaves is monotone
  in the size of the literal of `J` (`leafLitLT_le_of_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic SymPlGH.Decision.RealTest
open SymPlGH.Assembly SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Ordinary
open SymPlGH.Decision.Diagram (idx ColNum)
open Finset

/-! ### The literal of the encoding -/

/-- The product of the first `n` numbers of a sequence. -/
def numProd : ℕ → (ℕ → NumC) → NumC
  | 0, _ => oneN
  | n + 1, f => NumC.mul (numProd n f) (f n)

/-- The value of a product code is the product of the values. -/
theorem val_numProd (y : ℕ → ℝ) (f : ℕ → NumC) :
    ∀ n, NumC.val y (numProd n f) = ∏ k ∈ range n, NumC.val y (f k)
  | 0 => by simp [numProd, oneN]
  | n + 1 => by rw [numProd, NumC.val_mul, val_numProd y f n, Finset.prod_range_succ]

/-- A product code is defined when all its factors are. -/
theorem good_numProd {y : ℕ → ℝ} {f : ℕ → NumC} :
    ∀ {n : ℕ}, (∀ k < n, NumC.Good y (f k)) → NumC.Good y (numProd n f)
  | 0, _ => NumC.good_ofInt _ 1
  | n + 1, h => NumC.good_mul _ (good_numProd fun k hk => h k (by omega)) (h n (by omega))

/-- **The factor of one digit of an entry of the encoding literal** at the residue `r`, for the digit `b` of the
colour and the digit `a` of the second letter: `conj H'(b, a)^e · Σ_x H'(a, x)^e conj w(r, x)` at the exponent
`e = ordExp c t` of the digit. -/
def jDigitNAt (c : SheetCode) (r b a t : ℕ) : NumC :=
  NumC.mul (NumC.conj (NumC.npow (hN c b a) (ordExpAt pf c t)))
    (numSum (nCls c) fun x => NumC.mul (NumC.npow (hN c a x) (ordExpAt pf c t)) (NumC.conj (wN c (ordExpAt pf c t) r x)))

/-- `jDigitNAt` at the period of the procedure. -/
abbrev jDigitN := @jDigitNAt codePeriod

/-- **An entry of the encoding literal**: zero off the first letter equal to the colour, else the product of the
digit factors. -/
def jEntNAt (c : SheetCode) (r i j : ℕ) : NumC :=
  if i / qOfAt pf c = j then
    numProd (ordDegAt pf c) fun t =>
      jDigitNAt pf c r (digitN (nCls c) (ordDegAt pf c) j t) (digitN (nCls c) (ordDegAt pf c) (i % qOfAt pf c) t) t
  else zeroN

/-- `jEntNAt` at the period of the procedure. -/
abbrev jEntN := @jEntNAt codePeriod

/-- **The literal of the encoding of `X` in `A A`** (E267) at the reference residue `r₀`, read modulo the period:
the encoding up to one nonzero scalar. -/
def ordJLitAt (c : SheetCode) (r₀ : ℕ) : List (List NumC) :=
  litOfFn (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (jEntNAt pf c (r₀ % ordLAt pf c))

/-- `ordJLitAt` at the period of the procedure. -/
abbrev ordJLit := @ordJLitAt codePeriod

/-- The encoding literal at a residue depends only on the residue modulo the order. -/
theorem ordJLit_modAt (c : SheetCode) (r₀ : ℕ) : ordJLitAt pf c (r₀ % ordLAt pf c) = ordJLitAt pf c r₀ := by
  rw [ordJLitAt, ordJLitAt, Nat.mod_mod]

/-! ### Values -/

/-- The digit of a numbered replicated colour is its class. -/
theorem digitN_num {d k : ℕ} (y : Fin d → Fin k) (t : Fin d) :
    digitN k d ((ColNum.num y : Fin _) : ℕ) t = (y t : ℕ) := by
  have h := replicaNum_symm_apply d k (ColNum.num y) t
  rw [show (replicaNum d k).symm (ColNum.num y) = y from (replicaNum d k).symm_apply_apply y] at h
  exact h.symm

section Values

variable {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ}
  (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb)
  (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1)

include Lf hr he in
/-- The edge read from the code has a nonvanishing denominator. -/
theorem good_hN {C C' : ℕ} (hC : C < nCls c) (hC' : C' < nCls c) : NumC.Good (envOf Lv) (hN c C C') := by
  have h0 : 0 < nCls c := Nat.zero_lt_of_lt hC
  refine NumC.good_mul _ (he (repF hr hC) (repF hr hC')).1 (NumC.good_inv _ ?_)
  rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
  exact D_ne Lf.toPeriodicLift _ _

include Lf hL hr hc he in
/-- The weights read from the code have nonvanishing denominators. -/
theorem good_wN (a n : ℕ) {C : ℕ} (hC : C < nCls c) : NumC.Good (envOf Lv) (wN c a n C) :=
  NumC.good_mul _ (NumC.good_npow _ (NumC.good_npow _ (good_hN Lf hr he hC hC) a) _)
    (momN_val Lf.toPeriodicLift hL hr hc he a n C).1

include Lf hL hr hc he in
/-- Every encoding digit code is defined. -/
theorem good_jDigitNAt (r : ℕ) {b a : ℕ} (hb : b < nCls c) (ha : a < nCls c) (t : ℕ) :
    NumC.Good (envOf Lv) (jDigitNAt pf c r b a t) :=
  NumC.good_mul _ (NumC.good_conj _ (NumC.good_npow _ (good_hN Lf hr he hb ha) _))
    (good_numSum fun _ hx => NumC.good_mul _ (NumC.good_npow _ (good_hN Lf hr he ha hx) _)
      (NumC.good_conj _ (good_wN Lf hL hr hc he _ _ hx)))

include Lf hL hr hc he in
/-- **The encoding literal has nonvanishing denominators.** -/
theorem litGood_ordJLitAt [NeZero (nCls c)] (r₀ : ℕ) : LitGood Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (ordJLitAt pf c r₀) := by
  have hk : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
  intro i hi j hj
  rw [ordJLitAt, lnum_litOfFn _ hi hj, jEntNAt]
  split_ifs
  · exact good_numProd fun t _ => good_jDigitNAt pf Lf hL hr hc he _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) t
  · exact NumC.good_ofInt _ 0

include hL hc he hdiag in
/-- **The value of a digit factor** at an odd residue `r₀` read modulo the period: the core of the lift and the
moments, in the gauge of the representatives. -/
theorem val_jDigitNAt (h0 : 0 < nCls c) {r₀ : ℕ} (hr₀ : Odd r₀) (C C' : Fin (nCls c)) (t : ℕ) :
    NumC.val (envOf Lv) (jDigitNAt pf c (r₀ % ordLAt pf c) C C' t) =
      (codeGauge Lf hr C ^ ordExpAt pf c t)⁻¹ * Lf.rowPhase (repF hr h0) ^ (ordExpAt pf c t * r₀) *
        (star (Lf.core (codeClassEquiv Lf hL hr hc he C) (codeClassEquiv Lf hL hr hc he C')) ^ ordExpAt pf c t *
          ∑ x : Fin (nCls c), Lf.core (codeClassEquiv Lf hL hr hc he C') (codeClassEquiv Lf hL hr hc he x) ^
            ordExpAt pf c t * star (liftMoment Lf (codeClassEquiv Lf hL hr hc he x) (ordExpAt pf c t * r₀))) := by
  have hξ0 := rowPhase_ne Lf.toPeriodicLift (repF hr h0)
  have hξ : star (Lf.rowPhase (repF hr h0))⁻¹ = Lf.rowPhase (repF hr h0) := by
    rw [star_inv₀, (show Tor (Lf.rowPhase (repF hr h0)) from Lf.rowPhase_torsion _).star_eq_inv, inv_inv]
  have hgood : ∀ x < nCls c, NumC.Good (envOf Lv)
      (NumC.mul (NumC.npow (hN c C' x) (ordExpAt pf c t)) (NumC.conj (wN c (ordExpAt pf c t) (r₀ % ordLAt pf c) x))) :=
    fun x hx => NumC.good_mul _ (NumC.good_npow _ (good_hN Lf hr he C'.isLt hx) _)
      (NumC.good_conj _ (good_wN Lf hL hr hc he _ _ hx))
  have hsum : ∀ x : Fin (nCls c), NumC.val (envOf Lv)
      (NumC.mul (NumC.npow (hN c C' x) (ordExpAt pf c t)) (NumC.conj (wN c (ordExpAt pf c t) (r₀ % ordLAt pf c) x))) =
      codeGauge Lf hr C' ^ ordExpAt pf c t * Lf.rowPhase (repF hr h0) ^ (ordExpAt pf c t * r₀) *
        (Lf.core (codeClassEquiv Lf hL hr hc he C') (codeClassEquiv Lf hL hr hc he x) ^ ordExpAt pf c t *
          star (liftMoment Lf (codeClassEquiv Lf hL hr hc he x) (ordExpAt pf c t * r₀))) := by
    intro x
    have hβ := codeGauge_ne_zero Lf hr x
    rw [NumC.val_mul, NumC.val_npow, NumC.val_conj,
      ← valData_w_modAt pf Lf.toPeriodicLift hL hr hc he Lf.class_eq.symm Lf.phase_eq.symm _ x.isLt r₀,
      val_hN Lf hr he hdiag C' x, val_wN Lf hL hr hc he hdiag _ r₀ x, Nat.odd_iff.mp hr₀, pow_one,
      ← codeClassEquiv_apply Lf hL hr hc he C', ← codeClassEquiv_apply Lf hL hr hc he x]
    simp only [starRingEnd_apply, star_mul', star_pow, codeGauge_star, hξ]
    have hb : codeGauge Lf hr x ^ ordExpAt pf c t * (codeGauge Lf hr x)⁻¹ ^ ordExpAt pf c t = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
    linear_combination (codeGauge Lf hr C' ^ ordExpAt pf c t * Lf.rowPhase (repF hr h0) ^ (ordExpAt pf c t * r₀) *
      (Lf.core (codeClassEquiv Lf hL hr hc he C') (codeClassEquiv Lf hL hr hc he x) ^ ordExpAt pf c t *
        star (liftMoment Lf (codeClassEquiv Lf hL hr hc he x) (ordExpAt pf c t * r₀)))) * hb
  rw [jDigitNAt, NumC.val_mul, NumC.val_conj, NumC.val_npow, val_numSum hgood,
    ← Fin.sum_univ_eq_sum_range (fun x => NumC.val (envOf Lv)
      (NumC.mul (NumC.npow (hN c C' x) (ordExpAt pf c t)) (NumC.conj (wN c (ordExpAt pf c t) (r₀ % ordLAt pf c) x)))),
    Finset.sum_congr rfl fun x _ => hsum x, ← Finset.mul_sum, val_hN Lf hr he hdiag C C',
    ← codeClassEquiv_apply Lf hL hr hc he C, ← codeClassEquiv_apply Lf hL hr hc he C']
  have hβ := codeGauge_ne_zero Lf hr C
  have hβ' := codeGauge_ne_zero Lf hr C'
  simp only [starRingEnd_apply, star_mul', star_pow, codeGauge_star]
  have hb' : (codeGauge Lf hr C')⁻¹ ^ ordExpAt pf c t * codeGauge Lf hr C' ^ ordExpAt pf c t = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hβ', one_pow]
  linear_combination ((codeGauge Lf hr C)⁻¹ ^ ordExpAt pf c t * Lf.rowPhase (repF hr h0) ^ (ordExpAt pf c t * r₀) *
    (star (Lf.core (codeClassEquiv Lf hL hr hc he C) (codeClassEquiv Lf hL hr hc he C')) ^ ordExpAt pf c t *
      ∑ x : Fin (nCls c), Lf.core (codeClassEquiv Lf hL hr hc he C') (codeClassEquiv Lf hL hr hc he x) ^
        ordExpAt pf c t * star (liftMoment Lf (codeClassEquiv Lf hL hr hc he x) (ordExpAt pf c t * r₀)))) * hb'

/-- **The value of an entry of the encoding literal at a pair of colours and a colour.** -/
theorem val_jEntN_idxAt [NeZero (nCls c)] (r : ℕ) (y₁ y₂ y : Fin (ordDegAt pf c) → Fin (nCls c)) :
    NumC.val (envOf Lv) (jEntNAt pf c r (idx [y₁, y₂]) (idx [y])) =
      if y₁ = y then ∏ t : Fin (ordDegAt pf c), NumC.val (envOf Lv) (jDigitNAt pf c r (y t) (y₂ t) t) else 0 := by
  have hq : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) = qOfAt pf c := by rw [card_rep]; rfl
  have e1 : idx [y₁, y₂] / qOfAt pf c = ColNum.num y₁ := by
    rw [idx_pair, ← hq]; exact (pairNum_div_mod (ColNum.num y₂).isLt).1
  have e2 : idx [y₁, y₂] % qOfAt pf c = ColNum.num y₂ := by
    rw [idx_pair, ← hq]; exact (pairNum_div_mod (ColNum.num y₂).isLt).2
  rw [jEntNAt, e1, e2, idx_singleton]
  by_cases h : y₁ = y
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, val_numProd, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [digitN_num, digitN_num]
  · have h' : ¬ ((ColNum.num y₁ : Fin _) : ℕ) = ColNum.num y := fun e =>
      h ((ColNum.num (C := Fin (ordDegAt pf c) → Fin (nCls c))).injective (Fin.ext e))
    rw [ite_eq_right h', ite_eq_right h]
    simp [zeroN]

section Encoding

variable {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf}
  (Lr : OrdinaryLift fun x y => ι (Mq x y)) (dq : Fin Q ≃ (Fin (ordDegAt pf c) → Fin qb))
  (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
  (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
  (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
  (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)

/-- The tuple of classes of the lifted class tuple is the tuple of the class equivalences. -/
theorem dc_tupleClassEquivAt (z : Fin (ordDegAt pf c) → Fin (nCls c)) :
    dc (tupleClassEquiv Lf hL hr hc he Lr dc z) = fun t => codeClassEquiv Lf hL hr hc he (z t) := by
  rw [tupleClassEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

include hcls hph hcore in
/-- **The reference field at a tuple class** (Section 43: summing the resulting monomials over a tuple class gives
the displayed weight by distributing the sums): a product over the digits of sums over the classes of the core
of the lift times the conjugate moments. -/
theorem probeRefPhi_tupleAt (r₀ : ℕ) (y : Fin (ordDegAt pf c) → Fin (nCls c)) :
    probeRefPhi Lr r₀ (tupleClassEquiv Lf hL hr hc he Lr dc y) =
      (probeRefNorm Lr r₀)⁻¹ * (Real.sqrt Lr.order : ℂ)⁻¹ *
        ∏ t, ∑ x : Fin (nCls c), Lf.core (codeClassEquiv Lf hL hr hc he (y t)) (codeClassEquiv Lf hL hr hc he x) ^
          ordExpAt pf c t * star (liftMoment Lf (codeClassEquiv Lf hL hr hc he x) (ordExpAt pf c t * r₀)) := by
  have hterm : ∀ z, (Real.sqrt Lr.order : ℂ)⁻¹ * Lr.core (tupleClassEquiv Lf hL hr hc he Lr dc y)
      (tupleClassEquiv Lf hL hr hc he Lr dc z) * star (liftMoment Lr (tupleClassEquiv Lf hL hr hc he Lr dc z) r₀) =
      (Real.sqrt Lr.order : ℂ)⁻¹ * ∏ t, (Lf.core (codeClassEquiv Lf hL hr hc he (y t))
        (codeClassEquiv Lf hL hr hc he (z t)) ^ ordExpAt pf c t *
          star (liftMoment Lf (codeClassEquiv Lf hL hr hc he (z t)) (ordExpAt pf c t * r₀))) := by
    intro z
    rw [hcore, liftMoment_tuple Lf Lr (fun t => ordExpAt pf c t) dq dc hcls hph]
    simp only [dc_tupleClassEquivAt, star_prod]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  show (probeRefNorm Lr r₀)⁻¹ * ∑ x, _ = _
  rw [← (tupleClassEquiv Lf hL hr hc he Lr dc).sum_comp]
  simp only [hterm]
  rw [← Finset.mul_sum, Fintype.prod_sum]
  ring

include hdiag hcls hph hcore in
/-- **The encoding of `X` in `A A` is literal up to one nonzero scalar** (E267, Theorem 43.4): at a tuple lift with
an odd reference residue `r₀` of nonzero moment, the encoding `J` of the frame is `s` times the value of the
encoding literal `ordJLit c r₀`, whose entries have nonvanishing denominators. The scalar is the inverse of the
norm of the reference field, of `√h` and of the powers `ξ_{r₀}^{e_t r₀}` of the phase of the first representative;
the gauges of the representatives cancel. -/
theorem oddEncJ_ordJLitAt [NeZero (nCls c)] (hdiagr : ∀ a, Lr.core a a = 1) {r₀ : ℕ} (hr₀ : Odd r₀)
    (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧
      oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) (tupleClassEquiv Lf hL hr hc he Lr dc)
          (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) =
        s • litVal Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (ordJLitAt pf c r₀) ∧
      LitGood Lv (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (ordJLitAt pf c r₀) := by
  have hk : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
  have hξ0 : Lf.rowPhase (repF hr hk) ≠ 0 := rowPhase_ne Lf.toPeriodicLift _
  have hN0 := probeRefNorm_ne_zero Lr hW₀
  have hsq : (Real.sqrt Lr.order : ℂ) ≠ 0 := by
    have h := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Lr.order_pos)
    exact_mod_cast h.ne'
  have hQ0 : (∏ t : Fin (ordDegAt pf c), Lf.rowPhase (repF hr hk) ^ (ordExpAt pf c t * r₀)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ hξ0
  have key : ∀ N o Q P R S : ℂ, Q ≠ 0 → R * (N⁻¹ * o⁻¹ * S) * P = N⁻¹ * o⁻¹ * Q⁻¹ * (P * Q * (R * S)) :=
    fun N o Q P R S hQ => by linear_combination (-(N⁻¹ * o⁻¹ * P * R * S)) * inv_mul_cancel₀ hQ
  refine ⟨(probeRefNorm Lr r₀)⁻¹ * (Real.sqrt Lr.order : ℂ)⁻¹ *
      (∏ t : Fin (ordDegAt pf c), Lf.rowPhase (repF hr hk) ^ (ordExpAt pf c t * r₀))⁻¹,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hN0) (inv_ne_zero hsq)) (inv_ne_zero hQ0), ?_,
    litGood_ordJLitAt pf Lf hL hr hc he r₀⟩
  have hq : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) = qOfAt pf c := by rw [card_rep]; rfl
  funext i j
  by_cases hb : i < qOfAt pf c * qOfAt pf c ∧ j < qOfAt pf c
  · have hcp : 0 < Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) := Fintype.card_pos
    obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂ : Fin (ordDegAt pf c) → Fin (nCls c), idx [y₁, y₂] = i := by
      refine ⟨(ColNum.num (C := Fin (ordDegAt pf c) → Fin (nCls c))).symm
          ⟨i / Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)), ?_⟩,
        (ColNum.num (C := Fin (ordDegAt pf c) → Fin (nCls c))).symm
          ⟨i % Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)), Nat.mod_lt _ hcp⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [hq]; exact hb.1)
      · rw [idx_pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Nat.mod_add_div i _
    obtain ⟨y, rfl⟩ : ∃ y : Fin (ordDegAt pf c) → Fin (nCls c), idx [y] = j :=
      ⟨(ColNum.num (C := Fin (ordDegAt pf c) → Fin (nCls c))).symm ⟨j, by rw [hq]; exact hb.2⟩, by
        rw [idx_singleton, Equiv.apply_symm_apply]⟩
    rw [oddEncJ_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, litVal, ite_eq_left hb, ordJLitAt,
      lnum_litOfFn _ hb.1 hb.2, val_jEntN_idxAt pf]
    by_cases h : y₁ = y
    · subst h
      rw [ite_eq_left rfl]
      have hiso : oddIso (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
          (tupleClassEquiv Lf hL hr hc he Lr dc y₁, tupleClassEquiv Lf hL hr hc he Lr dc y₂)
          (tupleClassEquiv Lf hL hr hc he Lr dc y₁) =
          star (Lr.core (tupleClassEquiv Lf hL hr hc he Lr dc y₁) (tupleClassEquiv Lf hL hr hc he Lr dc y₂)) *
            probeRefPhi Lr r₀ (tupleClassEquiv Lf hL hr hc he Lr dc y₂) := by
        unfold oddIso
        exact ite_eq_left rfl
      have hR : star (Lr.core (tupleClassEquiv Lf hL hr hc he Lr dc y₁) (tupleClassEquiv Lf hL hr hc he Lr dc y₂)) =
          ∏ t, star (Lf.core (codeClassEquiv Lf hL hr hc he (y₁ t)) (codeClassEquiv Lf hL hr hc he (y₂ t))) ^
            ordExpAt pf c t := by
        rw [hcore]
        simp only [dc_tupleClassEquivAt, star_prod, star_pow]
      have hP : (repGauge Lf hr (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) y₁)⁻¹ =
          ∏ t, (codeGauge Lf hr (y₁ t) ^ ordExpAt pf c t)⁻¹ := by
        rw [repGauge, Finset.prod_inv_distrib]
      rw [hiso, hR, probeRefPhi_tupleAt pf Lf hL hr hc he Lr dq dc hcls hph hcore, hP]
      simp only [val_jDigitNAt pf Lf hL hr hc he hdiag hk hr₀, Finset.prod_mul_distrib]
      exact key _ _ _ _ _ _ hQ0
    · rw [ite_eq_right h, mul_zero]
      have h0 : oddIso (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
          (tupleClassEquiv Lf hL hr hc he Lr dc y₁, tupleClassEquiv Lf hL hr hc he Lr dc y₂)
          (tupleClassEquiv Lf hL hr hc he Lr dc y) = 0 := by
        unfold oddIso
        exact ite_eq_right fun e => h ((tupleClassEquiv Lf hL hr hc he Lr dc).injective e)
      rw [h0, zero_mul]
  · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, litVal, ite_eq_right hb, mul_zero]
    exact boxed_oddEncJ _ _ _ _ i j (by rwa [hq])

/-- `oddEncJ_ordJLitAt` at the period of the procedure. -/
theorem oddEncJ_ordJLit {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ} (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb) (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y)) (hdiag : ∀ a, Lf.core a a = 1) {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (dq : Fin Q ≃ (Fin (ordDeg c) → Fin qb)) (dc : Fin Lr.order ≃ (Fin (ordDeg c) → Fin Lf.order)) (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t)) (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExp c t) (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExp c t) [NeZero (nCls c)] (hdiagr : ∀ a, Lr.core a a = 1) {r₀ : ℕ} (hr₀ : Odd r₀)
    (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧
      oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) (tupleClassEquiv Lf hL hr hc he Lr dc)
          (repGauge Lf hr fun t : Fin (ordDeg c) => ordExp c t) =
        s • litVal Lv (qOf c * qOf c) (qOf c) (ordJLit c r₀) ∧
      LitGood Lv (qOf c * qOf c) (qOf c) (ordJLit c r₀) :=
  oddEncJ_ordJLitAt codePeriod (qb := qb) (D := D) (Lf := Lf) (c := c) (Lv := Lv) (hL := hL) (hr := hr) (hc := hc) (he := he) (hdiag := hdiag) (Q := Q) (Kf := Kf) (ι := ι) (Mq := Mq) (Lr := Lr) (dq := dq) (dc := dc) (hcls := hcls) (hph := hph) (hcore := hcore) (hdiagr := hdiagr) (r₀ := r₀) (hr₀ := hr₀) (hW₀ := hW₀)

end Encoding

end Values

/-! ### Computability and size -/

/-- The sum code unfolds as a recursion on `n`. -/
theorem numSum_eq_rec (f : ℕ → NumC) (n : ℕ) :
    numSum n f = Nat.rec (motive := fun _ => NumC) zeroN (fun i acc => NumC.add acc (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => NumC.add a (f n)) ih

/-- The product code unfolds as a recursion on `n`. -/
theorem numProd_eq_rec (f : ℕ → NumC) (n : ℕ) :
    numProd n f = Nat.rec (motive := fun _ => NumC) oneN (fun i acc => NumC.mul acc (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => NumC.mul a (f n)) ih

namespace Prog

open SymPlGH.Algorithm.Language Expr
open SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Run.Sheet.Prog SymPlGH.Decision.Branch.Prog

variable {Γ : List Ty}

/-- `digitN`. -/
def digitE (k d i t : Expr Γ .nat) : Expr Γ .nat :=
  natMod (natDivE i (natPow k (natSub (natSub d (.const 1)) t))) k

/-- The program `digitE` evaluates to `digitN (k.eval env) (d.eval env) (i.eval env) (t.eval env)`. -/
@[simp] theorem eval_digitE (env : Env Γ) (k d i t : Expr Γ .nat) :
    (digitE k d i t).eval env = digitN (k.eval env) (d.eval env) (i.eval env) (t.eval env) := by
  simp [digitE, digitN]

/-- `jDigitN`, on `(c, r, b, a, t)`. -/
def jDigitPAt : Expr [.prod sheetT (.prod .nat (.prod .nat (.prod .nat .nat)))] numT :=
  .let_ (fn (σ := .prod sheetT .nat) (τ := .nat) _ (ordExp_computableAt pf) (.pair (fst v0) (snd (snd (snd (snd v0))))))
    (numMul (numConj (npowE (hE (fst v1) (fst (snd (snd v1))) (fst (snd (snd (snd v1))))) v0))
      (.natRec (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v1)) (.const zeroN)
        (numAdd v1 (numMul (npowE (hE (fst v3) (fst (snd (snd (snd v3)))) v0) v2)
          (numConj (fn (σ := .prod sheetT (.prod .nat (.prod .nat .nat))) _ w_computable
            (.pair (fst v3) (.pair v2 (.pair (fst (snd v3)) v0)))))))))

/-- `jDigitPAt` at the period of the procedure. -/
abbrev jDigitP := @jDigitPAt codePeriod

/-- `jDigitN` is computable as a function of the tuple of its arguments. -/
theorem jDigit_computableAt :
    Computable fun p : SheetCode × ℕ × ℕ × ℕ × ℕ => jDigitNAt pf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  (computable_closed (jDigitPAt pf) rfl).of_eq fun p => by
    simp [jDigitPAt, jDigitNAt, numSum_eq_rec]

/-- `jEntN`, on `(c, r, i, j)`. -/
def jEntPAt : Expr [.prod sheetT (.prod .nat (.prod .nat .nat))] numT :=
  .let_ (natPow (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v0))
      (fn (σ := sheetT) (τ := .nat) _ (ordDeg_computableAt pf) (fst v0)))
    (.cond (natEq (natDivE (fst (snd (snd v1))) v0) (snd (snd (snd v1))))
      (.natRec (fn (σ := sheetT) (τ := .nat) _ (ordDeg_computableAt pf) (fst v1)) (.const oneN)
        (numMul v1 (fn (σ := .prod sheetT (.prod .nat (.prod .nat (.prod .nat .nat)))) _ (jDigit_computableAt pf)
          (.pair (fst v3) (.pair (fst (snd v3))
            (.pair (digitE (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v3))
                (fn (σ := sheetT) (τ := .nat) _ (ordDeg_computableAt pf) (fst v3)) (snd (snd (snd v3))) v0)
              (.pair (digitE (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v3))
                  (fn (σ := sheetT) (τ := .nat) _ (ordDeg_computableAt pf) (fst v3)) (natMod (fst (snd (snd v3))) v2) v0)
                v0)))))))
      (.const zeroN))

/-- `jEntPAt` at the period of the procedure. -/
abbrev jEntP := @jEntPAt codePeriod

/-- `jEntN` is computable as a function of the tuple of its arguments. -/
theorem jEnt_computableAt :
    Computable fun p : SheetCode × ℕ × ℕ × ℕ => jEntNAt pf p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (computable_closed (jEntPAt pf) rfl).of_eq fun p => by
    simp only [jEntPAt, jEntNAt, numProd_eq_rec, qOfAt]
    simp only [eval_let, eval_cond, eval_natEq, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> first | rfl | simp_all

/-- `ordJLit`, on `(c, r₀)`. -/
def ordJLitPAt : Expr [.prod sheetT .nat] (.list (.list numT)) :=
  .let_ (natPow (fn (σ := sheetT) (τ := .nat) _ nCls_computable (fst v0))
      (fn (σ := sheetT) (τ := .nat) _ (ordDeg_computableAt pf) (fst v0)))
    (map (range (natMul v0 v0))
      (map (range v1)
        (fn (σ := .prod sheetT (.prod .nat (.prod .nat .nat))) _ (jEnt_computableAt pf)
          (.pair (fst v3) (.pair (natMod (snd v3) (fn (σ := sheetT) (τ := .nat) _ (ordL_computableAt pf) (fst v3)))
            (.pair v1 v0))))))

/-- `ordJLitPAt` at the period of the procedure. -/
abbrev ordJLitP := @ordJLitPAt codePeriod

/-- **The encoding literal is computable** from the code and the residue. -/
theorem ordJLit_computableAt : Computable₂ (ordJLitAt pf) :=
  (computable_closed (ordJLitPAt pf) rfl).of_eq fun p => by
    simp [ordJLitPAt, ordJLitAt, litOfFn, qOfAt]

/-- The encoding literals at the residues below the period, on `c`. -/
def ordJLitsPAt : Expr [sheetT] (.list (.list (.list numT))) :=
  map (range (fn (σ := sheetT) (τ := .nat) _ (ordL_computableAt pf) v0))
    (fn (σ := .prod sheetT .nat) _ (ordJLit_computableAt pf) (.pair v1 v0))

/-- `ordJLitsPAt` at the period of the procedure. -/
abbrev ordJLitsP := @ordJLitsPAt codePeriod

/-- The list of the literals `ordJLit c k` for `k < ordL c` is computable from `c`. -/
theorem ordJLits_computableAt : Computable fun c => (List.range (ordLAt pf c)).map (ordJLitAt pf c) :=
  (computable_closed (ordJLitsPAt pf) rfl).of_eq fun c => by
    simp only [ordJLitsPAt, eval_map, eval_range]
    rfl

end Prog

open SymPlGH.Decision.Bounded

/-- **The size bound of the encoding literal**: the sum of the sizes of the encoding literals at the residues below
the period. -/
def ordJNormAt (c : SheetCode) : ℕ :=
  (((List.range (ordLAt pf c)).map (ordJLitAt pf c)).map (tyNorm (.list (.list Prog.numT)))).sum

/-- `ordJNormAt` at the period of the procedure. -/
abbrev ordJNorm := @ordJNormAt codePeriod

/-- **The encoding literal at every residue is bounded by `ordJNorm`** (it depends on the residue modulo the period
only). -/
theorem tyNorm_ordJLit_leAt (c : SheetCode) (r₀ : ℕ) :
    tyNorm (.list (.list Prog.numT)) (ordJLitAt pf c r₀) ≤ ordJNormAt pf c := by
  have hl : 0 < ordLAt pf c := by have := (ordLAt_even_one_lt pf c).2; omega
  rw [← ordJLit_modAt]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.mem_map.2 ⟨r₀ % ordLAt pf c,
    List.mem_range.2 (Nat.mod_lt _ hl), rfl⟩, rfl⟩)

/-- `tyNorm_ordJLit_leAt` at the period of the procedure. -/
theorem tyNorm_ordJLit_le (c : SheetCode) (r₀ : ℕ) :
    tyNorm (.list (.list Prog.numT)) (ordJLit c r₀) ≤ ordJNorm c :=
  tyNorm_ordJLit_leAt codePeriod (c := c) (r₀ := r₀)

/-- **The size bound of the encoding literal is computable** in the code. -/
theorem ordJNorm_computableAt : Computable (ordJNormAt pf) := by
  have h1 : Primrec fun l : List (List (List NumC)) => (l.map (tyNorm (.list (.list Prog.numT)))).sum :=
    (Primrec.list_sum_of_add Primrec.nat_add).comp (Primrec.list_map Primrec.id
      ((tyNorm_primrec (.list (.list Prog.numT))).comp Primrec.snd).to₂)
  exact h1.to_comp.comp (Prog.ordJLits_computableAt pf)

/-- `ordJNorm_computableAt` at the period of the procedure. -/
theorem ordJNorm_computable : Computable ordJNorm :=
  ordJNorm_computableAt codePeriod

/-- The entry bound of the literal leaves is monotone in the bound of the entries of `Jl`. -/
theorem leafEntryB_le_of_le (q P w : ℕ) {BJ BJ' : ℕ} (h : BJ ≤ BJ') :
    ∀ d, leafEntryB q P BJ w d ≤ leafEntryB q P BJ' w d
  | 0 => max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) _)) (capXB_le_of_le q P h))
  | d + 1 => by
    have ih := leafEntryB_le_of_le q P w h d
    exact max_le_max (Nat.pow_le_pow_left ih _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih))) _))

/-- **The size bound of the literal leaves is monotone** in the size of the literal of `J`. -/
theorem leafLitLT_le_of_leAt (c : SheetCode) {nJ nJ' : ℕ} (h : nJ ≤ nJ') (D w : ℕ) :
    leafLitLTAt pf c nJ D w ≤ leafLitLTAt pf c nJ' D w :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (leafEntryB_le_of_le _ _ _ (Nat.add_le_add_right h 4) D) 2)

/-- `leafLitLT_le_of_leAt` at the period of the procedure. -/
theorem leafLitLT_le_of_le (c : SheetCode) {nJ nJ' : ℕ} (h : nJ ≤ nJ') (D w : ℕ) :
    leafLitLT c nJ D w ≤ leafLitLT c nJ' D w :=
  leafLitLT_le_of_leAt codePeriod (c := c) (nJ := nJ) (nJ' := nJ') (h := h) (D := D) (w := w)

end SymPlGH.Decision.Compile.Bal.OrdPal
