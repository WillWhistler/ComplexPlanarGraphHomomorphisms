module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Lift
public import SymPlGH.Paper.PowRowsAt.Code

/-!
# The lift at a period `ℓ`

The facts on the numbers read from a code at a period `ℓ` of a choice with unit diagonal (even,
`ℓ ≥ 2`, passing the test of a period `periodB`, Section 43.1): the phases and the core are `ℓ`-th roots
of unity, the diagonal of the core has `ℓ / 2`-th power one, the conjugate class moments, and the
spider identities of the replica at classes and at marks of degree `h ≡ 0 (mod ℓ)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic SymPlGH.Decision.RealTest

open SymPlGH.Assembly

theorem ℓ_eq (ℓ : ℕ) (hℓ2 : ℓ % 2 = 0) : ℓ = 2 * (ℓ / 2) := by omega

section Values

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)
  (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)

include ℓ hℓ1 hℓ2 hℓB Lf hL hr hc he hcl hph in
/-- **The phases read from the code are `ℓ`-th roots of unity.** -/
theorem alpha_pow_ℓ (x : Fin q) : NumC.val (envOf L) (alphaN c x) ^ ℓ = 1 := by
  obtain ⟨hx, -⟩ := clsN_spec Lf hL hr hc he x
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hx
  set r0 := repF hr h0
  set rx := repF hr hx
  obtain ⟨E1, -⟩ := periodB_eqs hL hr he (lt_of_le_of_lt (Nat.zero_le _) r0.isLt) hℓB
  have v : NumC.val (envOf L) (alphaN c x) = D x r0 / D rx r0 := by
    simp only [alphaN, NumC.val_mul, NumC.val_inv]
    rw [div_eq_mul_inv, ← entry_val he x r0, ← entry_val he rx r0]; rfl
  rw [v, div_pow, E1 x r0, E1 rx r0, div_self (pow_ne_zero _ (D_ne Lf _ _))]

include ℓ hℓ1 hℓ2 hℓB Lf hL hr he hcl hph in
/-- **The core read from the code is a `ℓ`-th root of unity.** -/
theorem hN_pow_ℓ {C C' : ℕ} (hC : C < nCls c) (hC' : C' < nCls c) :
    NumC.val (envOf L) (hN c C C') ^ ℓ = 1 := by
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hC
  obtain ⟨E1, -⟩ := periodB_eqs hL hr he (lt_of_le_of_lt (Nat.zero_le _) (repF hr h0).isLt) hℓB
  rw [val_hN_eq hr he h0 hC hC', div_pow, E1 (repF hr hC) (repF hr hC'), E1 (repF hr h0) (repF hr h0),
    div_self (pow_ne_zero _ (D_ne Lf _ _))]

include ℓ hℓ1 hℓ2 hℓB Lf hL hr he hcl hph in
/-- **The diagonal of the core read from the code has `ℓ / 2`-th power one.** -/
theorem hN_pow_half_ℓ {C : ℕ} (hC : C < nCls c) : NumC.val (envOf L) (hN c C C) ^ (ℓ / 2) = 1 := by
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hC
  obtain ⟨-, E2⟩ := periodB_eqs hL hr he (lt_of_le_of_lt (Nat.zero_le _) (repF hr h0).isLt) hℓB
  rw [val_hN_eq hr he h0 hC hC, div_pow, E2 (repF hr hC), E2 (repF hr h0),
    div_self (pow_ne_zero _ (D_ne Lf _ _))]

include ℓ hℓ1 hℓ2 hℓB Lf hL hr hc he hcl hph in
/-- **Conjugate class moments**: `conj W_C(n) = W_C(d')` at every exponent `a` when `n + d' ≡ 0 (mod ℓ)`. -/
theorem star_momN_ℓ {n d' : ℕ} (hn : (n + d') % ℓ = 0) (a C : ℕ) :
    star (NumC.val (envOf L) (momN c a n C)) = NumC.val (envOf L) (momN c a d' C) := by
  rw [(momN_val Lf hL hr hc he a n C).2, (momN_val Lf hL hr hc he a d' C).2]
  rw [(ℓ_eq ℓ hℓ2)] at hn
  obtain ⟨t, -, ht⟩ := exp_half hn
  rw [show star (((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum) =
      ((filt c C).map fun x => star ((NumC.val (envOf L) (alphaN c x) ^ a) ^ n)).sum from by
    rw [show star (((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum) =
        starRingEnd ℂ (((filt c C).map fun x => (NumC.val (envOf L) (alphaN c x) ^ a) ^ n).sum) from rfl,
      map_list_sum, List.map_map]
    rfl]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hxq : x < q := hr ▸ List.mem_range.mp (List.mem_filter.mp hx).1
  have ha1 := alpha_tor Lf hL hr hc he hcl hph ⟨x, hxq⟩
  have hp1 := alpha_pow_ℓ Lf hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB ⟨x, hxq⟩
  set z := NumC.val (envOf L) (alphaN c x)
  have ha : Tor (z ^ a) := by
    obtain ⟨m, hm, hzm⟩ := ha1
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]⟩
  have hp : (z ^ a) ^ ℓ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp1, one_pow]
  have hnd : (z ^ a) ^ n * (z ^ a) ^ d' = 1 := by
    rw [← pow_add, ht, ← (ℓ_eq ℓ hℓ2), pow_mul, hp, one_pow]
  rw [star_pow, ha.star_eq_inv, inv_pow]
  exact inv_eq_of_mul_eq_one_right hnd

include ℓ hℓ1 hℓ2 hℓB Lf hL hr he hcl hph in
theorem conjH_pow_ℓ {C : ℕ} (hC : C < nCls c) (a t : ℕ) :
    NumC.val (envOf L) (mN c a C) ^ (ℓ / 2 * t) = 1 := by
  have hp := hN_pow_half_ℓ Lf hL hr he hcl hph ℓ hℓ1 hℓ2 hℓB hC
  rw [mN, NumC.val_conj, NumC.val_npow, ← map_pow, ← pow_mul, mul_comm a, pow_mul, pow_mul, hp, one_pow,
    one_pow, map_one]

include ℓ hℓ1 hℓ2 hℓB Lf hL hr hc he hcl hph in
/-- **The spider identity at one class** at every exponent `a`: the products merging `d'` odd legs carry
`m_C^⌊d'/2⌋`, and with the conjugate of the gauged weight of index `n ≡ -d' (mod ℓ)` they give the class moment
`W_C(d')`. -/
theorem spider_class_ℓ {C : ℕ} (hC : C < nCls c) {n d' : ℕ} (hn : (n + d') % ℓ = 0) (a : ℕ) :
    NumC.val (envOf L) (mN c a C) ^ (d' / 2) * star (NumC.val (envOf L) (wN c a n C)) =
      NumC.val (envOf L) (momN c a d' C) := by
  rw [← star_momN_ℓ Lf hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB hn a C]
  have hn' := hn
  rw [(ℓ_eq ℓ hℓ2)] at hn'
  obtain ⟨t, ht, -⟩ := exp_half hn'
  have e : star (NumC.val (envOf L) (wN c a n C)) =
      NumC.val (envOf L) (mN c a C) ^ ((n + 1) / 2) * star (NumC.val (envOf L) (momN c a n C)) := by
    simp only [wN, mN, NumC.val_mul, NumC.val_npow, NumC.val_conj, star_mul', star_pow, map_pow]
    rfl
  rw [e, ← mul_assoc, ← pow_add, show d' / 2 + (n + 1) / 2 = ℓ / 2 * t by omega,
    conjH_pow_ℓ Lf hL hr he hcl hph ℓ hℓ1 hℓ2 hℓB hC, one_mul]

include ℓ hℓ1 hℓ2 hℓB Lf hL hr hc he hcl hph in
/-- **The spider identity of the replica**, at digit exponents `e`: at every replicated
colour, `m^⌊d'/2⌋ · conj w_n = Π_t W_{c_t}(d')` (the moment of digit `t` at the exponent `e t`) for
`n ≡ -d' (mod ℓ)`. -/
theorem spider_rep_ℓ {d : ℕ} (e : Fin d → ℕ) {n d' : ℕ} (hn : (n + d') % ℓ = 0) (col : Fin d → Fin (nCls c)) :
    (repData fun t => valData c (envOf L) (e t)).m col ^ (d' / 2) *
        star ((repData fun t => valData c (envOf L) (e t)).w n col) =
      ∏ t, NumC.val (envOf L) (momN c (e t) d' (col t)) := by
  simp only [repData, valData, ← Finset.prod_pow]
  rw [show star (∏ t, NumC.val (envOf L) (wN c (e t) n (col t))) =
      ∏ t, star (NumC.val (envOf L) (wN c (e t) n (col t))) from map_prod (starRingEnd ℂ) _ _,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => spider_class_ℓ Lf hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB (col t).isLt hn (e t)

include ℓ hℓ1 hℓ2 hℓB Lf hL hr he hcl hph in
/-- **At a mark of degree `h ≡ 0 (mod ℓ)`** the products merging its legs carry the factor one, at digit exponents
`e`. -/
theorem mark_rep_ℓ {d : ℕ} (e : Fin d → ℕ) {h : ℕ} (hh : h % ℓ = 0) (col : Fin d → Fin (nCls c)) :
    (repData fun t => valData c (envOf L) (e t)).m col ^ (h / 2) = 1 := by
  have hn : (0 + h) % ℓ = 0 := by simpa using hh
  rw [(ℓ_eq ℓ hℓ2)] at hn
  obtain ⟨t, ht, -⟩ := exp_half hn
  simp only [repData, valData, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [show h / 2 = ℓ / 2 * t by omega]
  exact conjH_pow_ℓ Lf hL hr he hcl hph ℓ hℓ1 hℓ2 hℓB (col i).isLt (e i) t

end Values

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
