module

public import SymPlGH.Hardness.Sorted.CyclesNet
public import SymPlGH.Hardness.Sorted.Matchgate
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# (Lemma 27.15): undoing the normalization

See Lemma 27.15. A function of `n` labels has **matchgate product
form** (`ProdMG`) if it is `c ∏_i ψ_{g(i)}(S_i)`, where `S_i` is the set
of legs whose label has the bit `i`, and every `ψ_g` satisfies the
ordered matchgate identities (`CaiFuMatchgateIdentities`). The
operations of the normalization of Section 27 preserve this form in both
directions:

* the pair operation `I + t X_j X_{j+1}` on the group `g₀` replaces
  `ψ_{g₀}` by `ψ + t ψ(· ∆ {j, j+1})` (`ProdMG.opW`, by
  `caiFuMatchgateIdentities_pairFlip`), and its inverse is proportional
  to the operation with `-t` (`opW_neg_opW`, factor `(1 - t²)^{m_{g₀}}`);
* the translation of the first label by a constant label translates each
  `ψ_g` by `{0}` or not (`ProdMG.shiftFirst`, by
  `CaiFuMatchgateIdentities.translate`).

`ProdMG.of_normalize`: if the normalized member `Q` of
`PlaneClass.normalize` has matchgate product form, so does `f`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge
open scoped Classical symmDiff

variable {e : ℕ} {G : Type}

/-- The legs whose label has the bit `i`. -/
def colSet (n : ℕ) (as : List (Cube e)) (i : Fin e) : Finset (Fin n) :=
  Finset.univ.filter fun k => (as.getD k cube0) i = true

/-- **Matchgate product form** on lists of `n` labels. -/
def ProdMG (group : Fin e → G) (n : ℕ) (F : List (Cube e) → ℂ) : Prop :=
  ∃ (c : ℂ) (ψ : G → Finset (Fin n) → ℂ), (∀ g, CaiFuMatchgateIdentities (ψ g)) ∧
    ∀ as : List (Cube e), as.length = n → F as = c * ∏ i, ψ (group i) (colSet n as i)

/-- A function agreeing on lists of length `n` with one of matchgate product form has matchgate
    product form. -/
theorem ProdMG.congr {group : Fin e → G} {n : ℕ} {F F' : List (Cube e) → ℂ}
    (h : ProdMG group n F) (hF : ∀ as : List (Cube e), as.length = n → F' as = F as) :
    ProdMG group n F' := by
  obtain ⟨c, ψ, hψ, hc⟩ := h
  exact ⟨c, ψ, hψ, fun as has => by rw [hF as has, hc as has]⟩

/-- A scalar multiple of a function of matchgate product form has matchgate product form. -/
theorem ProdMG.smul {group : Fin e → G} {n : ℕ} {F : List (Cube e) → ℂ} (h : ProdMG group n F)
    (κ : ℂ) : ProdMG group n (fun as => κ * F as) := by
  obtain ⟨c, ψ, hψ, hc⟩ := h
  exact ⟨κ * c, ψ, hψ, fun as has => by show κ * F as = _; rw [hc as has, mul_assoc]⟩

/-- The pair addition changes entries `j` and `j + 1` and keeps the others. -/
theorem getD_pairAdd (j : ℕ) (c : Cube e) (as : List (Cube e)) (h : j + 2 ≤ as.length) (k : ℕ) :
    (pairAdd j c as).getD k cube0 =
      if k = j ∨ k = j + 1 then cadd (as.getD k cube0) c else as.getD k cube0 := by
  obtain ⟨pre, a, b, post, rfl, hpre, -⟩ := exists_split (j := j) (k := as.length - (j + 2))
    (as := as) (by omega)
  rw [pairAdd_split c hpre]
  rcases lt_trichotomy k j with hk | rfl | hk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), List.getD_append _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
  · simp [List.getD_append_right, hpre]
  · rcases Nat.lt_or_ge (j + 1) k with hk' | hk'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      rw [show k - pre.length = (k - pre.length - 2) + 2 by omega]
      simp
    · have : k = j + 1 := by omega
      subst this
      simp [List.getD_append_right, hpre]

/-- The pair addition toggles legs `j` and `j + 1` in the column sets of the bits of `c`. -/
theorem colSet_pairAdd {n j : ℕ} (hj : j + 2 ≤ n) (c : Cube e) (as : List (Cube e))
    (has : as.length = n) (i : Fin e) :
    colSet n (pairAdd j c as) i =
      if c i = true then colSet n as i ∆ adjPair (⟨j, by omega⟩ : Fin n) ⟨j + 1, by omega⟩
      else colSet n as i := by
  ext k
  simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [getD_pairAdd j c as (by omega)]
  have hk : (k.val = j ∨ k.val = j + 1) ↔ k ∈ adjPair (⟨j, by omega⟩ : Fin n) ⟨j + 1, by omega⟩ := by
    simp [adjPair, Fin.ext_iff]
  by_cases hc : c i = true
  · simp only [hc, ↓reduceIte, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkk : k.val = j ∨ k.val = j + 1
    · have := hk.mp hkk
      simp only [hkk, ↓reduceIte, cadd_apply, hc, Bool.xor_true, Bool.not_eq_true', this,
        not_true_eq_false, and_false, or_false]
      cases as.getD k cube0 i <;> simp
    · have hnV : k ∉ adjPair (⟨j, by omega⟩ : Fin n) ⟨j + 1, by omega⟩ := fun h => hkk (hk.mpr h)
      simp [hkk, hnV]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [hc]

/-- **The pair operation preserves matchgate product form.** -/
theorem ProdMG.opW {group : Fin e → G} {n : ℕ} {F : List (Cube e) → ℂ} (h : ProdMG group n F)
    (g₀ : G) {j : ℕ} (hj : j + 2 ≤ n) (t : ℂ) : ProdMG group n (opW group g₀ j t F) := by
  obtain ⟨c, ψ, hψ, hc⟩ := h
  set V := adjPair (⟨j, by omega⟩ : Fin n) ⟨j + 1, by omega⟩
  refine ⟨c, fun h s => if h = g₀ then ψ h s + t * ψ h (s ∆ V) else ψ h s, fun h => ?_,
    fun as has => ?_⟩
  · by_cases hh : h = g₀
    · simp only [hh, ↓reduceIte]
      exact caiFuMatchgateIdentities_pairFlip (j := ⟨j, by omega⟩) (j' := ⟨j + 1, by omega⟩) rfl
        (hψ g₀) t
    · simp only [hh, ↓reduceIte]; exact hψ h
  · simp only [Cycles.opW]
    have hterm : ∀ d : Cube e, tiedWeight group (flipWeight g₀ t) d * F (pairAdd j d as) =
        c * ∏ i, (flipWeight g₀ t (group i) (d i) *
          ψ (group i) (if d i = true then colSet n as i ∆ V else colSet n as i)) := by
      intro d
      rw [hc _ (by rw [length_pairAdd _ _ _ (by omega), has])]
      simp only [tiedWeight, colSet_pairAdd hj d as has, Finset.prod_mul_distrib]
      ring
    simp only [hterm, ← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← Fintype.prod_sum (fun i (b : Bool) => flipWeight g₀ t (group i) b *
      ψ (group i) (if b = true then colSet n as i ∆ V else colSet n as i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    by_cases hg : group i = g₀
    · simp [flipWeight, hg]; ring
    · simp [flipWeight, hg]

/-- **The inverse of the pair operation** is proportional to the
operation with `-t`. -/
theorem opW_neg_opW (group : Fin e → G) (g₀ : G) {n j : ℕ} (hj : j + 2 ≤ n) (t : ℂ)
    (F : List (Cube e) → ℂ) (as : List (Cube e)) (has : as.length = n) :
    opW group g₀ j (-t) (opW group g₀ j t F) as =
      (1 - t ^ 2) ^ mult group g₀ * F as := by
  have hinner : ∀ d : Cube e, (∑ c, tiedWeight group (flipWeight g₀ (-t)) c *
      tiedWeight group (flipWeight g₀ t) (cadd c d)) =
      if d = cube0 then (1 - t ^ 2) ^ mult group g₀ else 0 := by
    intro d
    simp only [tiedWeight, ← Finset.prod_mul_distrib, cadd_apply]
    rw [← Fintype.prod_sum (fun i (b : Bool) => flipWeight g₀ (-t) (group i) b *
      flipWeight g₀ t (group i) (xor b (d i)))]
    have hper : ∀ i, (∑ b : Bool, flipWeight g₀ (-t) (group i) b *
        flipWeight g₀ t (group i) (xor b (d i))) =
        if d i = true then 0 else (if group i = g₀ then 1 - t ^ 2 else 1) := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hd : d i = true <;> by_cases hg : group i = g₀
      · simp [flipWeight, hd, hg]
      · simp [flipWeight, hd, hg]
      · simp [flipWeight, hd, hg]; ring
      · simp [flipWeight, hd, hg]
    simp only [hper]
    by_cases hd : d = cube0
    · subst hd
      simp only [cube0, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
      obtain ⟨i, hi⟩ : ∃ i, d i = true := by
        by_contra h
        push Not at h
        exact hd (funext fun i => by simpa [cube0] using h i)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hlen : ∀ d : Cube e, j + 2 ≤ (pairAdd j d as).length := fun d => by
    rw [length_pairAdd _ _ _ (by omega)]; omega
  calc opW group g₀ j (-t) (opW group g₀ j t F) as
      = ∑ c, ∑ c', tiedWeight group (flipWeight g₀ (-t)) c *
          (tiedWeight group (flipWeight g₀ t) c' * F (pairAdd j (cadd c c') as)) := by
        simp only [Cycles.opW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [pairAdd_pairAdd _ _ _ _ (by omega)]
    _ = ∑ c, ∑ d, tiedWeight group (flipWeight g₀ (-t)) c *
          (tiedWeight group (flipWeight g₀ t) (cadd c d) * F (pairAdd j d as)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact Fintype.sum_equiv ⟨fun c' => cadd c c', fun d => cadd c d,
          fun c' => cadd_cancel_left c c', fun d => cadd_cancel_left c d⟩ _ _
          (fun c' => by simp only [Equiv.coe_fn_mk, cadd_cancel_left])
    _ = ∑ d, (∑ c, tiedWeight group (flipWeight g₀ (-t)) c *
          tiedWeight group (flipWeight g₀ t) (cadd c d)) * F (pairAdd j d as) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = (1 - t ^ 2) ^ mult group g₀ * F as := by
        simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [pairAdd_cube0 _ _ (by omega)]

/-- Shifting the first entry twice by the same label is the identity. -/
theorem shiftFirst_shiftFirst (p : Cube e) (as : List (Cube e)) :
    shiftFirst p (shiftFirst p as) = as := by
  cases as with
  | nil => rfl
  | cons b bs => simp [shiftFirst, cadd_assoc]

/-- Shifting the first entry preserves the length of the list. -/
theorem length_shiftFirst (p : Cube e) (as : List (Cube e)) :
    (shiftFirst p as).length = as.length := by
  cases as <;> rfl

/-- Shifting the first entry toggles leg zero in the column sets of the bits of `p`. -/
theorem colSet_shiftFirst {n : ℕ} (hn : 0 < n) (p : Cube e) (as : List (Cube e))
    (has : as.length = n) (i : Fin e) :
    colSet n (shiftFirst p as) i =
      if p i = true then colSet n as i ∆ {(⟨0, hn⟩ : Fin n)} else colSet n as i := by
  cases as with
  | nil => simp at has; omega
  | cons b bs =>
    ext k
    simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [shiftFirst, List.getD_cons_zero, cadd_apply]
      by_cases hp : p i = true
      · simp [hp, Finset.mem_symmDiff]
      · simp only [Bool.not_eq_true] at hp
        simp [hp]
    | succ k =>
      simp only [shiftFirst, List.getD_cons_succ]
      split_ifs
      · simp [Finset.mem_symmDiff, Fin.ext_iff, colSet]
      · simp [colSet]

/-- **Translating the first label preserves matchgate product form.** -/
theorem ProdMG.shiftFirst {group : Fin e → G} {n : ℕ} (hn : 0 < n) {F : List (Cube e) → ℂ}
    (h : ProdMG group n F) {p : Cube e} (hp : IsConst group p) :
    ProdMG group n (fun as => F (Cycles.shiftFirst p as)) := by
  obtain ⟨c, ψ, hψ, hc⟩ := h
  obtain ⟨bits, rfl⟩ := exists_constLabel_of_isConst hp
  refine ⟨c, fun g s => ψ g (if bits g = true then s ∆ {(⟨0, hn⟩ : Fin n)} else s), fun g => ?_,
    fun as has => ?_⟩
  · by_cases hb : bits g = true
    · simp only [hb, ↓reduceIte]; exact (hψ g).translate _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hψ g
  · show F (Cycles.shiftFirst _ as) = _
    rw [hc _ (by rw [length_shiftFirst, has])]
    simp only [colSet_shiftFirst hn _ as has]
    rfl

/-- If the result of admissible Walsh operations has matchgate product form, so does the original
    function. -/
theorem ProdMG.of_ops {group : Fin e → G} {n : ℕ} :
    ∀ (ops : List (G × ℕ × ℂ)) {F : List (Cube e) → ℂ},
      (∀ op ∈ ops, op.2.1 + 2 ≤ n ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1) →
      ProdMG group n (applyOpsW group ops F) → ProdMG group n F
  | [], _, _, h => h
  | op :: ops, F, hops, h => by
    obtain ⟨hj, h1, h2⟩ := hops op (by simp)
    have h' := ProdMG.of_ops ops (F := Cycles.opW group op.1 op.2.1 op.2.2 F)
      (fun o ho => hops o (by simp [ho])) h
    have hne : (1 - op.2.2 ^ 2) ^ mult group op.1 ≠ 0 := by
      refine pow_ne_zero _ ?_
      have : 1 - op.2.2 ^ 2 = (1 - op.2.2) * (1 + op.2.2) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1))
        (fun h => h2 (by linear_combination h))
    refine ((h'.opW op.1 hj (-op.2.2)).smul ((1 - op.2.2 ^ 2) ^ mult group op.1)⁻¹).congr
      fun as has => ?_
    rw [opW_neg_opW group op.1 hj op.2.2 F as has, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **(Lemma 27.15).** If the normalized member of `PlaneClass.normalize` has
matchgate product form, so does the original member. -/
theorem ProdMG.of_normalize {group : Fin e → G} {n : ℕ} {Q f : Tensor e} {p : Cube e}
    {ops : List (G × ℕ × ℂ)} {κ : ℂ} (hp : IsConst group p) (hκ : κ ≠ 0)
    (hops : ∀ op ∈ ops, op.2.1 + 2 ≤ n + 1 ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1)
    (hrel : ∀ as : List (Cube e), as.length = n + 1 →
      walshL as Q = κ * applyOpsW group ops (fun bs => walshL (Cycles.shiftFirst p bs) f) as)
    (hQ : ProdMG group (n + 1) fun as => walshL as Q) :
    ProdMG group (n + 1) fun as => walshL as f := by
  have h1 : ProdMG group (n + 1)
      (applyOpsW group ops fun bs => walshL (Cycles.shiftFirst p bs) f) :=
    (hQ.smul κ⁻¹).congr fun as has => by rw [hrel as has, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  have h2 := (ProdMG.of_ops ops hops h1).shiftFirst (Nat.succ_pos n) hp
  exact h2.congr fun as _ => by simp only [shiftFirst_shiftFirst]

end SymPlGH.Hardness.Sorted.Cycles
