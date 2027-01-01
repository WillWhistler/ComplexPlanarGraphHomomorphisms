module

public import SymPlGH.Hardness.Sorted.CyclesFour
public import SymPlGH.Hardness.Sorted.CyclesQP

/-!
# The matchgate product form at a member of any positive arity, with the parity

Theorem 27.1: every nonzero member `f` of the class has a
Walsh transform of matchgate product form. Here the conclusion of
Section 27 at normalized members (`NormalizedProductForm`) is moved to
every nonzero member through `PlaneClass.normalize` and its undoing
(Lemma 27.15), together with the parity: the Walsh transform of `f` is supported
on label tuples with one fixed sum `ε` (bit by bit, the parity of the
number of legs carrying the bit).

* `normalizedProductForm_one`: at arity one the product form holds in
  every class (a normalized unary is the point mass at the zero label),
  so networks are needed only from arity two on;
* `PlaneClass.prodMG_of_normalized`: the product form and the parity at
  every positive arity, from the normalized product form at that arity
  when it is at least two.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge SymPlGH.Core
open scoped Classical symmDiff

variable {e : ℕ} {G : Type} {group : Fin e → G}

/-- Support of a function of label lists on tuples with sum `ε`. -/
def SupParity (n : ℕ) (F : List (Cube e) → ℂ) (ε : Cube e) : Prop :=
  ∀ as : List (Cube e), as.length = n → F as ≠ 0 → listSum as = ε

/-- The parity support property is preserved by a Walsh operation. -/
theorem SupParity.opW {n j : ℕ} (hj : j + 2 ≤ n) {F : List (Cube e) → ℂ} {ε : Cube e}
    (h : SupParity n F ε) (g₀ : G) (t : ℂ) : SupParity n (opW group g₀ j t F) ε := by
  intro as has hne
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hF := right_ne_zero_of_mul hc
  rw [← listSum_pairAdd j c as (by omega)]
  exact h _ (by rw [length_pairAdd j c as (by omega), has]) hF

/-- The parity support property of the result of admissible Walsh operations gives that of the
    original. -/
theorem SupParity.of_ops {n : ℕ} {ε : Cube e} :
    ∀ (ops : List (G × ℕ × ℂ)) {F : List (Cube e) → ℂ},
      (∀ op ∈ ops, op.2.1 + 2 ≤ n ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1) →
      SupParity n (applyOpsW group ops F) ε → SupParity n F ε
  | [], _, _, h => h
  | op :: ops, F, hops, h => by
    obtain ⟨hj, h1, h2⟩ := hops op (by simp)
    have h' := SupParity.of_ops ops (F := Cycles.opW group op.1 op.2.1 op.2.2 F)
      (fun o ho => hops o (by simp [ho])) h
    have hne : (1 - op.2.2 ^ 2) ^ mult group op.1 ≠ 0 := by
      refine pow_ne_zero _ ?_
      have : 1 - op.2.2 ^ 2 = (1 - op.2.2) * (1 + op.2.2) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1))
        (fun h => h2 (by linear_combination h))
    intro as has hF
    refine SupParity.opW (group := group) hj h' op.1 (-op.2.2) as has ?_
    rw [opW_neg_opW group op.1 hj op.2.2 F as has]
    exact mul_ne_zero hne hF

/-- A list of length `N` is the list of a tuple. -/
theorem list_eq_ofFn_of_length {N : ℕ} {as : List (Cube e)} (h : as.length = N) :
    ∃ α : Fin N → Cube e, as = List.ofFn α := by
  subst h
  exact ⟨as.get, (List.ofFn_get as).symm⟩

/-- Bit `i` of a sum of labels is the parity of the column set at `i`. -/
theorem listSum_apply_card {N : ℕ} {as : List (Cube e)} (h : as.length = N) (i : Fin e) :
    listSum as i = decide (Odd (colSet N as i).card) := by
  obtain ⟨α, rfl⟩ := list_eq_ofFn_of_length h
  rw [colSet_ofFn]
  exact Net.fsum_apply α i

/-- The point mass at the empty set satisfies the matchgate identities. -/
theorem caiFuMatchgateIdentities_delta {V : Type} [LinearOrder V] :
    CaiFuMatchgateIdentities (fun s : Finset V => if s = ∅ then (1 : ℂ) else 0) := by
  intro first second
  refine Finset.sum_eq_zero fun port hp => ?_
  by_cases h1 : first ∆ {port} = ∅
  · by_cases h2 : second ∆ {port} = ∅
    · exfalso
      have e1 : first = {port} := symmDiff_eq_bot.mp h1
      have e2 : second = {port} := symmDiff_eq_bot.mp h2
      rw [e1, e2, symmDiff_self] at hp
      simp at hp
    · simp [h2]
  · simp [h1]

/-- **Arity one.** A normalized unary of the class is the point mass at
the zero label, of product form. -/
theorem normalizedProductForm_one (C : PlaneClass group) : NormalizedProductForm C 1 := by
  intro Q hQ _ hone
  obtain ⟨a0, -, huniq⟩ := C.lastLeg_unique [] (C.mem_of_eq hQ rfl) (by simp)
  have h0 : a0 = cube0 := (huniq cube0 (by simpa using hone ▸ one_ne_zero)).symm
  refine ⟨1, fun _ s => if s = ∅ then 1 else 0, fun _ => caiFuMatchgateIdentities_delta,
    fun as has => ?_⟩
  beta_reduce
  obtain ⟨a, rfl⟩ : ∃ a, as = [a] := by
    match as, has with
    | [a], _ => exact ⟨a, rfl⟩
  rw [one_mul]
  by_cases ha : a = cube0
  · subst ha
    have : ∀ i, colSet 1 [(cube0 : Cube e)] i = ∅ := fun i => by
      ext k
      simp [colSet, cube0]
    simp only [this, ↓reduceIte, Finset.prod_const_one]
    simpa using hone
  · have hz : walshL [a] Q = 0 := by
      by_contra hz
      exact ha ((huniq a (by simpa using hz)).trans h0)
    rw [hz]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    have : colSet 1 [a] i ≠ ∅ := by
      intro hc
      have hm : (0 : Fin 1) ∉ colSet 1 [a] i := by rw [hc]; simp
      apply hm
      simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have : a i = true := by simpa [cube0] using hi
      simpa using this
    simp [this]

/-- A normalized tensor of product form is supported on tuples of zero
sum, at all labels (not only constant ones): rebuild each column at
constant labels. -/
theorem supParity_of_normalized {N : ℕ} {Q : Tensor e}
    (hev : ∀ as : List (Cube e), as.length = N → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0))
    (hone : walshL (List.replicate N cube0) Q = 1)
    (hP : ProdMG group N fun as => walshL as Q) :
    SupParity N (fun as => walshL as Q) cube0 := by
  obtain ⟨c, ψ, -, hc⟩ := hP
  have hcol0 : ∀ i, colSet N (List.replicate N (cube0 : Cube e)) i = ∅ := fun i => by
    ext k
    simp [colSet, cube0]
  have h1 : walshL (List.replicate N cube0) Q =
      c * ∏ i, ψ (group i) (colSet N (List.replicate N cube0) i) := hc _ (by simp)
  rw [hone] at h1
  simp only [hcol0] at h1
  have hψ0 : ∀ g, (∃ i, group i = g) → ψ g ∅ ≠ 0 := by
    rintro g ⟨i, rfl⟩ h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero] at h1
    exact one_ne_zero h1
  intro as has hne
  have hne' : walshL as Q ≠ 0 := hne
  have hcas : walshL as Q = c * ∏ i, ψ (group i) (colSet N as i) := hc as has
  rw [hcas] at hne'
  replace hne := hne'
  have hcne := left_ne_zero_of_mul hne
  have hfac : ∀ i, ψ (group i) (colSet N as i) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne)) i (Finset.mem_univ i)
  funext i0
  let bs : List (Cube e) := List.ofFn fun k : Fin N =>
    fun j => decide (group j = group i0 ∧ k ∈ colSet N as i0)
  have hbsl : bs.length = N := by simp [bs]
  have hbcol : ∀ j, colSet N bs j = if group j = group i0 then colSet N as i0 else ∅ := by
    intro j
    simp only [bs, colSet_ofFn, legSet]
    split_ifs with hj
    · ext k
      simp [hj]
    · ext k
      simp [hj]
  have hbc : ∀ x ∈ bs, IsConst group x := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    intro j j' hjj
    simp [hjj]
  have hbne : walshL bs Q ≠ 0 := by
    have hcbs : walshL bs Q = c * ∏ i, ψ (group i) (colSet N bs i) := hc bs hbsl
    rw [hcbs]
    refine mul_ne_zero hcne (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    rw [hbcol j]
    split_ifs with hj
    · rw [hj]
      exact hfac i0
    · exact hψ0 _ ⟨j, rfl⟩
  have hsum := (hev bs hbsl hbc).mp hbne
  have hb := congrFun hsum i0
  rw [listSum_apply_card hbsl, hbcol i0] at hb
  simp only [↓reduceIte] at hb
  rw [listSum_apply_card has, hb]

/-- **The matchgate product form with the parity**, at every positive arity: a nonzero
member of the class has a Walsh transform of matchgate product form,
supported on the label tuples of one sum `ε`. At arity one this holds in
every class; from arity two on it needs the normalized product form at
that arity (Lemma 27.9, `normalizedProductForm_of`). -/
theorem PlaneClass.prodMG_of_normalized (C : PlaneClass group) {n : ℕ}
    (hC : 2 ≤ n + 1 → NormalizedProductForm C (n + 1)) {f : Tensor e} (hf : f ∈ C.mem (n + 1))
    (hnz : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ProdMG group (n + 1) (fun as => walshL as f) ∧
      ∃ ε : Cube e, IsConst group ε ∧ ∀ as : List (Cube e), as.length = n + 1 →
        walshL as f ≠ 0 → listSum as = ε := by
  have hC' : NormalizedProductForm C (n + 1) := by
    by_cases hn : 2 ≤ n + 1
    · exact hC hn
    · have : n = 0 := by omega
      subst this
      exact normalizedProductForm_one C
  obtain ⟨Q, hQ, hev, hone, p, ops, κ, hp, hκ, hops, hrel⟩ := C.normalize_core n hf hnz
  have hPQ := hC' Q hQ hev hone
  refine ⟨ProdMG.of_normalize hp hκ hops hrel hPQ, p, hp, ?_⟩
  have hQpar := supParity_of_normalized hev hone hPQ
  have hops' : SupParity (n + 1)
      (applyOpsW group ops fun bs => walshL (Cycles.shiftFirst p bs) f) cube0 := by
    intro as has hne
    refine hQpar as has ?_
    show walshL as Q ≠ 0
    rw [hrel as has]
    exact mul_ne_zero hκ hne
  have hshift := SupParity.of_ops ops hops hops'
  intro as has hne
  obtain ⟨b, bs, rfl⟩ : ∃ b bs, as = b :: bs := by
    match as, has with
    | b :: bs, _ => exact ⟨b, bs, rfl⟩
  have h1 := hshift (Cycles.shiftFirst p (b :: bs)) (by rw [length_shiftFirst, has])
    (by show walshL (Cycles.shiftFirst p (Cycles.shiftFirst p (b :: bs))) f ≠ 0
        rw [shiftFirst_shiftFirst]; exact hne)
  rw [listSum_shiftFirst] at h1
  calc listSum (b :: bs) = cadd p (cadd p (listSum (b :: bs))) := by
        rw [← cadd_assoc, cadd_self, cadd_comm, cadd_cube0]
    _ = p := by rw [h1, cadd_cube0]

end SymPlGH.Hardness.Sorted.Cycles
