module

public import SymPlGH.Decision.Branch.PrimWitness
public import SymPlGH.Decision.Branch.PrimNecAux
public import SymPlGH.Decision.Branch.PrimaryData
public import SymPlGH.Decision.Run.M1Law
public import SymPlGH.Decision.Primary.OddFactor

/-!
# The finite tests of Lemma 45.1 at the outcome of the necessity

Lemma 45.1, at the bounded period of Theorem 45.2. Let `D` be the dephased
datum of a sorted edge `B` whose colour `0` lies in class `0` on both shores, with the split,
the moment laws and the quadratic marks of the necessity (`SplitConclusion`,
`easyMark_normalizedMoment`). The choices of `D` at the period `N = Spec.tExp c` pass the
finite tests (`buildFacts_witIn`). Every number met is a root of unity in the field of the
numbers of the code, so its order divides `N`, which replaces the odd period and the
two-power exponent of the split by `3 o` and `ν`, `N = 2^ν o` (`pow_tExp`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.Arithmetic PlanarCounting.Statement SymPlGH.TwoSorted
open scoped ComplexConjugate

section Facts

variable {F : ExactFieldPresentation} {l r q m n : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {L : List ℝ} (hL : List.Forall₂ RealTest.Describes c.vars L)
  (memB : ∀ x y, F.complexEmbedding (B x y) ∈ genField L)
  (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
  (D : TwinPhaseCompletionData F l r q q) (κ : F.K)
  (cls0L : D.leftClass ⟨0, hl⟩ = ⟨0, hq⟩) (cls0R : D.rightClass ⟨0, hr⟩ = ⟨0, hq⟩)
  (rowOne : ∀ b, D.core ⟨0, hq⟩ b = 1) (colOne : ∀ a, D.core a ⟨0, hq⟩ = 1)
  (κne : κ ≠ 0)
  (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y))
  (lrep : Fin q → Fin l) (rrep : Fin q → Fin r)
  (repL : ∀ i, D.leftClass (lrep i) = i) (repR : ∀ j, D.rightClass (rrep j) = j)
  (row col : Fin q ≃ Fin m × Fin n)

/-- The choices of the datum. -/
noncomputable abbrev wI : PrimIn l r := witIn c hl hr hq D.leftClass D.rightClass lrep rrep row col

/-- Every left phase is nonzero. -/
theorem leftPhase_ne (x : Fin l) : D.leftPhase x ≠ 0 := by
  intro h; have := D.leftPhase_pow x; rw [h, zero_pow D.period_pos.ne'] at this; exact zero_ne_one this

/-- Every right phase is nonzero. -/
theorem rightPhase_ne (y : Fin r) : D.rightPhase y ≠ 0 := by
  intro h; have := D.rightPhase_pow y; rw [h, zero_pow D.period_pos.ne'] at this; exact zero_ne_one this

include memB in
/-- The core entries of the finite choices read from the outcome of the necessity lie, under the
    complex embedding, in the generated field `genField L`. -/
theorem mem_core (i j : Fin q) :
    F.complexEmbedding ((wI hl hr hq D lrep rrep row col (c := c)).core B i j) ∈ genField L := by
  simp only [PrimIn.core, PrimIn.kap, map_div₀, map_mul]
  exact div_mem (mul_mem (memB _ _) (memB _ _)) (mul_mem (memB _ _) (memB _ _))

include memB in
/-- The row multipliers of the finite choices read from the outcome of the necessity lie, under the
    complex embedding, in the generated field `genField L`. -/
theorem mem_xi (x : Fin l) :
    F.complexEmbedding ((wI hl hr hq D lrep rrep row col (c := c)).xi B x) ∈ genField L := by
  simp only [PrimIn.xi, PrimIn.kap, map_div₀]
  exact div_mem (memB _ _) (memB _ _)

include memB in
/-- The column multipliers of the finite choices read from the outcome of the necessity lie, under
    the complex embedding, in the generated field `genField L`. -/
theorem mem_eta (y : Fin r) :
    F.complexEmbedding ((wI hl hr hq D lrep rrep row col (c := c)).eta B y) ∈ genField L := by
  simp only [PrimIn.eta, PrimIn.kap, map_div₀]
  exact div_mem (memB _ _) (memB _ _)

include memB in
/-- The moments of the finite choices read from the outcome of the necessity lie, under the complex
    embedding, in the generated field `genField L`. -/
theorem mem_mom (side : Bool) (s : ℕ) (i : Fin q) :
    F.complexEmbedding ((wI hl hr hq D lrep rrep row col (c := c)).mom B side s i) ∈ genField L := by
  cases side
  · simp only [PrimIn.mom, Bool.false_eq_true, ↓reduceIte, map_sum]
    refine sum_mem fun x _ => ?_
    split_ifs
    · rw [map_pow]; exact pow_mem (mem_xi memB hl hr hq D lrep rrep row col x) _
    · rw [map_zero]; exact zero_mem _
  · simp only [PrimIn.mom, ↓reduceIte, map_sum]
    refine sum_mem fun y _ => ?_
    split_ifs
    · rw [map_pow]; exact pow_mem (mem_eta memB hl hr hq D lrep rrep row col y) _
    · rw [map_zero]; exact zero_mem _

include hL in
/-- **Roots of unity among the numbers of the code have order dividing `N`.** -/
theorem tors {z : F.K} (hz : F.complexEmbedding z ∈ genField L) {k : ℕ} (hk : 0 < k) (h1 : z ^ k = 1) :
    z ^ Spec.tExp c = 1 := by
  apply F.complexEmbedding.injective
  rw [map_pow, map_one]
  exact M1.pow_tExp hL hz (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [← map_pow, h1, map_one]⟩)

include cls0L cls0R rowOne colOne κne scaled repL repR in
/-- The core of the finite choices read from the outcome of the necessity is the core of the cyclic
    datum. -/
theorem core_wI (i j : Fin q) :
    (wI hl hr hq D lrep rrep row col (c := c)).core B i j = D.core i j := by
  simp only [PrimIn.core, PrimIn.kap, scaled, repL, repR, cls0L, cls0R, rowOne, colOne]
  have h1 := leftPhase_ne D (lrep i); have h2 := rightPhase_ne D (rrep j)
  have h3 := leftPhase_ne D ⟨0, hl⟩; have h4 := rightPhase_ne D ⟨0, hr⟩
  field_simp

include cls0L cls0R colOne κne scaled in
/-- The row multiplier at `x` of the finite choices read from the outcome of the necessity is the
    left phase of the cyclic datum at `x` divided by its left phase at `0`. -/
theorem xi_wI (x : Fin l) :
    (wI hl hr hq D lrep rrep row col (c := c)).xi B x = D.leftPhase x / D.leftPhase ⟨0, hl⟩ := by
  simp only [PrimIn.xi, PrimIn.kap, scaled, cls0L, cls0R, colOne]
  have h3 := leftPhase_ne D ⟨0, hl⟩; have h4 := rightPhase_ne D ⟨0, hr⟩
  field_simp

include cls0L cls0R rowOne κne scaled in
/-- The column multiplier at `y` of the finite choices read from the outcome of the necessity is
    the right phase of the cyclic datum at `y` divided by its right phase at `0`. -/
theorem eta_wI (y : Fin r) :
    (wI hl hr hq D lrep rrep row col (c := c)).eta B y = D.rightPhase y / D.rightPhase ⟨0, hr⟩ := by
  simp only [PrimIn.eta, PrimIn.kap, scaled, cls0L, cls0R, rowOne]
  have h3 := leftPhase_ne D ⟨0, hl⟩; have h4 := rightPhase_ne D ⟨0, hr⟩
  field_simp

include cls0L cls0R rowOne colOne κne scaled in
/-- The class moments of the choices are a nonzero multiple of those of the datum. -/
theorem mom_wI (side : Bool) (s : ℕ) :
    ∃ k : F.K, k ≠ 0 ∧ ∀ i, (wI hl hr hq D lrep rrep row col (c := c)).mom B side s i =
      k * classMom D side s i := by
  cases side
  · refine ⟨(D.leftPhase ⟨0, hl⟩ ^ s)⁻¹, inv_ne_zero (pow_ne_zero _ (leftPhase_ne D _)), fun i => ?_⟩
    simp only [PrimIn.mom, Bool.false_eq_true, ↓reduceIte, classMom, SymPlGH.TwoSorted.classMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [xi_wI (hl := hl) (hr := hr) (hq := hq) (D := D) (κ := κ) (cls0L := cls0L) (cls0R := cls0R)
      (colOne := colOne) (κne := κne) (scaled := scaled)]
    rw [mul_ite, mul_zero]
    congr 1
    rw [div_eq_inv_mul, mul_pow, inv_pow]
  · refine ⟨(D.rightPhase ⟨0, hr⟩ ^ s)⁻¹, inv_ne_zero (pow_ne_zero _ (rightPhase_ne D _)), fun i => ?_⟩
    simp only [PrimIn.mom, ↓reduceIte, classMom, SymPlGH.TwoSorted.classMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [eta_wI (hl := hl) (hr := hr) (hq := hq) (D := D) (κ := κ) (cls0L := cls0L) (cls0R := cls0R)
      (rowOne := rowOne) (κne := κne) (scaled := scaled)]
    rw [mul_ite, mul_zero]
    congr 1
    rw [div_eq_inv_mul, mul_pow, inv_pow]

include cls0L cls0R rowOne colOne κne scaled in
/-- The class moments of the choices are a nonzero multiple of the normalized moments. -/
theorem mom_nm (side : Bool) (s : ℕ) :
    ∃ k : F.K, k ≠ 0 ∧ ∀ i, (wI hl hr hq D lrep rrep row col (c := c)).mom B side s i =
      k * D.normalizedMomentAt side s i := by
  obtain ⟨k, hk, e⟩ := mom_wI (hl := hl) (hr := hr) (hq := hq) (D := D) (κ := κ) (cls0L := cls0L)
    (cls0R := cls0R) (rowOne := rowOne) (colOne := colOne) (κne := κne) (scaled := scaled) (lrep := lrep)
    (rrep := rrep) (row := row) (col := col) (c := c) side s
  obtain ⟨ρ, hρ, e2, -⟩ := normalizedMomentAt_eq_div D side s
  have hmod : ∀ i, classMom D side (s % D.period) i = classMom D side s i := by
    intro i
    cases side
    · exact classMoment_eq_of_modEq _ _ _ D.leftPhase_pow (Nat.mod_mod _ _) i
    · exact classMoment_eq_of_modEq _ _ _ D.rightPhase_pow (Nat.mod_mod _ _) i
  refine ⟨k * ρ, mul_ne_zero hk hρ, fun i => ?_⟩
  rw [e i, e2 i, hmod i]
  field_simp

end Facts

/-! ### Orders dividing `N` -/

/-- An element that is both an `oP`-th root of unity for odd `oP` and an `N`-th root of unity at
    the bounded period `N` of the code is an `oddN c`-th root of unity. -/
theorem odd_root {M : Type*} [Monoid M] {x : M} {oP : ℕ} (c : SheetCode) (ho : Odd oP) (h1 : x ^ oP = 1)
    (hN : x ^ Spec.tExp c = 1) : x ^ oddN c = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.1
  have d1 := orderOf_dvd_of_pow_eq_one h1
  have d2 := orderOf_dvd_of_pow_eq_one hN
  rw [← two_pow_mul_oddN c] at d2
  have hodd : Odd (orderOf x) := Odd.of_dvd_nat ho d1
  have hc : Nat.Coprime (orderOf x) (2 ^ nuN c) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hodd)
  exact hc.dvd_of_dvd_mul_left d2

/-- An element that is both a `2^t`-th root of unity and an `N`-th root of unity at the bounded
    period `N` of the code is a `2^(nuN c)`-th root of unity. -/
theorem two_root {M : Type*} [Monoid M] {x : M} {t : ℕ} (c : SheetCode) (h1 : x ^ (2 ^ t) = 1)
    (hN : x ^ Spec.tExp c = 1) : x ^ (2 ^ nuN c) = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.1
  have d1 := orderOf_dvd_of_pow_eq_one h1
  have d2 := orderOf_dvd_of_pow_eq_one hN
  rw [← two_pow_mul_oddN c] at d2
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d1
  rw [hk] at d2 ⊢
  have hc : Nat.Coprime (2 ^ k) (oddN c) := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (odd_oddN c))
  exact hc.dvd_of_dvd_mul_right d2

/-- The product `3 · oddN c · 2^(nuN c)` is three times the bounded period of the code. -/
theorem three_N (c : SheetCode) : 3 * oddN c * 2 ^ nuN c = 3 * Spec.tExp c := by
  rw [← two_pow_mul_oddN c]; ring

section Split

variable {F : ExactFieldPresentation} {l r q m n : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {L : List ℝ} (hL : List.Forall₂ RealTest.Describes c.vars L)

include hL in
/-- Quotients of related nonzero numbers of the code are roots of unity of order dividing `N`. -/
theorem ratio_tExp {W V : Fin q → F.K} {k : F.K} (hk : k ≠ 0) (hW : ∀ i, W i = k * V i)
    (mem : ∀ i, F.complexEmbedding (W i) ∈ genField L) {i i' : Fin q} (h2 : V i' ≠ 0)
    {E : ℕ} (hE : 0 < E) (he : V i ^ E = V i' ^ E) : (W i / W i') ^ Spec.tExp c = 1 := by
  refine tors hL ?_ hE ?_
  · rw [map_div₀]; exact div_mem (mem i) (mem i')
  · rw [hW, hW, mul_div_mul_left _ _ hk, div_pow, he, div_self (pow_ne_zero _ h2)]

/-- If `W i'` is nonzero and the ratio `W i / W i'` is an `E`-th root of unity, then `W i ^ E = W
    i' ^ E`. -/
theorem pow_eq_of_ratio {W : Fin q → F.K} {i i' : Fin q} (h2 : W i' ≠ 0) {E : ℕ}
    (h : (W i / W i') ^ E = 1) : W i ^ E = W i' ^ E := by
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h; exact h

include hL in
/-- **The marks at the bounded exponent** from the marks of the normalized moments. -/
theorem easy_transfer {J : Type*} [CommGroup J] (e : Fin m ≃ J) {W V : Fin m → F.K} {k : F.K}
    (hk : k ≠ 0) (hW : ∀ a, W a = k * V a) (mem : ∀ a, F.complexEmbedding (W a) ∈ genField L)
    {oP t : ℕ} (hoP : 0 < oP) (roots : ∀ a, V a = 0 ∨ V a ^ (oP * 2 ^ t) = 1)
    (h : SymPlGH.Core.GroupCopyEasyMark (fun g : Additive J => F.complexEmbedding (V (e.symm g.toMul)) ^ (2 ^ t))) :
    SymPlGH.Core.GroupCopyEasyMark (fun g : Additive J =>
      F.complexEmbedding (W (e.symm g.toMul)) ^ (2 ^ nuN c)) := by
  by_cases hz : ∀ a, W a = 0
  · left; funext g; simp [hz]
  push Not at hz
  obtain ⟨a₀, ha₀⟩ := hz
  have hV₀ : V a₀ ≠ 0 := by intro h0; apply ha₀; rw [hW, h0, mul_zero]
  set z : Fin m → F.K := fun a => W a / W a₀
  have hWz : ∀ a, W a = W a₀ * z a := fun a => by simp only [z]; field_simp
  have hVz : ∀ a, V a = V a₀ * z a := fun a => by
    simp only [z, hW]; field_simp
  -- each `z a` is zero or a root of unity of order dividing `N`
  have zr : ∀ a, z a = 0 ∨ z a ^ Spec.tExp c = 1 := by
    intro a
    by_cases hVa : V a = 0
    · left; simp only [z, hW, hVa, mul_zero, zero_div]
    · right
      rcases roots a with h0 | ha
      · exact absurd h0 hVa
      rcases roots a₀ with h0 | hb
      · exact absurd h0 hV₀
      exact ratio_tExp hL hk hW mem hV₀ (E := oP * 2 ^ t) (by positivity) (by rw [ha, hb])
  obtain ⟨K, hK, hKp⟩ := pow_two_part (M := ℂ) t (nuN c) (oddN c) (odd_oddN c)
  have zK : ∀ a, F.complexEmbedding (z a) ^ (2 ^ nuN c) = (F.complexEmbedding (z a) ^ (2 ^ t)) ^ K := by
    intro a
    rcases zr a with h0 | h1
    · rw [h0, map_zero, zero_pow (by positivity), zero_pow (by positivity), zero_pow hK.ne']
    · apply hKp
      rw [two_pow_mul_oddN c, ← map_pow, h1, map_one]
  -- the chain of scalings and powers
  have h1 := SymPlGH.Core.groupCopyEasyMark_scale h ((F.complexEmbedding (V a₀) ^ (2 ^ t))⁻¹)
  have h2 : SymPlGH.Core.GroupCopyEasyMark (fun g : Additive J =>
      F.complexEmbedding (z (e.symm g.toMul)) ^ (2 ^ t)) := by
    convert h1 using 2 with g
    rw [hVz (e.symm g.toMul), map_mul, mul_pow]
    have : F.complexEmbedding (V a₀) ^ (2 ^ t) ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hV₀)
    field_simp
  have h3 := SymPlGH.Decision.Primary.groupCopyEasyMark_pow h2 K
  have h4 := SymPlGH.Core.groupCopyEasyMark_scale h3 (F.complexEmbedding (W a₀) ^ (2 ^ nuN c))
  convert h4 using 2 with g
  rw [hWz (e.symm g.toMul), map_mul, mul_pow, zK]

end Split

end SymPlGH.Decision.Branch
