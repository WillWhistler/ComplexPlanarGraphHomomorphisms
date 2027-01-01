module

public import SymPlGH.Hardness.Ordinary.Chart.ChartNested
public import SymPlGH.Hardness.Ordinary.Chart.Isotropic
public import SymPlGH.Hardness.Ordinary.ClassStack
public import SymPlGH.Core.AffinePolynomialFieldMap

/-!
# The isotropic family is exact adjoinable

Theorem 34.5 with Section 36: at the selected pump `N` with endpoint `(c, t, e, F, ρ, φ)`, the isotropic
family `R(z)(u, v) = [F u v] t⁻¹ z^{d(φ u, φ v)}` of the support components is
exact adjoinable at every positive rational `z` (`exactAdjoinable_endIso`).

Proof. The endpoint is a cube chart with fibres of `t` colours (`endChart`)
on which `N` is an Ising product (`endIsingOn`). The Hadamard powers of `N / c`
are exact adjoinable; the row unary test makes their row sums constant, so
the normalized powers `B_a` are the kernels of the chart
(`IsingOn.powerMatrix_eq_kern`) and exact adjoinable (`exactAdjoinable_rowNormalize`).
Every nonempty series word of the `B_a` is a kernel with parameters in
`(0, 1)`, so all words share the support `F`. `R(z)/(1 + z)^e` lies in the
real polynomial closure of the words (`isotropic_mem_closure`), hence in
the complex one (`coefficientMap_mem_polynomialClosure`), has the support
`F`, is positive there and has rational entries; `RealAdjoinable.stack` and
`RealAdjoinable.exists_exact` conclude.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix
open scoped Classical

section Generic

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}

/-- **The cube chart of an endpoint**: the support classes, the endpoint chart,
fibres of the twin width. -/
def endChart (E : NonnegEndpoint X) : CubeChart n E.e where
  F := E.supp
  φ := E.φ
  h := E.t
  h_pos := E.t_pos
  fibre u x := by
    obtain ⟨b, hub, hb⟩ := E.φ_onto u x
    have hset : (Finset.univ.filter fun w => E.supp.r u w ∧ E.φ w = x) =
        Finset.univ.filter fun w => X b = X w := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E.twin_iff, hb]
      constructor
      · rintro ⟨huw, hw⟩
        exact ⟨E.supp.trans' (E.supp.symm' hub) huw, hw.symm⟩
      · rintro ⟨hbw, hw⟩
        exact ⟨E.supp.trans' hub hbw, hw.symm⟩
    rw [hset, ← E.twin_width b, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The matrix of an endpoint is an Ising product on its chart. -/
def endIsingOn (E : NonnegEndpoint X) : IsingOn (endChart E) X where
  c := E.c
  c_pos := E.c_pos
  ρ := E.ρ
  ρ_pos := E.ρ_pos
  ρ_lt_one := E.ρ_lt_one
  ρ_const := E.ρ_const
  form u v := by
    show X u v = if E.supp.r u v then _ else _
    split_ifs with h
    · exact E.form u v h
    · by_contra hx
      exact h ((E.supp_iff u v).mp hx)

/-- The isotropic family of an endpoint is the isotropic kernel of its chart. -/
theorem endIso_eq_isoKernel (E : NonnegEndpoint X) (z : ℝ) :
    endIso E z = (endChart E).isoKernel z := rfl

end Generic

section Kernels

variable {C : Type} [Fintype C] {e : ℕ} (K : CubeChart C e)

/-- For `r` in `(0, 1)`, every stacking ratio lies in `(0, 1)`. -/
theorem stackRatio_mem {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m : ℕ) :
    0 < stackRatio r (m + 1) ∧ stackRatio r (m + 1) < 1 := by
  have hp : 0 < r ^ (m + 1) := pow_pos h0 _
  have hq : r ^ (m + 1) < 1 := pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero m)
  unfold stackRatio
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- For parameters in `(0, 1)`, the kernel entry is nonzero exactly on the support relation. -/
theorem kern_ne_zero_iff {T : C → Fin e → ℝ} (hT : ∀ u l, 0 < T u l ∧ T u l < 1) (u v : C) :
    K.kern T u v ≠ 0 ↔ K.F u v := by
  unfold CubeChart.kern
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have hh : (0 : ℝ) < (K.h : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast K.h_pos)
    refine (mul_pos hh (Finset.prod_pos fun l _ => ?_)).ne'
    unfold CubeChart.agree
    split_ifs
    · linarith [(hT u l).1]
    · linarith [(hT u l).2]
  · simp [h]

end Kernels

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- A class matrix equal to an exactly adjoinable one is exactly adjoinable. -/
theorem exactAdjoinable_of_eq {M N : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : ExactAdjoinable L M) (e : ∀ a b, M a b = N a b) : ExactAdjoinable L N := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R, hR, fun a b => by rw [read, e]⟩

/-- The words of a family as list products. -/
theorem wordProductReal_eq_prod {k : ℕ} (Bs : Fin k → Matrix (Fin L.order) (Fin L.order) ℝ)
    (w : List (Fin k)) : wordProductReal Bs w = (w.map Bs).prod := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [wordProductReal, ih, List.map_cons, List.prod_cons]

/-- An ordered product of positive powers is a nonempty word. -/
theorem ofFn_pow_mem_words {g : ℕ} (Bs : Fin (g + 1) → Matrix (Fin L.order) (Fin L.order) ℝ)
    (m : Fin (g + 1) → ℕ) :
    ∃ i w, (List.ofFn fun k => Bs k ^ (m k + 1)).prod = wordProductReal Bs (i :: w) := by
  let l : List (Fin (g + 1)) := (List.ofFn fun k => List.replicate (m k + 1) k).flatten
  have hmem : (0 : Fin (g + 1)) ∈ l :=
    List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨0, rfl⟩, List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  obtain ⟨i, w, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  refine ⟨i, w, ?_⟩
  rw [← hl, wordProductReal_eq_prod]
  simp only [l, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def,
    List.map_replicate, List.prod_replicate]

/-- Normalizing an exact adjoinable matrix by a row sum keeps it exact adjoinable. -/
theorem exactAdjoinable_rowNormalize {A : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hA : ExactAdjoinable L A) (u₀ : Fin L.order) :
    ExactAdjoinable L (fun a b => (∑ v, A u₀ v)⁻¹ * A a b) := by
  obtain ⟨R, hR, read⟩ := hA
  refine ExactAdjoinable.smul ⟨R, hR, read⟩ (∑ v, R u₀ v)⁻¹ _ ?_
  rw [map_inv₀, map_sum]
  simp only [read]
  push_cast
  rfl

/-- The normalized pump is exact adjoinable. -/
theorem exactAdjoinable_normalized {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) :
    ExactAdjoinable L (fun a b => E.c⁻¹ * X a b) :=
  exactAdjoinable_of_algebraic (RealAdjoinable.pos_mul (realAdjoinable_of_classActual hX nn)
    (inv_pos.mpr E.c_pos)) fun a b => by
      have h := ratio_algebraic hX a b a a (by rw [E.diag]; exact E.c_pos.ne')
      rwa [E.diag, div_eq_inv_mul] at h

/-- **The isotropic family of the support components is exact adjoinable** at
every positive rational point. -/
theorem exactAdjoinable_endIso (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActual P L X) (nn : ∀ a b, 0 ≤ X a b) (E : NonnegEndpoint X) (r : ℚ)
    (hr : 0 < r) : ExactAdjoinable L (endIso E (r : ℝ)) := by
  set K := endChart E
  set I := endIsingOn E
  set c := E.c
  have hc : 0 < c := E.c_pos
  let u₀ : Fin L.order := ⟨0, L.order_pos⟩
  have eT0 := exactAdjoinable_normalized hX nn E
  -- the Hadamard powers
  have epow : ∀ m : ℕ, ExactAdjoinable L (fun a b => (c⁻¹ * X a b) ^ (m + 1)) := by
    intro m
    induction m with
    | zero => simpa using eT0
    | succ m ih =>
      exact exactAdjoinable_of_eq (ih.had eT0) fun a b => by ring
  have nnpow (m : ℕ) (a b : Fin L.order) : 0 ≤ (c⁻¹ * X a b) ^ (m + 1) :=
    pow_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (nn a b)) _
  have pospow (m : ℕ) (a : Fin L.order) : 0 < ∑ b, (c⁻¹ * X a b) ^ (m + 1) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ => nnpow m a b) (Finset.mem_univ a))
    rw [E.diag, inv_mul_cancel₀ hc.ne', one_pow]
    exact one_pos
  have hsum (m : ℕ) (a : Fin L.order) :
      ∑ b, (c⁻¹ * X a b) ^ (m + 1) = c⁻¹ ^ (m + 1) * ∑ b, X a b ^ (m + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_pow _ _ _
  have hcpow (m : ℕ) : c⁻¹ ^ (m + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hc.ne')
  have rows : ∀ m : ℕ, ∀ u, ∑ v, X u v ^ (m + 1) = ∑ v, X u₀ v ^ (m + 1) := by
    intro m u
    have h := rowUnary_exactAdjoinable nh (epow m) (nnpow m) (pospow m) u u₀
    rw [hsum, hsum] at h
    exact mul_left_cancel₀ (hcpow m) h
  -- the slopes
  let S : Finset ℝ := Finset.univ.image (fun p : Fin L.order × Fin E.e => E.ρ p.1 p.2) ∪ {1 / 2}
  have hS : ∀ x ∈ S, 0 < x ∧ x < 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨E.ρ_pos _ _, E.ρ_lt_one _ _⟩
    · rw [Finset.mem_singleton.mp h]; norm_num
  obtain ⟨g, hg⟩ : ∃ g, S.card = g + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨1 / 2, by simp [S]⟩)
  let rr : Fin (g + 1) → ℝ := fun k => (S.equivFin.symm (Fin.cast hg.symm k)).val
  have hrr : ∀ j, 0 < rr j ∧ rr j < 1 := fun j => hS _ (S.equivFin.symm _).2
  have hinj : Function.Injective rr := by
    intro j j' h
    have := Subtype.ext h
    have := S.equivFin.symm.injective this
    exact Fin.cast_injective _ this
  have hcover : ∀ u l, ∃ j, rr j = I.ρ u l := by
    intro u l
    have hmem : E.ρ u l ∈ S := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(u, l), Finset.mem_univ _, rfl⟩)
    refine ⟨Fin.cast hg (S.equivFin ⟨_, hmem⟩), ?_⟩
    simp [rr]
    rfl
  obtain ⟨a, ha⟩ := isotropic_mem_closure (K := K) I u₀ rr hrr hinj hcover rows
  -- the normalized powers
  let Bs : Fin (g + 1) → Matrix (Fin L.order) (Fin L.order) ℝ :=
    fun k => IsingOn.powerMatrix X u₀ (a k)
  have eB : ∀ k, ExactAdjoinable L (Bs k) := by
    intro k
    refine exactAdjoinable_of_eq (exactAdjoinable_rowNormalize (epow (a k)) u₀) fun u v => ?_
    simp only [Bs, IsingOn.powerMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [hsum, mul_pow]
    have hσ : (∑ v, X u₀ v ^ (a k + 1)) ≠ 0 := by
      have := pospow (a k) u₀
      rw [hsum] at this
      exact fun h0 => by rw [h0, mul_zero] at this; exact lt_irrefl _ this
    field_simp
  have hkern : ∀ k, Bs k = K.kern (fun u l => stackRatio (I.ρ u l) (a k + 1)) := fun k =>
    I.powerMatrix_eq_kern u₀ (a k) (rows (a k))
  have hTk : ∀ k u l, 0 < stackRatio (I.ρ u l) (a k + 1) ∧ stackRatio (I.ρ u l) (a k + 1) < 1 :=
    fun k u l => stackRatio_mem (I.ρ_pos u l) (I.ρ_lt_one u l) (a k)
  have hTconst : ∀ k, K.ClassConst (fun u l => stackRatio (I.ρ u l) (a k + 1)) := by
    intro k u w huw
    show (fun l => stackRatio (I.ρ u l) (a k + 1)) = fun l => stackRatio (I.ρ w l) (a k + 1)
    rw [I.ρ_const u w huw]
  -- the words are kernels with parameters in (0, 1)
  have hwords : ∀ i w, ∃ T : Fin L.order → Fin E.e → ℝ, K.ClassConst T ∧
      (∀ u l, 0 < T u l ∧ T u l < 1) ∧ wordProductReal Bs (i :: w) = K.kern T := by
    intro i w
    induction w generalizing i with
    | nil =>
      exact ⟨_, hTconst i, hTk i, by rw [wordProductReal, wordProductReal, Matrix.mul_one, hkern]⟩
    | cons j w ih =>
      obtain ⟨T, hT, hT01, hw⟩ := ih j
      refine ⟨_ * T, (hTconst i).mul K hT, fun u l => ?_, ?_⟩
      · obtain ⟨h0, h1⟩ := hTk i u l
        obtain ⟨h0', h1'⟩ := hT01 u l
        exact ⟨mul_pos h0 h0', by
          show stackRatio (I.ρ u l) (a i + 1) * T u l < 1
          nlinarith⟩
      · rw [wordProductReal, hw, hkern, K.kern_mul _ _ hT]
  -- the closure point
  set z : ℝ := (r : ℝ) with hzdef
  have hz0 : 0 < z := Rat.cast_pos.mpr hr
  let M : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => ((1 + z) ^ E.e)⁻¹ * K.isoKernel z u v
  have hMrat : ∀ u v, ∃ qv : ℚ, (qv : ℝ) = M u v := by
    intro u v
    refine ⟨((1 + r) ^ E.e)⁻¹ * (if K.F u v then (K.h : ℚ)⁻¹ *
      ∏ l, (if K.φ u l = K.φ v l then 1 else r) else 0), ?_⟩
    simp only [M, CubeChart.isoKernel, hzdef]
    split_ifs <;> simp [Rat.cast_prod, apply_ite (Rat.cast : ℚ → ℝ)]
  have hMalg : ∀ u v, ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = M u v := by
    intro u v
    obtain ⟨qv, hqv⟩ := hMrat u v
    exact ⟨(qv : Qbar), by rw [map_ratCast, ← hqv, Complex.ofReal_ratCast]⟩
  have hMS : RealAdjoinable L M := by
    refine RealAdjoinable.stack Bs (fun k => (eB k).real_adjoinable)
      (fun k => (exactAdjoinable_iff.mp (eB k)).2) (fun u v => K.F u v) ?_ ?_ ?_ ?_ ?_
    · intro i w u v
      obtain ⟨T, -, hT01, hw⟩ := hwords i w
      rw [hw]
      exact kern_ne_zero_iff K hT01 u v
    · intro u v huv
      simp only [M, CubeChart.isoKernel, huv, ↓reduceIte, mul_zero]
    · intro u v huv
      simp only [M, CubeChart.isoKernel, huv, ↓reduceIte]
      refine mul_pos (inv_pos.mpr (pow_pos (by linarith) _))
        (mul_pos (inv_pos.mpr (by exact_mod_cast K.h_pos)) (Finset.prod_pos fun l _ => ?_))
      split_ifs
      · exact one_pos
      · exact hz0
    · exact hMalg
    · have hmem := ha z (by linarith)
      have hC := coefficientMap_mem_polynomialClosure Complex.ofRealHom _ _ hmem
      refine SymPlGH.polynomialClosure_mono ?_ hC
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      obtain ⟨i, w, hiw⟩ := ofFn_pow_mem_words Bs m
      exact ⟨_, ⟨i, w, hiw⟩, by funext p; simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Bs]; convert rfl⟩
  obtain ⟨R, hR, read⟩ := hMS.exists_exact hMalg
  have hE : ExactAdjoinable L M := ⟨R, hR, read⟩
  have h := hE.smul (((1 + r) ^ E.e : ℚ) : Qbar) ((1 + z) ^ E.e) (by rw [map_ratCast]; push_cast; rfl)
  rw [endIso_eq_isoKernel]
  refine exactAdjoinable_of_eq h fun u v => ?_
  simp only [M]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by linarith)), one_mul]

end SymPlGH.Hardness.Ordinary.Chart
