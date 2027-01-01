module

public import SymPlGH.Hardness.Ordinary.Chart.TestGadget
public import SymPlGH.Hardness.Ordinary.Chart.HiddenLaw
public import PlanarHom.Structures

/-!
# The chunk test in the coordinates of the hidden law

Lemma 35.6, with 2.2. On the support block
`(i, p)` the test matrix `Y_k` of `TestGadget` is `h² scale^{4k}` times the
blow-up by `J_h` of `|B B^*|^{∘2}`, `B = T_i^{∘k} ∘ G`, where
`G(x, y) = C_ii((p, x), (p, y))` (the gauge signs cancel). The planar
nonnegative theorem for actual class binaries Theorem 33.4 and Lemma 31.2 makes
the support components of `Y_k` with positive diagonal complete, so the
Gram test of `CubeTest` holds for `G` (`gramTransitive_of_endpoint`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

/-- In the nonnegative class, a positive diagonal entry makes the support
relation at it transitive (Lemma 31.2). -/
theorem nonnegativeClass_trans {C : Type*} {M : Matrix C C ℝ}
    (hM : PlanarHom.Structures.NonnegativeClass M) {a b d : C} (ha : M a a ≠ 0) (hab : M a b ≠ 0)
    (hbd : M b d ≠ 0) : M a d ≠ 0 := by
  obtain ⟨t, block, -, hoff, hblk⟩ := hM
  have h1 : block a = block b := by by_contra h; exact hab (hoff a b h)
  have h2 : block b = block d := by by_contra h; exact hbd (hoff b d h)
  rcases hblk (block a) with ⟨e, hz⟩ | ⟨k, dd, hk, w, ρ, hw, hρ, e, hz⟩ |
      ⟨k, l, dd, hk, hl, w, w', ρ, hw, hw', hρ, e, hz⟩
  · exact absurd (hz ⟨a, rfl⟩ ⟨a, rfl⟩) ha
  · have := hz ⟨a, rfl⟩ ⟨d, (h1.trans h2).symm⟩
    simp only at this
    rw [this]
    exact (mul_pos (mul_pos (hw _) (hw _)) (PlanarHom.Boolean.tensor_pos hρ _ _)).ne'
  · have := hz ⟨a, rfl⟩ ⟨a, rfl⟩
    simp only at this
    apply absurd this
    rw [show PlanarHom.Structures.bipartiteAmplitude w w' (e ⟨a, rfl⟩).1 (e ⟨a, rfl⟩).1 = 0 by
      cases (e ⟨a, rfl⟩).1 <;> rfl, zero_mul]
    exact ha

variable {e : ℕ}

/-- `[x_c ≠ z_c]`-powers of an Ising product give the test weight. -/
theorem ising_pow_mul (ρ : Fin e → ℝ) (k : ℕ) (x x' z : Cube e) :
    ((∏ c, if x c = z c then (1 : ℝ) else ρ c : ℝ) : ℂ) ^ k *
      ((∏ c, if x' c = z c then (1 : ℝ) else ρ c : ℝ) : ℂ) ^ k = testWeight ρ k x x' z := by
  simp only [Complex.ofReal_prod]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  unfold testWeight
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [mul_add, pow_add]
  have h : ∀ a : ZMod 2, ((if a = z c then (1 : ℝ) else ρ c : ℝ) : ℂ) ^ k =
      (ρ c : ℂ) ^ (k * nd a (z c)) := by
    intro a
    by_cases ha : a = z c
    · simp [ha, nd]
    · simp [ha, nd]
  rw [h, h]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- Every gauge sign squares to one. -/
theorem gauge_mul_self (u : Fin L.order) : H.gauge u * H.gauge u = 1 := by
  rcases H.gauge_sign u with h | h <;> rw [h] <;> norm_num

/-- Every gauge sign is real. -/
theorem star_gauge (u : Fin L.order) : star (H.gauge u) = H.gauge u := by
  rcases H.gauge_sign u with h | h <;> rw [h] <;> simp

/-- The core read through the hidden law. -/
theorem core_eq (u v : Fin L.order) : L.core u v = H.gauge u * H.gauge v *
    (H.C (H.label u).1 (H.label v).1 ((H.label u).2.1, (H.label u).2.2.1)
      ((H.label v).2.1, (H.label v).2.2.1) *
      H.U (H.label u).1 (H.label u).2.2.2 (H.label v).1 *
        H.U (H.label v).1 (H.label v).2.2.2 (H.label u).1) := by
  rw [← H.hidden]
  linear_combination (-(L.core u v) * (H.gauge v * H.gauge v)) * H.gauge_mul_self u -
    L.core u v * H.gauge_mul_self v

/-- The middle matrix of the residual label `p` on the diagonal block `i`. -/
def blockG (i : Fin H.h) (p : Fin H.s) : Matrix (Cube H.e) (Cube H.e) ℂ :=
  fun x y => H.C i i (p, x) (p, y)

/-- **The test matrix on a support block** (Lemma 35.6). -/
theorem gramEntry_block (i : Fin H.h) (p : Fin H.s) (a : Fin H.h) (x x' : Cube H.e) (n : ℕ) :
    gramEntry L X (n + 1) (H.label.symm (i, p, x, a)) (H.label.symm (i, p, x', a)) =
      (H.h : ℂ) * (H.scale : ℂ) ^ (2 * (n + 1)) * H.gauge (H.label.symm (i, p, x, a)) *
        H.gauge (H.label.symm (i, p, x', a)) * testGram (H.ρ i) (n + 1) (H.blockG i p) x x' := by
  set u := H.label.symm (i, p, x, a)
  set v := H.label.symm (i, p, x', a)
  have hlu : H.label u = (i, p, x, a) := Equiv.apply_symm_apply _ _
  have hlv : H.label v = (i, p, x', a) := Equiv.apply_symm_apply _ _
  have hX : ∀ (y : Cube H.e) (w : Fin L.order), H.label w = (i, p, y, a) ∨ True →
      (X (H.label.symm (i, p, y, a)) w : ℂ) =
        if i = (H.label w).1 ∧ p = (H.label w).2.1 then (H.scale : ℂ) *
          ((∏ c, if y c = (H.label w).2.2.1 c then (1 : ℝ) else H.ρ i c : ℝ) : ℂ) else 0 := by
    intro y w _
    rw [H.pump_form]
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> push_cast <;> ring
  have hXu : ∀ w, (X u w : ℂ) = if i = (H.label w).1 ∧ p = (H.label w).2.1 then (H.scale : ℂ) *
      ((∏ c, if x c = (H.label w).2.2.1 c then (1 : ℝ) else H.ρ i c : ℝ) : ℂ) else 0 :=
    fun w => hX x w (Or.inr trivial)
  have hXv : ∀ w, (X v w : ℂ) = if i = (H.label w).1 ∧ p = (H.label w).2.1 then (H.scale : ℂ) *
      ((∏ c, if x' c = (H.label w).2.2.1 c then (1 : ℝ) else H.ρ i c : ℝ) : ℂ) else 0 :=
    fun w => hX x' w (Or.inr trivial)
  unfold gramEntry testGram
  rw [← Equiv.sum_comp H.label.symm]
  simp only [Fintype.sum_prod_type, hXu, hXv, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single p]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    set K := (H.scale : ℂ) ^ (2 * (n + 1)) * H.gauge u * H.gauge v *
      (testWeight (H.ρ i) (n + 1) x x' z * (H.blockG i p x z * star (H.blockG i p x' z)))
    calc _ = ∑ b : Fin H.h, K := Finset.sum_congr rfl fun b _ => by
          rw [H.core_eq u, H.core_eq v]
          simp only [hlu, hlv, Equiv.apply_symm_apply, H.U_one, star_mul', H.star_gauge,
            star_one, and_self, ite_true]
          simp only [K]
          rw [← ising_pow_mul]
          have hw := H.gauge_mul_self (H.label.symm (i, p, z, b))
          simp only [blockG]
          linear_combination ((H.scale : ℂ) ^ (2 * (n + 1)) * H.gauge u * H.gauge v *
            (((∏ c, if x c = z c then (1 : ℝ) else H.ρ i c : ℝ) : ℂ) ^ (n + 1) *
              ((∏ c, if x' c = z c then (1 : ℝ) else H.ρ i c : ℝ) : ℂ) ^ (n + 1)) *
            (H.C i i (p, x) (p, z) * star (H.C i i (p, x') (p, z)))) * hw
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [K]; ring
  · intro r _ hr
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm hr]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm hj]
  · simp

/-- Every diagonal entry of the test Gram matrix is nonzero. -/
theorem testGram_self_ne (i : Fin H.h) (p : Fin H.s) (k : ℕ) (x : Cube H.e) :
    testGram (H.ρ i) k (H.blockG i p) x x ≠ 0 := by
  have hw : ∀ z, testWeight (H.ρ i) k x x z =
      ((∏ c, H.ρ i c ^ (k * (nd (x c) (z c) + nd (x c) (z c))) : ℝ) : ℂ) := by
    intro z; unfold testWeight; push_cast; rfl
  have hu : ∀ z, H.blockG i p x z * star (H.blockG i p x z) = 1 := fun z => by
    rw [_root_.mul_comm]; exact H.C_unimodular _ _ _ _
  unfold testGram
  simp only [hw, hu, _root_.mul_one]
  rw [← Complex.ofReal_sum]
  have : 0 < ∑ z : Cube H.e, ∏ c, H.ρ i c ^ (k * (nd (x c) (z c) + nd (x c) (z c))) :=
    Finset.sum_pos (fun z _ => Finset.prod_pos fun c _ => pow_pos (H.ρ_pos i c) _)
      Finset.univ_nonempty
  exact_mod_cast this.ne'

/-- **The chunk test** (Lemma 35.6 with 2.2): under the planar nonnegative
theorem for actual class binaries, every diagonal middle block passes the Gram
test of `CubeTest`. -/
theorem gramTransitive_blockG
    (hX : ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom)
    (hI1 : ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, (∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • Y.map Complex.ofRealHom) →
        (∀ i j, 0 ≤ Y i j) → (∀ i j, Y i j = Y j i) →
          PlanarHom.Structures.NonnegativeClass Y)
    (i : Fin H.h) (p : Fin H.s) : GramTransitive (H.ρ i) (H.blockG i p) := by
  intro k hk x y z hxy hyz
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨T, hT, c, hc, hTX⟩ := hX
  have hY := hI1 (gramSquare L X (n + 1)) ⟨gramGadget P L T n, gramGadget_mem hT n,
    (L.rowSize : ℂ) ^ 2 * c ^ (4 * (n + 1)) * L.scale ^ (4 * L.period), by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ hc))
        (pow_ne_zero _ L.scale_ne_zero)
      exact_mod_cast L.rowSize_pos.ne', by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
      exact gramGadget_image hT hTX n a b⟩ (fun a b => Complex.normSq_nonneg _)
    (fun a b => by
      simp only [gramSquare]
      rw [gramEntry_swap L X (n + 1) b a, Complex.star_def, Complex.normSq_conj])
  set a0 : Fin H.h := ⟨0, by have := H.two_le_h; omega⟩
  have hiff : ∀ x y, gramSquare L X (n + 1) (H.label.symm (i, p, x, a0))
      (H.label.symm (i, p, y, a0)) ≠ 0 ↔ testGram (H.ρ i) (n + 1) (H.blockG i p) x y ≠ 0 := by
    intro x y
    simp only [gramSquare, H.gramEntry_block, ne_eq, map_eq_zero]
    have hh : (H.h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < H.h by have := H.two_le_h; omega).ne'
    have hs : (H.scale : ℂ) ≠ 0 := by exact_mod_cast H.scale_pos.ne'
    have hg : ∀ w, H.gauge w ≠ 0 := fun w => by
      intro h0; have := H.gauge_mul_self w; rw [h0, zero_mul] at this; exact zero_ne_one this
    constructor
    · intro h h0; exact h (by rw [h0, mul_zero])
    · intro h h0
      exact h ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hh
        (pow_ne_zero _ hs)) (hg _)) (hg _)))
  rw [← hiff] at hxy hyz ⊢
  exact nonnegativeClass_trans hY ((hiff x x).mpr (H.testGram_self_ne i p _ x)) hxy hyz

end HiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
