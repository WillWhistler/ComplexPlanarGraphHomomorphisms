module

public import SymPlGH.Hardness.Ordinary.Chart.Secondary
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Distinct rows of a limit of actual approximants (Lemmas 34.2 and 34.6)

Lemmas 34.2 and 34.6: the Schur powers
`A_k` of the diamond `Δ̂(N)` of the selected pump `N`, normalized to diagonal
one, tend to the indicator `1_G` of its twin relation; the binaries
`N A_k N` are actual, nonnegative, positive semidefinite and full-row, and
tend to `N 1_G N` (`limitGram`). If a set `S` of colours has pairwise
distinct rows of the limit with all entries positive on `S × S`, then for
`k` large the rows of `S` lie in one support component of `N A_k N` and are
pairwise not twins, so `|S| ≤ 2^{e_k}`; when `|S| ≥ 2` the approximant is a
pump, and the maximum of the ratio bounds `2^{e_k}` by the ratio `2^e` of `N`
(`card_le_of_limitRows`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
  SymPlGH.FiniteType Filter Topology
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

/-- Series composition of class actual binaries at an even junction is class
actual. -/
theorem ClassActual.mul {X Y : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X)
    (hY : ClassActual P L Y) : ClassActual P L (X * Y) := by
  obtain ⟨T, hT, c, hc, hTX⟩ := hX
  obtain ⟨U, hU, d, hd, hUY⟩ := hY
  refine ⟨T * U, lib_mul hT hU, (L.rowSize : ℂ) * c * d,
    mul_ne_zero (mul_ne_zero (by exact_mod_cast L.rowSize_pos.ne') hc) hd, ?_⟩
  rw [res_mul (by simp) hT.2.2 hU.2.1]
  have e1 : ((L.rowSize : P.field.K) • (res P L T * res P L U)).map P.field.complexEmbedding =
      (L.rowSize : ℂ) • ((res P L T).map P.field.complexEmbedding *
        (res P L U).map P.field.complexEmbedding) := by
    rw [Matrix.map_smul' _ _ _ (fun _ _ => map_mul _ _ _), Matrix.map_mul, map_natCast]
  rw [e1, hTX, hUY, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]

/-- A nonzero real multiple of a class actual binary is class actual. -/
theorem ClassActual.smul {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActual P L X)
    {r : ℝ} (hr : r ≠ 0) : ClassActual P L (r • X) := by
  obtain ⟨T, hT, c, hc, hTX⟩ := hX
  refine ⟨T, hT, c / r, div_ne_zero hc (by exact_mod_cast hr), ?_⟩
  rw [hTX]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

section Generic

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The normalized diamond `Δ̂ = Δ / σ` with diagonal one. -/
def normDiam (H : Matrix C C ℂ) (N : Matrix C C ℝ) : Matrix C C ℝ :=
  (∑ c, ∑ d, N c d)⁻¹ • realDiam H N

/-- The limit `N 1_G N` of the approximants, `1_G` the indicator of
`Δ̂(w, w') = 1`. -/
def limitGram (H : Matrix C C ℂ) (N : Matrix C C ℝ) : Matrix C C ℝ :=
  fun u v => ∑ w, ∑ w', N u w * (if normDiam H N w w' = 1 then 1 else 0) * N w' v

/-- The approximant `N Δ̂^{∘(k+1)} N`. -/
def approxGram (H : Matrix C C ℂ) (N : Matrix C C ℝ) (k : ℕ) : Matrix C C ℝ :=
  N * (Matrix.of fun w w' => normDiam H N w w' ^ (k + 1)) * N

omit [DecidableEq C] in
/-- The approximating Gram matrices converge to the limit Gram matrix. -/
theorem tendsto_approxGram (H : Matrix C C ℂ) (N : Matrix C C ℝ)
    (h01 : ∀ w w', 0 ≤ normDiam H N w w' ∧ normDiam H N w w' ≤ 1) (u v : C) :
    Tendsto (fun k => approxGram H N k u v) atTop (𝓝 (limitGram H N u v)) := by
  have hpow : ∀ w w', Tendsto (fun k : ℕ => normDiam H N w w' ^ (k + 1)) atTop
      (𝓝 (if normDiam H N w w' = 1 then 1 else 0)) := by
    intro w w'
    split_ifs with h1
    · simp only [h1, one_pow]; exact tendsto_const_nhds
    · have hlt : normDiam H N w w' < 1 := lt_of_le_of_ne (h01 w w').2 h1
      exact (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (h01 w w').1 hlt)
  have heq : ∀ k, approxGram H N k u v =
      ∑ w, ∑ w', N u w * normDiam H N w w' ^ (k + 1) * N w' v := by
    intro k
    simp only [approxGram, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [heq]
  unfold limitGram
  refine tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun w' _ => ?_
  exact ((tendsto_const_nhds.mul (hpow w w')).mul tendsto_const_nhds)

end Generic

/-- **(Lemma 34.2) at the selected pump**: a set of colours with pairwise
distinct rows of `N 1_G N`, all entries positive on it, has at most `2^e`
elements, `2^e` the ratio of `N`. -/
theorem card_le_of_limitRows (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) {N : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L N)
    (E : NonnegEndpoint N) (S : Finset (Fin L.order))
    (hpos : ∀ u ∈ S, ∀ v ∈ S, 0 < limitGram L.core N u v)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → limitGram L.core N u ≠ limitGram L.core N v) :
    S.card ≤ 2 ^ E.e := by
  classical
  have hNe : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  obtain ⟨hpump, hfull, hmax⟩ := hN
  have nn := hpump.1.1
  have psd := hpump.1.2.1
  obtain ⟨hD, hDfull⟩ := classActualPump_realDiam nh hpump
  obtain ⟨ED⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hD.2 hD.1.1 hD.1.2.1 hDfull
  set Δ := realDiam L.core N
  have hσ : (∑ c, ∑ d, N c d) = ED.c := by
    rw [← ED.diag ⟨0, L.order_pos⟩]; exact (diam_diag core_unimodular N _).symm
  have σpos : 0 < ED.c := ED.c_pos
  set Dh := normDiam L.core N with hDh
  have hDh_eq : Dh = ED.c⁻¹ • Δ := by rw [hDh, normDiam, hσ]
  have Dh_nn : ∀ w w', 0 ≤ Dh w w' := fun w w' => by
    rw [hDh_eq]; exact mul_nonneg (inv_nonneg.mpr σpos.le) (hD.1.1 w w')
  have Dh_le : ∀ w w', Dh w w' ≤ 1 := fun w w' => by
    rw [hDh_eq, Matrix.smul_apply, smul_eq_mul, inv_mul_le_iff₀ σpos, mul_one]
    exact psd_entry_le hD.1.2.1 σpos.le (fun a => Or.inr (ED.diag a)) w w'
  have Dh_psd : Dh.PosSemidef := by
    rw [hDh_eq]; exact hD.1.2.1.smul (inv_nonneg.mpr σpos.le)
  have Dh_act : ClassActual P L Dh := by
    rw [hDh_eq]; exact ClassActual.smul hD.2 (inv_ne_zero σpos.ne')
  -- the Schur powers
  set A : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ :=
    fun k => Matrix.of fun w w' => Dh w w' ^ (k + 1) with hA
  have A_succ : ∀ k, A (k + 1) = A k ⊙ Dh := fun k => by
    ext w w'; simp [hA, Matrix.hadamard_apply, pow_succ]
  have A_act : ∀ k, ClassActual P L (A k) := by
    intro k
    induction k with
    | zero => convert Dh_act using 1; ext; simp [hA]
    | succ k ih => rw [A_succ]; exact ClassActual.hadamard ih Dh_act
  have A_psd : ∀ k, (A k).PosSemidef := by
    intro k
    induction k with
    | zero => convert Dh_psd using 1; ext; simp [hA]
    | succ k ih => rw [A_succ]; exact ih.hadamard Dh_psd
  have A_nn : ∀ k w w', 0 ≤ A k w w' := fun k w w' => pow_nonneg (Dh_nn w w') _
  set B : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ := fun k => N * A k * N with hB
  have hBapprox : ∀ k, B k = approxGram L.core N k := fun k => rfl
  have B_act : ∀ k, ClassActual P L (B k) := fun k => ClassActual.mul (ClassActual.mul hpump.2 (A_act k)) hpump.2
  have hNT : Nᴴ = N := psd.isHermitian
  have B_psd : ∀ k, (B k).PosSemidef := by
    intro k
    have := (A_psd k).conjTranspose_mul_mul_same N
    rwa [hNT] at this
  have B_nn : ∀ k u v, 0 ≤ B k u v := by
    intro k u v
    simp only [hB, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w' _ => mul_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (nn _ _) (A_nn k _ _)) (nn _ _)
  have N_diag_pos : ∀ u, 0 < N u u := by
    intro u
    refine lt_of_le_of_ne (nn u u) (Ne.symm fun h0 => ?_)
    obtain ⟨b, hb⟩ := hfull u
    exact hb (psd_eq_zero_of_diag psd h0 b)
  have B_full : ∀ k, FullRow (B k) := by
    intro k u
    refine ⟨u, (lt_of_lt_of_le (b := N u u * A k u u * N u u) ?_ ?_).ne'⟩
    · exact mul_pos (mul_pos (N_diag_pos u) (pow_pos (by
        rw [hDh_eq, Matrix.smul_apply, smul_eq_mul, ED.diag, inv_mul_cancel₀ σpos.ne']
        exact one_pos) _)) (N_diag_pos u)
    · simp only [hB, Matrix.mul_apply]
      calc N u u * A k u u * N u u ≤ (∑ w, N u w * A k w u) * N u u := by
            refine mul_le_mul_of_nonneg_right ?_ (nn u u)
            exact Finset.single_le_sum (f := fun w => N u w * A k w u)
              (fun w _ => mul_nonneg (nn _ _) (A_nn k _ _)) (Finset.mem_univ u)
        _ ≤ ∑ w', (∑ w, N u w * A k w w') * N w' u :=
            Finset.single_le_sum (f := fun w' => (∑ w, N u w * A k w w') * N w' u)
              (fun w' _ => mul_nonneg (Finset.sum_nonneg fun w _ =>
                mul_nonneg (nn _ _) (A_nn k _ _)) (nn _ _)) (Finset.mem_univ u)
  -- the limit conditions hold eventually
  have htend : ∀ u v, Tendsto (fun k => B k u v) atTop (𝓝 (limitGram L.core N u v)) :=
    fun u v => tendsto_approxGram L.core N (fun w w' => ⟨Dh_nn w w', Dh_le w w'⟩) u v
  have hwit : ∀ u v, ∃ z, u ∈ S → v ∈ S → u ≠ v →
      limitGram L.core N u z ≠ limitGram L.core N v z := by
    intro u v
    by_cases h : u ∈ S ∧ v ∈ S ∧ u ≠ v
    · obtain ⟨z, hz⟩ := Function.ne_iff.mp (hdist u h.1 v h.2.1 h.2.2)
      exact ⟨z, fun _ _ _ => hz⟩
    · exact ⟨u, fun hu hv huv => absurd ⟨hu, hv, huv⟩ h⟩
  choose z hz using hwit
  have hev : ∀ᶠ k in atTop, ∀ u v, (u ∈ S → v ∈ S → 0 < B k u v) ∧
      (u ∈ S → v ∈ S → u ≠ v → B k u (z u v) ≠ B k v (z u v)) := by
    rw [eventually_all]; intro u
    rw [eventually_all]; intro v
    refine Eventually.and ?_ ?_
    · by_cases h : u ∈ S ∧ v ∈ S
      · exact ((htend u v).eventually (lt_mem_nhds (hpos u h.1 v h.2))).mono
          fun k hk _ _ => hk
      · exact Eventually.of_forall fun k hu hv => absurd ⟨hu, hv⟩ h
    · by_cases h : u ∈ S ∧ v ∈ S ∧ u ≠ v
      · have hd := ((htend u (z u v)).sub (htend v (z u v))).eventually
          (isOpen_ne.mem_nhds (sub_ne_zero.mpr (hz u v h.1 h.2.1 h.2.2)))
        exact hd.mono fun k hk _ _ _ => sub_ne_zero.mp hk
      · exact Eventually.of_forall fun k hu hv huv => absurd ⟨hu, hv, huv⟩ h
  obtain ⟨k, hk⟩ := hev.exists
  obtain ⟨Ek⟩ := nonnegEndpoint_of_classActual I1 hdiag nh (B_act k) (B_nn k) (B_psd k) (B_full k)
  -- the chart of the approximant separates `S`
  have hinj : Set.InjOn Ek.φ S := by
    intro u hu v hv huv
    by_contra hne
    have hsupp : Ek.supp.r u v := (Ek.supp_iff u v).mp ((hk u v).1 hu hv).ne'
    have htw : B k u = B k v := (Ek.twin_iff u v).mpr ⟨hsupp, huv⟩
    exact (hk u v).2 hu hv hne (congrFun htw _)
  have hcard : S.card ≤ 2 ^ Ek.e := by
    have := Finset.card_le_card_of_injOn Ek.φ (fun _ _ => Finset.mem_univ _) hinj
    simpa [Cube, ZMod.card] using this
  by_cases hS : S.card ≤ 1
  · exact hS.trans (Nat.one_le_two_pow)
  · have he : 1 ≤ Ek.e := by
      by_contra h0
      push Not at h0
      have : Ek.e = 0 := by omega
      rw [this] at hcard
      omega
    have hBpump : IsPump (B k) := Ek.isPump (B_nn k) (B_psd k) he
    rcases hmax (B k) ⟨hBpump, B_act k⟩ (B_full k) with h | ⟨h, -⟩
    · rw [Ek.ratio, E.ratio] at h
      have : 2 ^ Ek.e < 2 ^ E.e := by exact_mod_cast h
      omega
    · rw [Ek.ratio, E.ratio] at h
      have : 2 ^ Ek.e = 2 ^ E.e := by exact_mod_cast h
      omega

end SymPlGH.Hardness.Ordinary
