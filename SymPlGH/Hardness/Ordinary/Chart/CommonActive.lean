module

public import SymPlGH.Hardness.Ordinary.Chart.LimitRows
public import SymPlGH.Hardness.Ordinary.Chart.FactorChart

/-!
# The common active matrix (Lemma 34.6)

See Lemma 34.6. In the label of the factor
form, the selected pump is `scale · isingEntry (ρ'_{ip})` on each support
component `(i, p)`, and the twins of its diamond are the pairs with one outer
label and one active label (`D(F) = G`). The limit `N 1_G N` of the actual
approximants `N A_k N` is the Gram matrix of the vectors
`r_u(i', z) = Σ_{w ∈ (i', z)} N(u, w) = [i' = i] h · scale · T_{ip}(x, z)`
(`limitGram_eq_gram`, `gramVec_apply`), so its rows are distinct exactly when
these vectors are. On an outer fibre all entries of the limit are positive,
and the `2^e` rows of one `T_{i,p₀}` are distinct (the diagonal entry `1`
exceeds the others). By Lemma 34.2 (`card_le_of_limitRows`) a fibre has at most
`2^e` distinct rows, so every row of `T_{i,p}` is a row `y` of `T_{i,p₀}`;
reading it at the column `x` gives `T_{i,p₀}(y, x) = 1`, so `y = x`. Hence
`T_{i,p} = T_{i,p₀}`: no permutation and no polar decomposition is needed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

/-! ### The Ising entry -/

/-- For positive parameters, every Ising entry is positive. -/
theorem isingEntry_pos {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ c, 0 < ρ c) (x y : Cube e) :
    0 < isingEntry ρ x y :=
  Finset.prod_pos fun c _ => by split_ifs <;> [exact one_pos; exact hρ c]

/-- The Ising matrix has unit diagonal. -/
theorem isingEntry_self {e : ℕ} (ρ : Fin e → ℝ) (x : Cube e) : isingEntry ρ x x = 1 := by
  simp [isingEntry]

/-- For parameters in `(0, 1)`, every off-diagonal Ising entry is less than one. -/
theorem isingEntry_lt_one {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ c, 0 < ρ c) (hρ1 : ∀ c, ρ c < 1)
    {x y : Cube e} (hxy : x ≠ y) : isingEntry ρ x y < 1 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hxy
  unfold isingEntry
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), ite_eq_right hc]
  have hle : ∏ d ∈ Finset.univ.erase c, (if x d = y d then 1 else ρ d) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun d _ => ?_) (fun d _ => ?_)
    · split_ifs
      · exact zero_le_one
      · exact (hρ d).le
    · split_ifs
      · exact le_rfl
      · exact (hρ1 d).le
  calc ρ c * ∏ d ∈ Finset.univ.erase c, (if x d = y d then 1 else ρ d) ≤ ρ c * 1 :=
        mul_le_mul_of_nonneg_left hle (hρ c).le
    _ < 1 := by rw [mul_one]; exact hρ1 c

/-- For parameters in `(0, 1)`, an Ising entry equals one exactly on the diagonal. -/
theorem isingEntry_eq_one_iff {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ c, 0 < ρ c)
    (hρ1 : ∀ c, ρ c < 1) (x y : Cube e) : isingEntry ρ x y = 1 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact (isingEntry_lt_one hρ hρ1 hne).ne h
  · rintro rfl; exact isingEntry_self ρ x

/-! ### Gram form of the limit -/

section Gram

variable {C Γ : Type} [Fintype C] [Fintype Γ] [DecidableEq Γ]

/-- `Σ_{w, w'} f(w) [κ w = κ w'] g(w') = Σ_γ (Σ_{κ w = γ} f w)(Σ_{κ w' = γ} g w')`. -/
theorem sum_sum_fibre (κ : C → Γ) (f g : C → ℝ) :
    ∑ w, ∑ w', f w * (if κ w = κ w' then 1 else 0) * g w' =
      ∑ γ, (∑ w, if κ w = γ then f w else 0) * (∑ w', if κ w' = γ then g w' else 0) := by
  symm
  calc ∑ γ, (∑ w, if κ w = γ then f w else 0) * (∑ w', if κ w' = γ then g w' else 0)
      = ∑ γ, ∑ w, ∑ w', (if κ w = γ then f w else 0) * (if κ w' = γ then g w' else 0) := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ w, ∑ w', ∑ γ, (if κ w = γ then f w else 0) * (if κ w' = γ then g w' else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_eq_single (κ w) (fun γ _ hγ => by simp [Ne.symm hγ]) (by simp)]
        by_cases h : κ w = κ w'
        · simp [h]
        · simp [h, Ne.symm h]

omit [Fintype C] [DecidableEq Γ] in
/-- Equal rows of a Gram matrix come from equal vectors. -/
theorem gramVec_eq_of_rows_eq (r : C → Γ → ℝ) {u v : C}
    (h : (fun z => ∑ γ, r u γ * r z γ) = fun z => ∑ γ, r v γ * r z γ) : r u = r v := by
  have hu := congrFun h u
  have hv := congrFun h v
  have hsq : ∑ γ, (r u γ - r v γ) ^ 2 = 0 := by
    have : ∑ γ, (r u γ - r v γ) ^ 2 =
        (∑ γ, r u γ * r u γ - ∑ γ, r v γ * r u γ) - (∑ γ, r u γ * r v γ - ∑ γ, r v γ * r v γ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      ring
    rw [this, hu, hv]; ring
  funext γ
  have := (Finset.sum_eq_zero_iff_of_nonneg fun γ _ => sq_nonneg (r u γ - r v γ)).mp hsq γ
    (Finset.mem_univ γ)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

end Gram

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace FactorForm

variable (F : FactorForm P L X)

/-- The outer and active labels of a colour: its class of `D(F)`. -/
def outerActive (w : Fin L.order) : Fin F.h × Cube F.e := ((F.label w).1, (F.label w).2.2.1)

/-- The vectors of the Gram form of `N 1_G N`. -/
def gramVec (u : Fin L.order) (γ : Fin F.h × Cube F.e) : ℝ :=
  ∑ w, if F.outerActive w = γ then X u w else 0

/-- The common active matrix is `scale` times an Ising entry on each support component and zero
    across components. -/
theorem entry (u v : Fin L.order) : X u v =
    if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
      F.scale * isingEntry (F.ρ' (F.label u).1 (F.label u).2.1) (F.label u).2.2.1 (F.label v).2.2.1
    else 0 := by
  split_ifs with h
  · exact F.block_form u v h.1 h.2
  · by_contra h0; exact h ((F.supp_iff u v).mp h0)

/-- The Gram vector of a colour is `h · scale` times its Ising row on its outer class and zero
    elsewhere. -/
theorem gramVec_apply (u : Fin L.order) (i' : Fin F.h) (z : Cube F.e) :
    F.gramVec u (i', z) = if (F.label u).1 = i' then
      (F.h : ℝ) * (F.scale * isingEntry (F.ρ' (F.label u).1 (F.label u).2.1) (F.label u).2.2.1 z)
    else 0 := by
  classical
  unfold gramVec outerActive
  rw [← Fintype.sum_equiv F.label.symm (fun y => if ((F.label (F.label.symm y)).1,
      (F.label (F.label.symm y)).2.2.1) = (i', z) then X u (F.label.symm y) else 0) _
      (fun y => rfl)]
  simp only [Equiv.apply_symm_apply, F.entry, Equiv.apply_symm_apply, Fintype.sum_prod_type,
    Prod.mk.injEq]
  set i := (F.label u).1
  set p := (F.label u).2.1
  set x := (F.label u).2.2.1
  by_cases hi : i = i'
  · rw [ite_eq_left hi]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single z]
        · simp [hi]
        · intro z' _ hz; simp [hz]
        · simp
      · intro p' _ hp; simp [hi]; exact fun h => absurd h.symm hp
      · simp
    · intro i'' _ hi''; simp [hi'']
    · simp
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun i'' _ => Finset.sum_eq_zero fun p' _ =>
      Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun a' _ => ?_
    by_cases h1 : i'' = i'
    · subst h1; simp; exact fun _ h => absurd h hi
    · simp [h1]

/-- Every Gram vector entry is nonnegative. -/
theorem gramVec_nonneg (u : Fin L.order) (γ : Fin F.h × Cube F.e) : 0 ≤ F.gramVec u γ := by
  obtain ⟨i', z⟩ := γ
  rw [gramVec_apply]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg F.scale_pos.le
      (isingEntry_pos (F.ρ'_pos _ _) _ _).le)
  · exact le_rfl

end FactorForm

/-- **(Lemma 34.6)**: the block of the selected pump on a support component
`(i, p)` depends only on `(i, x, y)`. The twins of the diamond are the pairs
with one outer and one active label (`FactorForm.diam_twin`, `D(F) = G`). -/
theorem commonActiveMatrix_of (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hN : IsExtremalPump P L X) (F : FactorForm P L X) :
    CommonActiveMatrix X F.label := by
  classical
  have nn := hN.1.1.1
  have psd := hN.1.1.2.1
  obtain ⟨E⟩ := nonnegEndpoint_of_classActual I1 hdiag nh hN.1.2 nn psd hN.2.1
  have hh : 0 < F.h := by have := F.two_le_h; omega
  set a0 : Fin F.h := ⟨0, hh⟩
  set pt : Fin F.h → Fin F.s → Cube F.e → Fin L.order := fun i p x => F.label.symm (i, p, x, a0)
  have lab_pt : ∀ i p x, F.label (pt i p x) = (i, p, x, a0) := fun i p x => by simp [pt]
  -- the ratio of the pump: `E.e = F.e`
  have hcount2 : ∀ u, Nat.card {v // X u v ≠ 0} = 2 ^ F.e * F.h := by
    intro u
    have e1 : {v // X u v ≠ 0} ≃ Cube F.e × Fin F.h :=
      { toFun := fun v => ((F.label v).2.2.1, (F.label v).2.2.2)
        invFun := fun y => ⟨F.label.symm ((F.label u).1, (F.label u).2.1, y.1, y.2), by
          rw [F.supp_iff]; simp⟩
        left_inv := fun v => by
          obtain ⟨h1, h2⟩ := (F.supp_iff u v).mp v.2
          ext; simp [h1, h2]
        right_inv := fun y => by simp }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    simp [Cube, ZMod.card]
  have hcount1 : ∀ u, Nat.card {v // X u = X v} = F.h := by
    intro u
    have e1 : {v // X u = X v} ≃ Fin F.h :=
      { toFun := fun v => (F.label v).2.2.2
        invFun := fun a => ⟨F.label.symm ((F.label u).1, (F.label u).2.1, (F.label u).2.2.1, a), by
          rw [F.twin_iff]; simp⟩
        left_inv := fun v => by
          obtain ⟨h1, h2, h3⟩ := (F.twin_iff u v).mp v.2
          ext; simp [h1, h2, h3]
        right_inv := fun a => by simp }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_fin]
  have u0 : Fin L.order := ⟨0, L.order_pos⟩
  have he : E.e = F.e := by
    have h1 := E.supp_width u0
    have h2 := E.twin_width u0
    rw [hcount2] at h1
    rw [hcount1] at h2
    rw [← h2] at h1
    exact (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hh (by
      rw [h1]; ring))).symm
  -- the indicator of the limit
  have hσ : ∀ w, realDiam L.core X w w = ∑ c, ∑ d, X c d := fun w => diam_diag core_unimodular X w
  have Δpsd := diam_posSemidef (H := L.core) nn
  have hind : ∀ w w', normDiam L.core X w w' = 1 ↔ F.outerActive w = F.outerActive w' := by
    intro w w'
    have hσpos : 0 < ∑ c, ∑ d, X c d := by
      rw [← hσ w]
      exact lt_of_le_of_ne (diam_nonneg psd w w) (Ne.symm fun h0 => by
        obtain ⟨b, hb⟩ := classActualPump_realDiam nh hN.1 |>.2 w
        exact hb (psd_eq_zero_of_diag Δpsd h0 b))
    rw [normDiam, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hσpos.ne', eq_comm,
      ← sameRow_iff_entry_eq Δpsd hσ, F.diam_twin]
    simp only [FactorForm.outerActive, Prod.mk.injEq]
  have hlim : ∀ u v, limitGram L.core X u v = ∑ γ, F.gramVec u γ * F.gramVec v γ := by
    intro u v
    unfold limitGram
    simp_rw [hind]
    rw [sum_sum_fibre F.outerActive (X u) (fun w' => X w' v)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← psd_symm psd]
  -- the key: every row of `T_{ip}` is the row of `T_{ip₀}` at the same label
  have key : ∀ i p p₀ x, F.gramVec (pt i p x) = F.gramVec (pt i p₀ x) := by
    intro i p p₀ x
    have hK : (F.h : ℝ) * F.scale ≠ 0 := mul_ne_zero (by exact_mod_cast hh.ne') F.scale_pos.ne'
    have hval : ∀ p y i' z, F.gramVec (pt i p y) (i', z) =
        if i = i' then (F.h : ℝ) * (F.scale * isingEntry (F.ρ' i p) y z) else 0 := by
      intro p y i' z; rw [F.gramVec_apply, lab_pt]
    -- some row of `T_{i p₀}` equals the row `x` of `T_{ip}`
    have hex : ∃ y, F.gramVec (pt i p x) = F.gramVec (pt i p₀ y) := by
      by_contra hall
      push Not at hall
      let S : Finset (Fin L.order) :=
        insert (pt i p x) (Finset.univ.image fun y => pt i p₀ y)
      have hptinj : Function.Injective fun y => pt i p₀ y := by
        intro y y' hyy
        have := congrArg (fun w => (F.label w).2.2.1) hyy
        simpa [lab_pt] using this
      have hnot : pt i p x ∉ Finset.univ.image fun y => pt i p₀ y := by
        intro hm
        obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hm
        exact hall y (by rw [hy])
      have hScard : S.card = 2 ^ F.e + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hptinj]
        simp [Cube, ZMod.card]
      have hS : ∀ u ∈ S, (F.label u).1 = i := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [lab_pt]
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hu; rw [lab_pt]
      have hpos : ∀ u ∈ S, ∀ v ∈ S, 0 < limitGram L.core X u v := by
        intro u hu v hv
        rw [hlim]
        have g0 : ∀ w ∈ S, 0 < F.gramVec w (i, 0) := by
          intro w hw
          rw [F.gramVec_apply, ite_eq_left (hS w hw)]
          exact mul_pos (by exact_mod_cast hh) (mul_pos F.scale_pos
            (isingEntry_pos (F.ρ'_pos _ _) _ _))
        exact lt_of_lt_of_le (mul_pos (g0 u hu) (g0 v hv))
          (Finset.single_le_sum (f := fun γ => F.gramVec u γ * F.gramVec v γ)
            (fun γ _ => mul_nonneg (F.gramVec_nonneg u γ) (F.gramVec_nonneg v γ))
            (Finset.mem_univ (i, 0)))
      have hdistVec : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.gramVec u ≠ F.gramVec v := by
        have himg : ∀ y y', y ≠ y' → F.gramVec (pt i p₀ y) ≠ F.gramVec (pt i p₀ y') := by
          intro y y' hyy h
          have := congrFun h (i, y)
          rw [hval, hval, ite_eq_left rfl, ite_eq_left rfl, isingEntry_self] at this
          have h1 : isingEntry (F.ρ' i p₀) y' y = 1 := by
            have := mul_left_cancel₀ hK (by linarith [this] : (F.h : ℝ) * F.scale * 1 =
              (F.h : ℝ) * F.scale * isingEntry (F.ρ' i p₀) y' y)
            exact this.symm
          exact hyy ((isingEntry_eq_one_iff (F.ρ'_pos _ _) (F.ρ'_lt_one _ _) _ _).mp h1).symm
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact absurd rfl huv
          · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hv'; exact hall y
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hu'
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact fun h => hall y h.symm
          · obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hv'
            exact himg y y' fun h => huv (by rw [h])
      have hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → limitGram L.core X u ≠ limitGram L.core X v := by
        intro u hu v hv huv hrow
        apply hdistVec u hu v hv huv
        apply gramVec_eq_of_rows_eq F.gramVec
        funext z
        have := congrFun hrow z
        rw [hlim, hlim] at this
        exact this
      have := card_le_of_limitRows I1 hdiag nh hN E S hpos hdist
      rw [hScard, he] at this
      omega
    obtain ⟨y, hy⟩ := hex
    have hyx : y = x := by
      have := congrFun hy (i, x)
      rw [hval, hval, ite_eq_left rfl, ite_eq_left rfl, isingEntry_self] at this
      have h1 : isingEntry (F.ρ' i p₀) y x = 1 := by
        have := mul_left_cancel₀ hK (by linarith [this] : (F.h : ℝ) * F.scale * 1 =
          (F.h : ℝ) * F.scale * isingEntry (F.ρ' i p₀) y x)
        exact this.symm
      exact (isingEntry_eq_one_iff (F.ρ'_pos _ _) (F.ρ'_lt_one _ _) _ _).mp h1
    rw [hy, hyx]
  have hising : ∀ i p p₀ x z, isingEntry (F.ρ' i p) x z = isingEntry (F.ρ' i p₀) x z := by
    intro i p p₀ x z
    have := congrFun (key i p p₀ x) (i, z)
    rw [F.gramVec_apply, F.gramVec_apply, lab_pt, lab_pt, ite_eq_left rfl, ite_eq_left rfl] at this
    have hK : (F.h : ℝ) * F.scale ≠ 0 := mul_ne_zero (by exact_mod_cast hh.ne') F.scale_pos.ne'
    have := mul_left_cancel₀ hK (by linarith [this] : (F.h : ℝ) * F.scale *
      isingEntry (F.ρ' i p) x z = (F.h : ℝ) * F.scale * isingEntry (F.ρ' i p₀) x z)
    exact this
  intro u v u' v' h1 h2 h3 h4 h4' h5 h6
  rw [F.block_form u v h4 h2, F.block_form u' v' h4' h3, ← h5, ← h6, ← h1,
    hising _ (F.label u).2.1 (F.label u').2.1]

end SymPlGH.Hardness.Ordinary.Chart
