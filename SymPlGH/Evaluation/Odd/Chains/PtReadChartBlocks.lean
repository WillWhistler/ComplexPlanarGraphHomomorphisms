module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR

@[expose] public section

attribute [local simp] Function.swap

/-!
# A chart cut by the position at its right end is block-diagonal for the passage of the point (Lemma 15.17)

Lemma 15.17 (the right leg is the chart moved past `Wᵛ` to the copied point pair, the blocks
`B_s` of the passage of the point past `Wᵛ`), (Lemma 15.16).

* `eq_of_sum_mul_eq_one`: two complete families of orthogonal projections `P_s`, `Q_s` with `Σ_s P_s Q_s = 1` agree.
* `PtRead.rd_col_fix_of_whiskerLeft`: if `χ (W ◁ e) = χ`, the columns of `χ` at `t₀` are fixed by
  `Σ_s A_s ⊗ e_s`, `A_s` the cut of the passage of `t₀` past `W` to `s` and `e_s` the reading of `e` at `s`.
* `PtRead.rd_cap_fix_of_whiskerLeft`: the same for a map `c` out of `W Wᵛ` with `(W ◁ e) c = c g`.
* `PtRead.chartAt_block_diag`: for `e` the position acting at the right end of `Wᵛ` (read at `s` as the block
  `B_s = P^{Wᵛ}_(t₀ s)`) and a cap `c : W Wᵛ → U` reading as the coordinate pairing at `t₀`, the cap identity
  `Σ_s A_sᵀ B_s = 1` forces `A_sᵀ = B_s`, so every chart column `X_a` with `χ (W ◁ e) = χ` is block-diagonal:
  `Σ_s B_s X_a B_s = X_a`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition

section Projections

variable {n S : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S]

/-- For orthogonal idempotents `P` with `∑ P r Q r = 1`, each `P s Q s = P s`. -/
theorem mul_eq_left_of_sum_mul_eq_one (P Q : S → Matrix n n ℂ)
    (hPP : ∀ s r, P s * P r = if s = r then P s else 0) (h : ∑ r, P r * Q r = 1) (s : S) :
    P s * Q s = P s := by
  have e : ∑ r, P s * P r * Q r = P s * Q s := by
    simp only [hPP, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc P s * Q s = ∑ r, P s * P r * Q r := e.symm
    _ = P s * ∑ r, P r * Q r := by rw [Finset.mul_sum]; simp only [Matrix.mul_assoc]
    _ = P s := by rw [h, Matrix.mul_one]

/-- **Two complete families of orthogonal projections with `Σ_s P_s Q_s = 1` agree.** -/
theorem eq_of_sum_mul_eq_one (P Q : S → Matrix n n ℂ) (hP : ∀ s, (P s)ᴴ = P s) (hQ : ∀ s, (Q s)ᴴ = Q s)
    (hPP : ∀ s r, P s * P r = if s = r then P s else 0) (hQQ : ∀ s r, Q s * Q r = if s = r then Q s else 0)
    (h : ∑ s, P s * Q s = 1) (s : S) : P s = Q s := by
  have h' : ∑ r, Q r * P r = 1 := by
    have e := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, hP, hQ, Matrix.conjTranspose_one] at e
    exact e
  have h1 := mul_eq_left_of_sum_mul_eq_one P Q hPP h s
  have h2 := mul_eq_left_of_sum_mul_eq_one Q P hQQ h' s
  calc P s = (P s)ᴴ := (hP s).symm
    _ = (P s * Q s)ᴴ := by rw [h1]
    _ = Q s * P s := by rw [Matrix.conjTranspose_mul, hP, hQ]
    _ = Q s := h2

end Projections

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **The columns at `t₀` of a map fixed by `W ◁ e` on its output are fixed by the cuts of `W` and the readings of
`e`**: `χ(t₀, (x, y) | t₀, a) = Σ_s Σ_(x', y') A_s(x, x') e_s(y, y') χ(t₀, (x', y') | t₀, a)`. -/
theorem rd_col_fix_of_whiskerLeft {H W Wv : C} (hW : K.wire W) {χ : H ⟶ W ⊗ Wv} {e : Wv ⟶ Wv}
    (hχ : K.act χ) (he : K.act e) (hfix : χ ≫ (W ◁ e) = χ) (t₀ : K.Pt) (a : K.ι H) (x : K.ι W) (y : K.ι Wv) :
    K.rd χ (t₀, K.pt W Wv x y) (t₀, a) = ∑ s, ∑ x', ∑ y', K.passCut W s t₀ x x' * K.rd e (s, y) (s, y') *
      K.rd χ (t₀, K.pt W Wv x' y') (t₀, a) := by
  have h := congrFun (congrFun (congrArg K.rd hfix) (t₀, K.pt W Wv x y)) (t₀, a)
  rw [K.rd_comp hχ (K.act_whiskerLeft hW he), Matrix.mul_apply, K.sum_pair,
    Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun w _ => by
      rw [K.rd_diag hχ (t, w) (t₀, a) ht, mul_zero]) (by simp), K.sum_tens W Wv] at h
  rw [← h]
  have hw : ∀ x' y', K.rd (W ◁ e) (t₀, K.pt W Wv x y) (t₀, K.pt W Wv x' y') =
      ∑ s, K.passCut W s t₀ x x' * K.rd e (s, y) (s, y') := by
    intro x' y'
    rw [K.rd_whiskerLeft hW he]
    simp only [K.tens_pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun z _ => Finset.sum_eq_single s (fun s' _ hs => by
      rw [K.rd_diag he (s, y) (s', y') (Ne.symm hs), mul_zero, zero_mul]) (by simp)]
    simp only [passCut, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [hw, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun x' _ => Finset.sum_comm).trans Finset.sum_comm

/-- **The rows at `t₀` of a map out of `W Wᵛ` with `(W ◁ e) c = c g`**, `g` read as the identity at `(t₀, o)`, are
fixed by the cuts of `W` and the readings of `e`. -/
theorem rd_cap_fix_of_whiskerLeft {W Wv U : C} (hW : K.wire W) {c : W ⊗ Wv ⟶ U} {e : Wv ⟶ Wv} {g : U ⟶ U}
    (hc : K.act c) (he : K.act e) (hg : K.act g) (hfix : (W ◁ e) ≫ c = c ≫ g) (t₀ : K.Pt) (o : K.ι U)
    (hgo : ∀ o', K.rd g (t₀, o) (t₀, o') = if o' = o then 1 else 0) (x : K.ι W) (y : K.ι Wv) :
    K.rd c (t₀, o) (t₀, K.pt W Wv x y) = ∑ s, ∑ x', ∑ y', K.rd c (t₀, o) (t₀, K.pt W Wv x' y') *
      K.passCut W s t₀ x' x * K.rd e (s, y') (s, y) := by
  have h := congrFun (congrFun (congrArg K.rd hfix) (t₀, o)) (t₀, K.pt W Wv x y)
  rw [K.rd_comp (K.act_whiskerLeft hW he) hc, K.rd_comp hc hg, Matrix.mul_apply, Matrix.mul_apply, K.sum_pair,
    K.sum_pair, Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun w _ => by
      rw [K.rd_diag hc (t₀, o) (t, w) (Ne.symm ht), zero_mul]) (by simp),
    Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun w _ => by
      rw [K.rd_diag hg (t₀, o) (t, w) (Ne.symm ht), zero_mul]) (by simp), K.sum_tens W Wv] at h
  simp only [hgo, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]
  have hw : ∀ x' y', K.rd (W ◁ e) (t₀, K.pt W Wv x' y') (t₀, K.pt W Wv x y) =
      ∑ s, K.passCut W s t₀ x' x * K.rd e (s, y') (s, y) := by
    intro x' y'
    rw [K.rd_whiskerLeft hW he]
    simp only [K.tens_pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun z _ => Finset.sum_eq_single s (fun s' _ hs => by
      rw [K.rd_diag he (s, y') (s', y) (Ne.symm hs), mul_zero, zero_mul]) (by simp)]
    simp only [passCut, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [hw, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x' _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring

/-- **A chart cut by the position at the right end of `Wᵛ` is block-diagonal for the passage of the point past
`Wᵛ`** (Lemma 15.17): with `e` read at every point `s` as the block `B_s = P^{Wᵛ}_(t₀ s)` and a cap `c : W Wᵛ → U` with
`(W ◁ e) c = c g` reading at `t₀` as the coordinate pairing along `σ`, every column of a chart `χ` with
`χ (W ◁ e) = χ` satisfies `Σ_s B_s X_a B_s = X_a`. -/
theorem chartAt_block_diag {H W Wv U : C} (hW : K.wire W) {χ : H ⟶ W ⊗ Wv} {e : Wv ⟶ Wv} {c : W ⊗ Wv ⟶ U}
    {g : U ⟶ U} (hχ : K.act χ) (he : K.act e) (hc : K.act c) (hg : K.act g) (hfixχ : χ ≫ (W ◁ e) = χ)
    (hfixc : (W ◁ e) ≫ c = c ≫ g) (t₀ : K.Pt) (o : K.ι U)
    (hgo : ∀ o', K.rd g (t₀, o) (t₀, o') = if o' = o then 1 else 0) (σ : K.ι Wv ≃ K.ι W)
    (hcap : ∀ x y, K.rd c (t₀, o) (t₀, K.pt W Wv x y) = if x = σ y then 1 else 0)
    (hchW : CheckerboardBlockProjections (K.pass W)) (hchV : CheckerboardBlockProjections (K.pass Wv))
    (her : ∀ s y y', K.rd e (s, y) (s, y') = passageBlock (K.pass Wv) t₀ s y y') (a : K.ι H) :
    ∑ s, passageBlock (K.pass Wv) t₀ s * K.chartAt χ σ t₀ a * passageBlock (K.pass Wv) t₀ s =
      K.chartAt χ σ t₀ a := by
  set B : K.Pt → Matrix (K.ι Wv) (K.ι Wv) ℂ := fun s => passageBlock (K.pass Wv) t₀ s with hB
  set A : K.Pt → Matrix (K.ι W) (K.ι W) ℂ := fun s => passageBlock (K.pass W) s t₀ with hA
  set At : K.Pt → Matrix (K.ι Wv) (K.ι Wv) ℂ := fun s => Matrix.of fun k y₁ => A s (σ y₁) (σ k) with hAt
  have hcut : ∀ s x x', K.passCut W s t₀ x x' = A s x x' := fun s x x' => by
    rw [K.passCut_eq_passageBlock hchW s t₀]
  have hAh : ∀ s i j, star (A s i j) = A s j i := fun s i j => by
    have h := congrFun (congrFun (hchW.hermitian s t₀).eq j) i
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have hBh : ∀ s, (B s)ᴴ = B s := fun s => (hchV.hermitian t₀ s).eq
  have hAth : ∀ s, (At s)ᴴ = At s := fun s => by
    ext k y₁
    simp only [hAt, Matrix.conjTranspose_apply, Matrix.of_apply, hAh]
  have hBB : ∀ s r, B s * B r = if s = r then B s else 0 := fun s r => hchV.rowProduct t₀ s r
  have hAtAt : ∀ s r, At s * At r = if s = r then At s else 0 := fun s r => by
    have h := hchW.columnProduct t₀ r s
    ext k y₁
    have e := congrFun (congrFun h (σ y₁)) (σ k)
    rw [Matrix.mul_apply] at e
    rw [Matrix.mul_apply]
    simp only [hAt, Matrix.of_apply]
    rw [Fintype.sum_equiv σ (fun m => A s (σ m) (σ k) * A r (σ y₁) (σ m))
      (fun m => A r (σ y₁) m * A s m (σ k)) (fun m => mul_comm _ _)]
    refine e.trans ?_
    by_cases hrs : s = r
    · subst hrs; simp [hA]
    · simp [hrs, Ne.symm hrs]
  have hsum : ∑ s, At s * B s = 1 := by
    ext k y
    have h := K.rd_cap_fix_of_whiskerLeft hW hc he hg hfixc t₀ o hgo (σ k) y
    simp only [hcap, her, hcut, ite_mul, one_mul, zero_mul] at h
    rw [Matrix.sum_apply, Matrix.one_apply]
    have e1 : (if σ k = σ y then (1 : ℂ) else 0) = if k = y then 1 else 0 := by simp [σ.injective.eq_iff]
    rw [← e1, h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_ite_eq']
    simp [hAt, hB]
  have hAB : ∀ s, At s = B s := eq_of_sum_mul_eq_one At B hAth hBh hAtAt hBB hsum
  ext y y₁
  have h := K.rd_col_fix_of_whiskerLeft hW hχ he hfixχ t₀ a (σ y₁) y
  simp only [her, hcut] at h
  simp only [chartAt, Matrix.sum_apply]
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun s _ => ?_
  calc (passageBlock (K.pass Wv) t₀ s * K.chartAt χ σ t₀ a * passageBlock (K.pass Wv) t₀ s) y y₁
      = (passageBlock (K.pass Wv) t₀ s * K.chartAt χ σ t₀ a * At s) y y₁ := by rw [hAB s]
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.sum_mul, hAt, Matrix.of_apply, chartAt]
      exact Fintype.sum_equiv σ _ _ (fun k => Finset.sum_congr rfl fun y' _ => by ring)

end PtRead

end SymPlGH.Evaluation.Odd.Chains
