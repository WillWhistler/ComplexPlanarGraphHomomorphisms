module

public import SymPlGH.Hardness.Ordinary.ResidualAmplifyParts
public import SymPlGH.Hardness.Ordinary.ResidualReal
public import SymPlGH.Hardness.Ordinary.ResidualCompare
public import SymPlGH.Hardness.Ordinary.ResidualDiamondCount

@[expose] public section

attribute [local simp] Function.swap

/-!
# Local amplification (Lemma 36.3)

Lemma 36.3: let `Q` be a real,
nonnegative, positive semidefinite binary of the residual calculus whose
nonzero diagonal entries are one number `δ`. Then on every outer block every
nonzero entry of `Q` is `δ`: every support component of every `Q_ii` is one
twin class, a block of ones after normalisation (`residual_amplify`).

The proof is the text's ratio count, with the band replaced by the twin
indicator `1_G` of the diamond. Suppose `0 < R(a, b) < 1` for `R = Q/δ` and
`a, b` on one outer label `i`; let `τ` be the residual labels `p` with
`R(a, (i, p)) = 1`. For `n` large the Gram square `W` of `R^{∘n}` dominates
`½ 1_τ 1_τᵀ` on the block (`gram_dominate`). The lift of `R^{∘n}` is
approximable, so `|C_j C_j^*|^{∘2}` gives class actual nonnegative positive
semidefinite approximants of the lift of `h² 2^{2e} W`
(`exists_real_approximants`); with the approximants of `1_G` and the
selected pump `N` on both sides they tend to `B = N (W̃ ∘ 1_G) N`, and their
diamonds are class actual full-row nonnegative positive semidefinite
binaries tending to `Δ(B)`. `B` dominates `1_T 1_Tᵀ` for
`T = {i} × τ × {x₀} × [h]` (`bl_dominate`), and the colours over
`τ ∪ {b}` with outer label `i` are joined by positive entries of `B` to one
colour, so `Δ(B)` has at least `(|τ| + 1) 2^e h / (|τ| h)` pairwise distinct
rows among the positive entries of one row (`exists_distinctRows`); the
maximum bounds them by `2^e` (`card_le_of_limit`): a contradiction.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.NoPump

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH Filter Topology
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Approximants of `1_G`** with their positivity: Schur powers of
`Δ(N)/σ`, nonnegative, positive semidefinite, of diagonal one. -/
theorem gInd_approx (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) :
    ∃ A : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ, (∀ k, ClassActual P L (A k)) ∧
      (∀ k a b, A k b a = A k a b) ∧ (∀ k a b, 0 ≤ A k a b) ∧ (∀ k, (A k).PosSemidef) ∧
      (∀ k a, A k a a = 1) ∧ ∀ u v, Tendsto (fun k => A k u v) atTop (𝓝 (gInd C u v)) := by
  have hp := hX.1
  have nnX := hp.1.1
  obtain ⟨psdX, -⟩ := hp.1.2
  obtain ⟨hD, -⟩ := classActualPump_realDiam nh hp
  set Δ := realDiam L.core X with hΔ
  set σ := ∑ c, ∑ d, X c d with hσdef
  let u0 : Fin L.order := ⟨0, L.order_pos⟩
  have hσ : 0 < σ := by
    have h1 : X u0 u0 ≤ ∑ d, X u0 d := Finset.single_le_sum (fun d _ => nnX u0 d) (Finset.mem_univ u0)
    have h2 : ∑ d, X u0 d ≤ σ := Finset.single_le_sum (f := fun c => ∑ d, X c d)
      (fun c _ => Finset.sum_nonneg fun d _ => nnX c d) (Finset.mem_univ u0)
    have h3 : X u0 u0 = C.scale := pump_diag C u0
    linarith [C.scale_pos]
  have diag : ∀ u, Δ u u = σ := fun u => diam_diag core_unimodular X u
  have psdΔ : Δ.PosSemidef := diam_posSemidef nnX
  set Dh : Matrix (Fin L.order) (Fin L.order) ℝ := σ⁻¹ • Δ with hDh
  have Dh_nn : ∀ u v, 0 ≤ Dh u v := fun u v => by
    rw [hDh, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hσ.le) (diam_nonneg psdX u v)
  have Dh_le : ∀ u v, Dh u v ≤ 1 := fun u v => by
    rw [hDh, Matrix.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hσ, mul_one]
    exact psd_entry_le psdΔ hσ.le (fun a => Or.inr (diag a)) u v
  have Dh_one : ∀ u v, Dh u v = 1 ↔ gKey C u = gKey C v := fun u v => by
    rw [hDh, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hσ.ne', eq_comm, ← diag u,
      C.diam_entry u v, gKey, gKey, Prod.mk.injEq]
  have Dh_act : ClassActual P L Dh := ClassActual.smul hD.2 (inv_ne_zero hσ.ne')
  have Dh_psd : Dh.PosSemidef := psdΔ.smul (inv_nonneg.mpr hσ.le)
  have Dh_diag : ∀ u, Dh u u = 1 := fun u => (Dh_one u u).mpr rfl
  set A : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ := fun k => Matrix.of fun u v => Dh u v ^ (k + 1)
  have A_succ : ∀ k, A (k + 1) = A k ⊙ Dh := fun k => by
    ext u v; simp [A, Matrix.hadamard_apply, pow_succ]
  refine ⟨A, fun k => ?_, fun k a b => ?_, fun k a b => pow_nonneg (Dh_nn a b) _, fun k => ?_,
    fun k a => by simp [A, Dh_diag], fun u v => ?_⟩
  · induction k with
    | zero => convert Dh_act using 1; ext; simp [A]
    | succ k ih => rw [A_succ]; exact ClassActual.hadamard ih Dh_act
  · simp only [A, Matrix.of_apply, hDh, Matrix.smul_apply, smul_eq_mul, hΔ, diam_symm]
  · induction k with
    | zero => convert Dh_psd using 1; ext; simp [A]
    | succ k ih => rw [A_succ]; exact ih.hadamard Dh_psd
  · simp only [A, Matrix.of_apply, gInd]
    by_cases h : gKey C u = gKey C v
    · rw [ite_eq_left h, (Dh_one u v).mpr h]
      simp only [one_pow]; exact tendsto_const_nhds
    · rw [ite_eq_right h]
      have hlt : Dh u v < 1 := lt_of_le_of_ne (Dh_le u v) (fun e => h ((Dh_one u v).mp e))
      exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one (Dh_nn u v) hlt)

/-- Summing a function of the `F`-class over colours. -/
theorem sum_comp_fClassR (C : SeparatedChart P L X) (g : Fin C.h × Fin C.s → ℝ) :
    ∑ w, g (fClass C w) = ((C.h * 2 ^ C.e : ℕ) : ℝ) * ∑ z, g z := by
  rw [← Finset.sum_fiberwise Finset.univ (fClass C), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2], Finset.sum_const,
    card_fClass_fibre, nsmul_eq_mul]

/-- Cardinality of a set of colours given by outer, residual and active labels. -/
theorem card_label_filter (C : SeparatedChart P L X) (i : Fin C.h) (S : Fin C.s → Prop)
    [DecidablePred S] (Y : Cube C.e → Prop) [DecidablePred Y] :
    ((Finset.univ.filter fun u => (C.label u).1 = i ∧ S (C.label u).2.1 ∧
        Y (C.label u).2.2.1).card : ℝ) =
      (Finset.univ.filter S).card * (Finset.univ.filter Y).card * C.h := by
  rw [Finset.card_filter, Nat.cast_sum]
  rw [sum_label C (fun u => (((if (C.label u).1 = i ∧ S (C.label u).2.1 ∧ Y (C.label u).2.2.1
    then 1 else 0 : ℕ)) : ℝ))]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [true_and]
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp : S p <;> by_cases hy : Y y <;> simp [hp, hy]

/-- The squared Gram matrix of every power is positive semidefinite. -/
theorem gramSq_posSemidef {ι : Type} [Fintype ι] (R : Matrix ι ι ℝ)
    (n : ℕ) : (gramSq R n).PosSemidef := by
  set Rn : Matrix ι ι ℝ := Matrix.of fun s r => R s r ^ n
  have hG : (Rn * Rnᵀ).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose Rn
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have e : gramSq R n = (Rn * Rnᵀ) ⊙ (Rn * Rnᵀ) := by
    ext s t
    simp [gramSq, Rn, Matrix.mul_apply, Matrix.hadamard_apply, sq]
  rw [e]
  exact hG.hadamard hG

/-- The squared Gram matrix has nonnegative entries. -/
theorem gramSq_nonneg {ι : Type} [Fintype ι] (R : Matrix ι ι ℝ) (n : ℕ) (s t : ι) :
    0 ≤ gramSq R n s t := sq_nonneg _

/-- For a nonnegative matrix with `R s s = 1` and `R t s > 0`, the squared Gram entry at `(s, t)`
    is positive. -/
theorem gramSq_pos {ι : Type} [Fintype ι] {R : Matrix ι ι ℝ} (nn : ∀ a b, 0 ≤ R a b) (n : ℕ)
    {s t : ι} (hs : R s s = 1) (hts : 0 < R t s) : 0 < gramSq R n s t := by
  unfold gramSq
  have h1 : R s s ^ n * R t s ^ n ≤ ∑ r, R s r ^ n * R t r ^ n :=
    Finset.single_le_sum (f := fun r => R s r ^ n * R t r ^ n)
      (fun r _ => mul_nonneg (pow_nonneg (nn s r) _) (pow_nonneg (nn t r) _)) (Finset.mem_univ s)
  have h2 : 0 < R s s ^ n * R t s ^ n := by rw [hs, one_pow, one_mul]; exact pow_pos hts _
  have := lt_of_lt_of_le h2 h1
  positivity

/-- Every entry of the squared Ising factor is positive. -/
theorem ising_sq_pos (C : SeparatedChart P L X) (i : Fin C.h) (x y : Cube C.e) :
    0 < (ising C i * ising C i) x y := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_pos (fun z _ => mul_pos (ising_pos C i x z) (ising_pos C i z y))
    Finset.univ_nonempty

/-- **(Lemma 36.3), local amplification.** A real nonnegative positive
semidefinite binary `Q` of the residual calculus whose nonzero diagonal
entries are `δ` has, on every outer block, all its nonzero entries equal to
`δ`. -/
theorem residual_amplify (I1 : ActualNonnegativeClassTheorem) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {K : Type} [Field K] (ι : K →+* ℂ) {f : List (Fin C.h × Fin C.s) → ℂ}
    (hf : f ∈ (residualCalculus C ι).mem 2) {Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ}
    (hQ : ∀ x y, f [x, y] = (Q x y : ℂ)) (nn : ∀ a b, 0 ≤ Q a b) (psd : Q.PosSemidef) {δ : ℝ}
    (hδ : 0 < δ) (hdg : ∀ a, Q a a = 0 ∨ Q a a = δ) :
    ∀ a b, a.1 = b.1 → Q a b ≠ 0 → Q a b = δ := by
  classical
  intro a b hab hne
  by_contra hneq
  -- the normalised binary
  set R : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ := δ⁻¹ • Q with hRdef
  have hRab : ∀ x y, R x y = δ⁻¹ * Q x y := fun x y => rfl
  have hR : Normalised R := by
    refine ⟨psd.smul (inv_nonneg.mpr hδ.le), fun x y => ?_, fun x => ?_⟩
    · rw [hRab]; exact mul_nonneg (inv_nonneg.mpr hδ.le) (nn x y)
    · rw [hRab]; rcases hdg x with h | h
      · left; rw [h, mul_zero]
      · right; rw [h, inv_mul_cancel₀ hδ.ne']
  have hQaa : Q a a = δ := by
    rcases hdg a with h | h
    · exact absurd (psd_eq_zero_of_diag psd h b) hne
    · exact h
  have ha : R a a = 1 := by rw [hRab, hQaa, inv_mul_cancel₀ hδ.ne']
  have hRab_pos : 0 < R a b := by
    rw [hRab]; exact mul_pos (inv_pos.mpr hδ) (lt_of_le_of_ne (nn a b) (Ne.symm hne))
  have hRab_lt : R a b < 1 := by
    refine lt_of_le_of_ne (hR.le_one a b) fun h => hneq ?_
    rw [hRab] at h; field_simp at h; linarith
  -- the block and the Gram square
  set i := a.1
  let emb : Fin C.s → Fin C.h × Fin C.s := fun p => (i, p)
  obtain ⟨n, hn, hWd⟩ := hR.gram_dominate emb ha
  set κF : ℝ := ((C.h * 2 ^ C.e : ℕ) : ℝ) with hκF
  have hκF : 0 < κF := by
    have : 0 < C.h := by have := C.two_le_h; omega
    rw [hκF]; exact_mod_cast Nat.mul_pos this (Nat.two_pow_pos _)
  set W : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ := κF ^ 2 • gramSq R n with hWdef
  -- the approximable lift of `R^{∘n}`
  obtain ⟨g, hg, hgr⟩ := (residualCalculus C ι).isBin_pow
    ⟨f, hf, fun x y => (hQ x y).trans rfl⟩ n hn
  have hlift := residualCalculus_lift C ι (approxEven_fIndicator nh hX C) hg
  set Bn : Matrix (Fin L.order) (Fin L.order) ℝ :=
    Matrix.of fun u v => R (fClass C u) (fClass C v) ^ n with hBndef
  have hBn : binOf (Bn.map (fun r : ℝ => (r : ℂ))) ∈ ApproxEven P L 2 := by
    refine ApproxEven.congr (ApproxEven.smul hlift (((δ⁻¹ : ℝ) : ℂ) ^ n)) fun x => ?_
    have e : (List.ofFn fun j => fClass C (x j)) = [fClass C (x 0), fClass C (x 1)] := by
      simp [List.ofFn_succ]
    show _ = ((Bn (x 0) (x 1) : ℝ) : ℂ)
    simp only [e, hgr, hBndef, Matrix.of_apply, hRab]
    push_cast
    ring
  -- a colour over `a`
  let a0 : Fin C.h := ⟨0, by have := C.two_le_h; omega⟩
  let x0 : Cube C.e := 0
  let ua : Fin L.order := C.label.symm (a.1, a.2, x0, a0)
  have hFua : fClass C ua = a := by simp [ua, fClass]
  have hBn0 : Bn ≠ 0 := by
    intro h
    have := congrFun (congrFun h ua) ua
    simp [hBndef, hFua, ha] at this
  obtain ⟨Z, hZact, hZnn, hZpsd, hZlim⟩ := exists_real_approximants hBn hBn0
  have hYl : ∀ u v, ((Bn * Bnᵀ) u v) ^ 2 = fLift C W u v := by
    intro u v
    simp only [fLift, Matrix.of_apply, hWdef, Matrix.smul_apply, smul_eq_mul, gramSq,
      Matrix.mul_apply, Matrix.transpose_apply, hBndef]
    rw [sum_comp_fClassR C (fun z => R (fClass C u) z ^ n * R (fClass C v) z ^ n)]
    ring
  obtain ⟨A, hAact, hAsymm, hAnn, hApsd, hAdiag, hAlim⟩ := gInd_approx nh hX C
  have hp := hX.1
  have nnX := hp.1.1
  obtain ⟨psdX, -⟩ := hp.1.2
  have hXs : ∀ u v, X v u = X u v := fun u v => psd_symm psdX u v
  have hXT : Xᴴ = X := by ext u v; simp [Matrix.conjTranspose_apply, hXs]
  set Bj : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ := fun j => X * (Z j ⊙ A j) * X with hBj
  set Bl := X * (fLift C W ⊙ gInd C) * X with hBl
  have hBjact : ∀ j, ClassActual P L (Bj j) := fun j =>
    ClassActual.mul (ClassActual.mul hp.2 (ClassActual.hadamard (hZact j) (hAact j))) hp.2
  have hBjpsd : ∀ j, (Bj j).PosSemidef := fun j => by
    have := ((hZpsd j).hadamard (hApsd j)).conjTranspose_mul_mul_same X
    rwa [hXT] at this
  have hBjnn : ∀ j u v, 0 ≤ Bj j u v := fun j u v => by
    simp only [hBj, Matrix.mul_apply, Matrix.hadamard_apply]
    exact Finset.sum_nonneg fun w' _ => mul_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (nnX _ _) (mul_nonneg (hZnn _ _ _) (hAnn _ _ _))) (nnX _ _)
  have hBjsymm : ∀ j u v, Bj j v u = Bj j u v := fun j u v => psd_symm (hBjpsd j) u v
  have hBjlim : ∀ u v, Tendsto (fun j => Bj j u v) atTop (𝓝 (Bl u v)) := by
    intro u v
    simp only [hBj, hBl, Matrix.mul_apply, Matrix.hadamard_apply]
    refine tendsto_finsetSum _ fun w' _ => (tendsto_finsetSum _ fun w _ => ?_).mul_const _
    refine tendsto_const_nhds.mul ?_
    rw [← hYl]
    exact (hZlim w w').mul (hAlim w w')
  -- positive diagonal of the approximants
  have hYua : 0 < fLift C W ua ua := by
    simp only [fLift, Matrix.of_apply, hFua, hWdef, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hκF 2) (gramSq_pos hR.nn n ha (by rw [ha]; exact one_pos))
  have evZ : ∀ᶠ j in atTop, 0 < Z j ua ua := by
    have := hZlim ua ua
    rw [hYl] at this
    exact this.eventually (lt_mem_nhds hYua)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp evZ
  have hBjdiag : ∀ j, N0 ≤ j → 0 < Bj j ua ua := by
    intro j hj
    have h1 : X ua ua * (Z j ua ua * A j ua ua) * X ua ua ≤ Bj j ua ua := by
      simp only [hBj, Matrix.mul_apply, Matrix.hadamard_apply]
      calc X ua ua * (Z j ua ua * A j ua ua) * X ua ua
          ≤ (∑ w, X ua w * (Z j w ua * A j w ua)) * X ua ua := by
            refine mul_le_mul_of_nonneg_right ?_ (nnX _ _)
            exact Finset.single_le_sum (f := fun w => X ua w * (Z j w ua * A j w ua))
              (fun w _ => mul_nonneg (nnX _ _) (mul_nonneg (hZnn _ _ _) (hAnn _ _ _)))
              (Finset.mem_univ ua)
        _ ≤ ∑ w', (∑ w, X ua w * (Z j w w' * A j w w')) * X w' ua :=
            Finset.single_le_sum (f := fun w' => (∑ w, X ua w * (Z j w w' * A j w w')) * X w' ua)
              (fun w' _ => mul_nonneg (Finset.sum_nonneg fun w _ =>
                mul_nonneg (nnX _ _) (mul_nonneg (hZnn _ _ _) (hAnn _ _ _))) (nnX _ _))
              (Finset.mem_univ ua)
    rw [hAdiag, mul_one, pump_diag C ua] at h1
    have := hN0 j hj
    have hs := C.scale_pos
    nlinarith [mul_pos (mul_pos hs this) hs]
  -- the diamonds
  set Dj : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ := fun j => realDiam L.core (Bj (j + N0))
    with hDj
  have hσpos : ∀ j, 0 < ∑ c, ∑ d, Bj (j + N0) c d := fun j => by
    have h1 := hBjdiag (j + N0) (by omega)
    have h2 : Bj (j + N0) ua ua ≤ ∑ d, Bj (j + N0) ua d :=
      Finset.single_le_sum (f := fun d => Bj (j + N0) ua d) (fun d _ => hBjnn _ _ _)
        (Finset.mem_univ ua)
    have h3 : ∑ d, Bj (j + N0) ua d ≤ ∑ c, ∑ d, Bj (j + N0) c d :=
      Finset.single_le_sum (f := fun c => ∑ d, Bj (j + N0) c d)
        (fun c _ => Finset.sum_nonneg fun d _ => hBjnn _ _ _) (Finset.mem_univ ua)
    linarith
  have hDact : ∀ j, ClassActual P L (Dj j) := fun j =>
    classActual_realDiam (hBjact _) (hBjsymm _)
  have hDnn : ∀ j u v, 0 ≤ Dj j u v := fun j u v => diam_nonneg (hBjpsd _) u v
  have hDpsd : ∀ j, (Dj j).PosSemidef := fun j => diam_posSemidef (hBjnn _)
  have hDfull : ∀ j, FullRow (Dj j) := fun j u => ⟨u, by
    show realDiam L.core (Bj (j + N0)) u u ≠ 0
    rw [diam_diag core_unimodular]; exact (hσpos j).ne'⟩
  have hDlim : ∀ u v, Tendsto (fun j => Dj j u v) atTop (𝓝 (realDiam L.core Bl u v)) := by
    intro u v
    simp only [hDj, realDiam]
    exact tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
      ((hBjlim c d).comp (tendsto_add_atTop_nat N0)).mul_const _
  -- the domination of the count
  set τp : Fin C.s → Prop := fun p => R a (i, p) = 1 with hτp
  have hT2 : ∀ i', (ising C i' * ising C i').PosSemidef := fun i' =>
    (ising_sq_posDef I1 hdiag nh hX C i').posSemidef
  obtain ⟨ε2, hε2, hd2⟩ := dominate_of_posDef (ising_sq_posDef I1 hdiag nh hX C i) x0
  have hWblock : ∀ i', (Matrix.of fun p p' => W (i', p) (i', p')).PosSemidef := fun i' => by
    have h2 := ((gramSq_posSemidef R n).submatrix (fun p => (i', p))).smul (sq_nonneg κF)
    convert h2 using 1
    ext p p'
    simp [hWdef]
  have hd1 : ((Matrix.of fun p p' => W (i, p) (i, p')) - (κF ^ 2 / 2) • boxInd τp).PosSemidef := by
    have := hWd.smul (sq_nonneg κF)
    convert this using 1
    ext p p'
    simp only [hWdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, emb]
    ring
  have hWsymm : ∀ s t, W t s = W s t := fun s t => by
    simp only [hWdef, Matrix.smul_apply]
    rw [psd_symm (gramSq_posSemidef R n) s t]
  have hdom := bl_dominate C W hWsymm hWblock hT2 i τp x0 (by positivity) hd1 hd2
  have hε : 0 < C.scale ^ 2 * (C.h : ℝ) ^ 2 * (κF ^ 2 / 2 * ε2) := by
    have := C.scale_pos
    have : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
    positivity
  set T := Finset.univ.filter fun u =>
    (C.label u).1 = i ∧ τp (C.label u).2.1 ∧ (C.label u).2.2.1 = x0 with hT
  set Comp := Finset.univ.filter fun u =>
    (C.label u).1 = i ∧ (τp (C.label u).2.1 ∨ (C.label u).2.1 = b.2) ∧ True with hComp
  have hdom' : (Bl - (C.scale ^ 2 * (C.h : ℝ) ^ 2 * (κF ^ 2 / 2 * ε2)) •
      Matrix.of fun c d => if c ∈ T ∧ d ∈ T then (1 : ℝ) else 0).PosSemidef := by
    convert hdom using 3
    ext c d
    simp [boxInd, hT]
  have hTne : T.Nonempty := ⟨ua, by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · simp [ua, i]
    · simp [ua, hτp, i, ha]
    · simp [ua, x0]⟩
  have hBlpos : ∀ u ∈ Comp, 0 < Bl ua u := by
    intro u hu
    simp only [hComp, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hu
    obtain ⟨hui, hup⟩ := hu
    rw [hBl, bl_apply]
    have hlab : (C.label ua).1 = (C.label u).1 := by simp [ua, hui, i]
    rw [ite_eq_left hlab]
    have hFu : fClass C u = (i, (C.label u).2.1) := by simp [fClass, hui]
    have hpos : 0 < R (fClass C u) a := by
      rw [hFu]
      rcases hup with h | h
      · rw [hR.symm]; simp only [hτp] at h; rw [h]; exact one_pos
      · have : (i, (C.label u).2.1) = b := by rw [h]; exact Prod.ext hab rfl
        rw [this, hR.symm]; exact hRab_pos
    have hW : 0 < W (fClass C ua) (fClass C u) := by
      simp only [hWdef, Matrix.smul_apply, smul_eq_mul, hFua]
      exact mul_pos (pow_pos hκF 2) (gramSq_pos hR.nn n ha hpos)
    have hs := C.scale_pos
    have hh : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
    have := ising_sq_pos C (C.label ua).1 (C.label ua).2.2.1 (C.label u).2.2.1
    positivity
  have hBlnn : ∀ u v, 0 ≤ Bl u v := by
    intro u v
    rw [hBl, bl_apply]
    have hs := C.scale_pos
    split_ifs
    · have h1 : 0 ≤ W (fClass C u) (fClass C v) := by
        simp only [hWdef, Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg (sq_nonneg _) (gramSq_nonneg _ _ _ _)
      have := (ising_sq_pos C (C.label u).1 (C.label u).2.2.1 (C.label v).2.2.1).le
      positivity
    · simp
  obtain ⟨S, hSpos, hSdist, hcard⟩ := exists_distinctRows core_unimodular core_rowOrth core_colOrth
    hBlnn ua Comp (fun u hu => Relation.ReflTransGen.single (hBlpos u hu)) hTne hε hdom' ua
  have hS := card_le_of_limit I1 hdiag nh hX C Dj (realDiam L.core Bl) hDact hDnn hDpsd hDfull
    hDlim ua S hSpos hSdist
  -- the cardinalities
  have hnotb : ¬ τp b.2 := by
    simp only [hτp]
    have : (i, b.2) = b := Prod.ext hab rfl
    rw [this]; exact hRab_lt.ne
  have hcomp : (Comp.card : ℝ) = ((Finset.univ.filter τp).card + 1) * 2 ^ C.e * C.h := by
    rw [hComp, card_label_filter C i (fun p => τp p ∨ p = b.2) (fun _ => True)]
    have h1 : (Finset.univ.filter fun p => τp p ∨ p = b.2) = insert b.2 (Finset.univ.filter τp) := by
      ext p; simp [or_comm]
    rw [h1, Finset.card_insert_of_notMem (by simpa using hnotb)]
    simp [Cube, ZMod.card]
  have hTc : (T.card : ℝ) = (Finset.univ.filter τp).card * C.h := by
    rw [hT, card_label_filter C i τp (fun x => x = x0)]
    simp [Finset.filter_eq']
  have hcardR : (Comp.card : ℝ) ≤ S.card * T.card := by exact_mod_cast hcard
  have hSR : (S.card : ℝ) ≤ 2 ^ C.e := by exact_mod_cast hS
  rw [hcomp, hTc] at hcardR
  have hh : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have h2e : (0 : ℝ) < 2 ^ C.e := by positivity
  have hτ0 : (0 : ℝ) ≤ (Finset.univ.filter τp).card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hSR (mul_nonneg hτ0 hh.le)]

end SymPlGH.Hardness.Ordinary.NoPump
