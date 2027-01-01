module

public import SymPlGH.Paper.Section13StepsFamilyRuleSpider

/-!
# Several label wires: vectors of standard form do not depend on the permutation (Lemma 13.17)

A vector of standard form of a family is `ν s_ϖ (c_{r_1} ⊗ ⋯ ⊗ c_{r_m})`, the vectors `c_{r_j}` of the
kinds of their sets. It does not depend on the choice of `ϖ` among the permutations that carry the
groups of places to the sets: `symR_spiderK`, `s_ϰ spiderK τ g = spiderK τ (g ∘ ϰ⁻¹)` whenever both `g`
and `g ∘ ϰ⁻¹` are of standard form, for every map `s` with `IsSymmetryK κ S s`. The proof is that for
one wire, the vector `1` being replaced by the vector `1_k` of the kind of the fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv SymPlGH.Paper.Coordinates
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {σ : Type} [DecidableEq σ] [Fintype σ] {κ : I → σ}
  {S : Set I} (τ : ℕ → σ)

section Inv

variable {s : Mat I 2 2}

theorem castOne_mul_spiderK {n n' : ℕ} (h : n = n') (g : Fin n → ℕ ⊕ I) :
    castOp h rfl (1 : Mat I n n) * spiderK κ τ g = spiderK κ τ (g ∘ (finCongr h).symm) := by
  subst h; simp [finCongr_refl]

/-- A bijection of places that keeps the positions is a relabelling. -/
theorem symR_spider_of_valK (hs : IsSymmetryK κ S s) {n n' : ℕ} (e : Fin n ≃ Fin n')
    (he : ∀ x, (e x).val = x.val) (g : Fin n → ℕ ⊕ I) :
    symR hs.toSym e * spiderK κ τ g = spiderK κ τ (g ∘ e.symm) := by
  have h : n = n' := Fin.equiv_iff_eq.mp ⟨e⟩
  have : e = finCongr h := Equiv.ext fun x => Fin.ext (by simp [he])
  subst this
  rw [symR_finCongr, castOne_mul_spiderK]

/-- The last place of a string of standard form, alone in its fibre or carrying a label. -/
theorem symR_spider_lastK (hs : IsSymmetryK κ S s) {n : ℕ}
    (IH : ∀ {n'} (ϰ : Fin n ≃ Fin n') (g : Fin n → ℕ ⊕ I), IsSpider S g →
      IsSpider S (g ∘ ϰ.symm) → symR hs.toSym ϰ * spiderK κ τ g = spiderK κ τ (g ∘ ϰ.symm))
    {n' : ℕ} (ϰ : Fin (n + 1) ≃ Fin n') (g : Fin (n + 1) → ℕ ⊕ I) (hg : IsSpider S g)
    (hg' : IsSpider S (g ∘ ϰ.symm))
    (hA : (∃ c, g (Fin.last n) = Sum.inr c) ∨
      ((∀ c, g (Fin.last n) ≠ Sum.inr c) ∧ ∀ k, g k = g (Fin.last n) → k = Fin.last n)) :
    symR hs.toSym ϰ * spiderK κ τ g = spiderK κ τ (g ∘ ϰ.symm) := by
  obtain ⟨t, ht⟩ : ∃ t, t = (ϰ (Fin.last n)).val := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', n' = t + 1 + b' := ⟨n' - 1 - t, by have := (ϰ (Fin.last n)).isLt; omega⟩
  subst hb'
  have hϰl : ϰ (Fin.last n) = pt t b' := Fin.ext (by simp [ht])
  have hlast : (pt n 0 : Fin (n + 1 + 0)) = Fin.last n := Fin.ext (by simp)
  have hϰs : ϰ.symm (pt t b') = Fin.last n := by rw [← hϰl, Equiv.symm_apply_apply]
  -- the generator at the last place
  obtain ⟨G, hG, hG'⟩ : ∃ G : GenK κ S 0 1,
      lay n 0 (genValK s G) * spiderK κ τ (g ∘ skip n 0) = spiderK κ τ g ∧
      lay t b' (genValK s G) * spiderK κ τ ((g ∘ ϰ.symm) ∘ skip t b') = spiderK κ τ (g ∘ ϰ.symm) := by
    rcases hA with ⟨c, hc⟩ | ⟨hu, hal⟩
    · refine ⟨GenK.basis c (hg.2 _ c hc), lay_basis_spiderK τ (a := n) (b := 0) g (by rw [hlast]; exact hc),
        lay_basis_spiderK τ _ (by simp [hϰs, hc])⟩
    · obtain ⟨j, hj⟩ : ∃ j, g (Fin.last n) = Sum.inl j := by
        rcases h : g (Fin.last n) with j | c
        · exact ⟨j, rfl⟩
        · exact absurd h (hu c)
      refine ⟨GenK.ones (τ j), lay_onesK_spiderK τ (a := n) (b := 0) g (fun k hk => ?_)
        (by rw [hlast]; exact hj) rfl, lay_onesK_spiderK τ _ (fun k hk => ?_) (by simp [hϰs, hj]) rfl⟩
      · rw [hlast] at hk ⊢; exact hal k hk
      · simp only [Function.comp_apply, hϰs] at hk
        rw [← hϰl, ← hal _ hk, Equiv.apply_symm_apply]
  -- the decomposition of `ϰ`
  set χ := ϰ.trans (mu 1 t b') with hχ
  have hχfix : ∀ i : Fin 1, χ (Fin.natAdd n i) = Fin.natAdd (t + b') i := fun i => by
    rw [Subsingleton.elim i 0, hχ, Equiv.trans_apply,
      show (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = Fin.last n from Fin.ext (by simp), hϰl]
    exact mu_blk 1 t b' 0
  set ψ := extract χ hχfix with hψ
  have hϰ : ϰ = (sumR ψ 1).trans (mu 1 t b').symm := by
    rw [hψ, sumR_extract]; ext x; simp [hχ]
  have hfun : ((g ∘ skip n 0) ∘ ψ.symm) ∘ mu 0 t b' = (g ∘ ϰ.symm) ∘ skip t b' := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    apply ϰ.injective
    rw [Equiv.apply_symm_apply]
    conv_lhs => rw [hϰ]
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    have hX : skip n 0 (ψ.symm (mu 0 t b' i)) = Fin.castAdd 1 (ψ.symm (mu 0 t b' i)) := by
      apply Fin.ext; rw [skip_val]; simp [(ψ.symm _).isLt]
    rw [hX, sumR_apply_castAdd, Equiv.apply_symm_apply]
    apply Fin.ext
    rw [mu_val, skip_val, Fin.val_castAdd, mu_zero_val]
    split_ifs <;> omega
  have hsp : IsSpider S ((g ∘ skip n 0) ∘ ψ.symm) := by
    have : (g ∘ skip n 0) ∘ ψ.symm = ((g ∘ ϰ.symm) ∘ skip t b') ∘ (mu 0 t b').symm := by
      rw [← hfun]; funext i; simp
    rw [this]
    refine (hg'.comp_mono _ skip_mono).comp_mono _ fun x y hxy => ?_
    rw [Fin.le_iff_val_le_val, mu_zero_symm_val, mu_zero_symm_val]; exact hxy
  calc symR hs.toSym ϰ * spiderK κ τ g = symR hs.toSym (mu 1 t b').symm * (symR hs.toSym (sumR ψ 1) *
        (juxt (1 : Mat I n n) (genValK s G) * spiderK κ τ (g ∘ skip n 0))) := by
        rw [← hG, lay_end_eq, hϰ, symR_trans, Matrix.mul_assoc]
    _ = symR hs.toSym (mu 1 t b').symm * juxt (1 : Mat I (t + b') (t + b')) (genValK s G) *
        (symR hs.toSym ψ * spiderK κ τ (g ∘ skip n 0)) := by
        rw [← Matrix.mul_assoc (symR hs.toSym (sumR ψ 1)), symR_sumR, juxt_one_comm, juxt_zero_right]
        simp only [Matrix.mul_assoc]
    _ = lay t b' (genValK s G) * (symR hs.toSym (mu 0 t b').symm * spiderK κ τ ((g ∘ skip n 0) ∘ ψ.symm)) := by
        rw [IH ψ _ (hg.comp_mono _ skip_mono) hsp, moveK_inv hs G t b', Matrix.mul_assoc]
    _ = spiderK κ τ (g ∘ ϰ.symm) := by
        rw [symR_spider_of_valK τ hs _ (mu_zero_symm_val t b'), Equiv.symm_symm, hfun, hG']

/-- The map `s` at two adjacent places of one fibre fixes a vector of standard form (SP3). -/
theorem symR_swap_adj_spiderK (hs : IsSymmetryK κ S s) {n : ℕ} (p q : ℕ) (h : p + 2 + q = n)
    (g : Fin n → ℕ ⊕ I) (hg : g ⟨p, by omega⟩ = g ⟨p + 1, by omega⟩) :
    symR hs.toSym (swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, by omega⟩) * spiderK κ τ g = spiderK κ τ g := by
  subst h
  have hgc : (g ∘ expand p q) ∘ collapse p q = g := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = q1 p q
    · subst hi; rw [collapse_q1, expand_pt]; exact hg
    · rw [expand_collapse i hi]
  rw [symR_swap hs.toSym p q rfl, castOp_self, ← hgc, ← lay_cp_spiderK τ, ← Matrix.mul_assoc, lay_mul,
    hs.copy]

theorem symR_swap_spider_auxK (hs : IsSymmetryK κ S s) {n : ℕ} (g : Fin n → ℕ ⊕ I) (hg : IsSpider S g) :
    ∀ (d : ℕ) (i : Fin n) (hj : i.val + d + 1 < n), g i = g ⟨i.val + d + 1, hj⟩ → (g i).isLeft →
      symR hs.toSym (swap i ⟨i.val + d + 1, hj⟩) * spiderK κ τ g = spiderK κ τ g
  | 0, i, hj, hij, _ => symR_swap_adj_spiderK τ hs i.val (n - i.val - 2) (by omega) g hij
  | d + 1, i, hj, hij, hl => by
    have hjk : g ⟨i.val + d + 1, by omega⟩ = g ⟨i.val + (d + 1) + 1, hj⟩ := by
      rw [← hij]; exact hg.1 _ _ _ (by rw [Fin.le_iff_val_le_val]; simp only; omega)
        (by rw [Fin.le_iff_val_le_val]; simp only; omega) hij hl
    have hij' : g i = g ⟨i.val + d + 1, by omega⟩ := hij.trans hjk.symm
    set f := swap (⟨i.val + d + 1, by omega⟩ : Fin n) ⟨i.val + (d + 1) + 1, hj⟩ with hf
    have hfi : f i = i := swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
    have hfj : f ⟨i.val + d + 1, by omega⟩ = ⟨i.val + (d + 1) + 1, hj⟩ := swap_apply_left _ _
    have key : swap i ⟨i.val + (d + 1) + 1, hj⟩ = f * swap i ⟨i.val + d + 1, by omega⟩ * f⁻¹ := by
      rw [← swap_apply_apply, hfi, hfj]
    have hfs : symR hs.toSym f * spiderK κ τ g = spiderK κ τ g := by
      have := symR_swap_adj_spiderK τ hs (i.val + d + 1) (n - (i.val + d + 1) - 2) (by omega) g hjk
      simpa [hf, Nat.add_assoc] using this
    have hfs' : symR hs.toSym f⁻¹ * spiderK κ τ g = spiderK κ τ g := by
      rw [Equiv.Perm.inv_def, ← hfs, ← Matrix.mul_assoc, symR_symm_mul, Matrix.one_mul, hfs]
    rw [key, show f * swap i ⟨i.val + d + 1, by omega⟩ * f⁻¹ =
        (f⁻¹.trans (swap i ⟨i.val + d + 1, by omega⟩)).trans f from rfl, symR_trans, symR_trans,
      Matrix.mul_assoc, Matrix.mul_assoc, hfs', symR_swap_spider_auxK hs g hg d i (by omega) hij' hl,
      hfs]

/-- A transposition inside one fibre fixes a vector of standard form. -/
theorem symR_swap_spiderK (hs : IsSymmetryK κ S s) {n : ℕ} (g : Fin n → ℕ ⊕ I) (hg : IsSpider S g)
    (i j : Fin n) (hij : g i = g j) (hl : (g i).isLeft) :
    symR hs.toSym (swap i j) * spiderK κ τ g = spiderK κ τ g := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hj : i.val + (j.val - i.val - 1) + 1 < n := by have := j.isLt; have : i.val < j.val := h; omega
    have e : j = ⟨i.val + (j.val - i.val - 1) + 1, hj⟩ := Fin.ext (by simp; have : i.val < j.val := h; omega)
    rw [e] at hij ⊢
    exact symR_swap_spider_auxK τ hs g hg _ i hj hij hl
  · rw [swap_self]; exact (symR_refl hs.toSym n).symm ▸ Matrix.one_mul _
  · rw [swap_comm]
    have hi : j.val + (i.val - j.val - 1) + 1 < n := by have := i.isLt; have : j.val < i.val := h; omega
    have e : i = ⟨j.val + (i.val - j.val - 1) + 1, hi⟩ := Fin.ext (by simp; have : j.val < i.val := h; omega)
    have hji : g j = g ⟨j.val + (i.val - j.val - 1) + 1, hi⟩ := by rw [← e]; exact hij.symm
    rw [e]
    exact symR_swap_spider_auxK τ hs g hg _ j hi hji (by rw [← hij]; exact hl)

/-- The last two places of a string of standard form, in one fibre and carried to adjacent places
in the same order. -/
theorem symR_spider_pairK (hs : IsSymmetryK κ S s) {n₁ : ℕ}
    (IH : ∀ {n'} (ϰ : Fin (n₁ + 1) ≃ Fin n') (g : Fin (n₁ + 1) → ℕ ⊕ I), IsSpider S g →
      IsSpider S (g ∘ ϰ.symm) → symR hs.toSym ϰ * spiderK κ τ g = spiderK κ τ (g ∘ ϰ.symm))
    {x n' : ℕ} (hx : x + 1 < n') (ϰ : Fin (n₁ + 2) ≃ Fin n') (g : Fin (n₁ + 2) → ℕ ⊕ I)
    (hg : IsSpider S g) (hg' : IsSpider S (g ∘ ϰ.symm)) (hpair : g (q0 n₁ 0) = g (q1 n₁ 0))
    (hϰ0 : ϰ (q0 n₁ 0) = ⟨x, by omega⟩) (hϰ1 : ϰ (q1 n₁ 0) = ⟨x + 1, hx⟩) :
    symR hs.toSym ϰ * spiderK κ τ g = spiderK κ τ (g ∘ ϰ.symm) := by
  obtain ⟨b'', rfl⟩ : ∃ b'', n' = x + 2 + b'' := ⟨n' - x - 2, by omega⟩
  replace hϰ0 : ϰ (q0 n₁ 0) = q0 x b'' := hϰ0
  replace hϰ1 : ϰ (q1 n₁ 0) = q1 x b'' := hϰ1
  set g₁ : Fin (n₁ + 1 + 0) → ℕ ⊕ I := g ∘ expand n₁ 0 with hg₁
  have hgc : g₁ ∘ collapse n₁ 0 = g := by
    funext i
    simp only [hg₁, Function.comp_apply]
    by_cases hi : i = q1 n₁ 0
    · subst hi; rw [collapse_q1, expand_pt]; exact hpair
    · rw [expand_collapse i hi]
  set χ := ϰ.trans (mu 2 x b'') with hχ
  have hχfix : ∀ i : Fin 2, χ (Fin.natAdd n₁ i) = Fin.natAdd (x + b'') i := fun i => by
    rw [hχ, Equiv.trans_apply]
    have e : ∀ i : Fin 2, ϰ (Fin.natAdd n₁ i) = blk x 2 b'' i := by
      intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [show (Fin.natAdd n₁ (0 : Fin 2) : Fin (n₁ + 2)) = q0 n₁ 0 from Fin.ext (by simp [q0]), hϰ0]
        exact Fin.ext (by simp [q0, blk])
      · rw [show (Fin.natAdd n₁ (1 : Fin 2) : Fin (n₁ + 2)) = q1 n₁ 0 from Fin.ext (by simp [q1]), hϰ1]
        exact Fin.ext (by simp [q1, blk])
    rw [e, mu_blk]
  set ψ := extract χ hχfix with hψ
  have hϰ : ϰ = (sumR ψ 2).trans (mu 2 x b'').symm := by
    rw [hψ, sumR_extract]; ext y; simp [hχ]
  set ϰ₂ := (sumR ψ 1).trans (mu 1 x b'').symm with hϰ₂
  have hfun : (g₁ ∘ ϰ₂.symm) ∘ collapse x b'' = g ∘ ϰ.symm := by
    funext k
    simp only [Function.comp_apply, hg₁]
    by_cases hk : k = q1 x b''
    · subst hk
      have hl : ϰ₂.symm (collapse x b'' (q1 x b'')) = pt n₁ 0 := by
        rw [collapse_q1, Equiv.symm_apply_eq, hϰ₂, Equiv.trans_apply, Equiv.eq_symm_apply,
          show (pt n₁ 0 : Fin (n₁ + 1 + 0)) = Fin.natAdd n₁ (0 : Fin 1) from Fin.ext (by simp),
          sumR_apply_natAdd]
        exact mu_blk 1 x b'' 0
      rw [hl, expand_pt, hpair, ← hϰ1, Equiv.symm_apply_apply]
    · congr 1
      apply ϰ.injective
      rw [Equiv.apply_symm_apply]
      conv_lhs => rw [hϰ]
      rw [Equiv.trans_apply, Equiv.symm_apply_eq]
      have hw : sumR ψ 1 (ϰ₂.symm (collapse x b'' k)) = mu 1 x b'' (collapse x b'' k) := by
        have := ϰ₂.apply_symm_apply (collapse x b'' k)
        rw [hϰ₂, Equiv.trans_apply, Equiv.symm_apply_eq] at this
        exact this
      apply Fin.ext
      rw [sumR_two_expand, hw, mu_val, mu_val, collapse_val]
      have : k.val ≠ x + 1 := fun h => hk (Fin.ext h)
      split_ifs <;> omega
  have hsp : IsSpider S (g₁ ∘ ϰ₂.symm) := by
    have : g₁ ∘ ϰ₂.symm = (g ∘ ϰ.symm) ∘ expand x b'' := by
      rw [← hfun]; funext i; simp [collapse_expand]
    rw [this]; exact hg'.comp_mono _ expand_mono
  have hcp : genValK s (GenK.cp : GenK κ S 1 2) = cpM I := rfl
  calc symR hs.toSym ϰ * spiderK κ τ g
      = symR hs.toSym (mu 2 x b'').symm * (symR hs.toSym (sumR ψ 2) *
          (juxt (1 : Mat I n₁ n₁) (genValK s (GenK.cp : GenK κ S 1 2)) * spiderK κ τ g₁)) := by
        rw [hcp, ← lay_end_eq, lay_cp_spiderK τ, hgc, hϰ, symR_trans, Matrix.mul_assoc]
    _ = symR hs.toSym (mu 2 x b'').symm * juxt (1 : Mat I (x + b'') (x + b'')) (genValK s (GenK.cp : GenK κ S 1 2)) *
          (symR hs.toSym (sumR ψ 1) * spiderK κ τ g₁) := by
        rw [← Matrix.mul_assoc (symR hs.toSym (sumR ψ 2)), symR_sumR, juxt_one_comm, ← symR_sumR]
        simp only [Matrix.mul_assoc]
    _ = lay x b'' (genValK s (GenK.cp : GenK κ S 1 2)) * (symR hs.toSym ϰ₂ * spiderK κ τ g₁) := by
        rw [moveK_inv hs GenK.cp x b'', hϰ₂, symR_trans]
        simp only [Matrix.mul_assoc]
    _ = spiderK κ τ (g ∘ ϰ.symm) := by
        rw [IH ϰ₂ g₁ (hg.comp_mono _ expand_mono) hsp, hcp, lay_cp_spiderK τ, hfun]

/-- **Vectors of standard form do not depend on the permutation** (SP1)–(SP3): for every map `s` with
`IsSymmetryK κ S s` and every bijection `ϰ` of places, `s_ϰ spiderK κ τ g = spiderK κ τ (g ∘ ϰ⁻¹)` when `g` and
`g ∘ ϰ⁻¹` are of standard form. -/
theorem symR_spiderK (hs : IsSymmetryK κ S s) : ∀ (n : ℕ) {n' : ℕ} (ϰ : Fin n ≃ Fin n')
    (g : Fin n → ℕ ⊕ I), IsSpider S g → IsSpider S (g ∘ ϰ.symm) →
      symR hs.toSym ϰ * spiderK κ τ g = spiderK κ τ (g ∘ ϰ.symm)
  | 0, n', ϰ, g, _, _ => by
    obtain rfl := Fin.equiv_iff_eq.mp ⟨ϰ⟩
    have : ϰ = Equiv.refl _ := Equiv.ext fun i => i.elim0
    subst this
    rw [symR_refl, Matrix.one_mul]; rfl
  | n + 1, n', ϰ, g, hg, hg' => by
    have IH : ∀ {n'} (ϰ : Fin n ≃ Fin n') (g : Fin n → ℕ ⊕ I), IsSpider S g →
        IsSpider S (g ∘ ϰ.symm) → symR hs.toSym ϰ * spiderK κ τ g = spiderK κ τ (g ∘ ϰ.symm) :=
      fun ϰ g hg hg' => symR_spiderK hs n ϰ g hg hg'
    by_cases hA : (∃ c, g (Fin.last n) = Sum.inr c) ∨
        ((∀ c, g (Fin.last n) ≠ Sum.inr c) ∧ ∀ k, g k = g (Fin.last n) → k = Fin.last n)
    · exact symR_spider_lastK τ hs IH ϰ g hg hg' hA
    have hu : ∀ c, g (Fin.last n) ≠ Sum.inr c := fun c hc => hA (Or.inl ⟨c, hc⟩)
    have hk : ∃ k, g k = g (Fin.last n) ∧ k ≠ Fin.last n := by
      by_contra hk
      push_neg at hk
      exact hA (Or.inr ⟨hu, hk⟩)
    obtain ⟨k, hk1, hk2⟩ := hk
    have hkn : k.val < n := Fin.val_lt_last hk2
    have hleft : (g (Fin.last n)).isLeft := by
      rcases h : g (Fin.last n) with β | c
      · rfl
      · exact absurd h (hu c)
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    have hq1 : (q1 n₁ 0 : Fin (n₁ + 2)) = Fin.last (n₁ + 1) := Fin.ext (by simp [q1])
    have hpair : g (q0 n₁ 0) = g (q1 n₁ 0) := by
      rw [hq1]
      have := hg.1 k (q0 n₁ 0) (Fin.last (n₁ + 1)) (by rw [Fin.le_iff_val_le_val]; simp [q0]; omega)
        (by rw [Fin.le_iff_val_le_val]; simp [q0]) hk1 (by rw [hk1]; exact hleft)
      rw [this, hk1]
    set g' := g ∘ ϰ.symm with hg'def
    set t₁ := ϰ (q0 n₁ 0)
    set t₂ := ϰ (q1 n₁ 0)
    have hβ1 : g' t₁ = g (q0 n₁ 0) := by simp [hg'def, t₁]
    have hβ2 : g' t₂ = g (q0 n₁ 0) := by simp [hg'def, t₂, hpair]
    have hβl : (g (q0 n₁ 0)).isLeft := by rw [hpair, hq1]; exact hleft
    have ht12 : t₁ ≠ t₂ := fun h => by
      have := ϰ.injective h
      have := congrArg Fin.val this
      simp [q0, q1] at this
    -- two adjacent places of the fibre of `t₁`
    obtain ⟨x, hx, hgx, hgx1⟩ : ∃ x : ℕ, ∃ hx : x + 1 < n',
        g' ⟨x, by omega⟩ = g (q0 n₁ 0) ∧ g' ⟨x + 1, hx⟩ = g (q0 n₁ 0) := by
      by_cases hup : ∃ h : t₁.val + 1 < n', g' ⟨t₁.val + 1, h⟩ = g (q0 n₁ 0)
      · obtain ⟨h, h'⟩ := hup
        exact ⟨t₁.val, h, by rw [← hβ1], h'⟩
      · have hlt : t₂.val < t₁.val := by
          by_contra hle
          have hle' : t₁.val < t₂.val := lt_of_le_of_ne (not_lt.mp hle) (fun h => ht12 (Fin.ext h))
          exact hup ⟨by have := t₂.isLt; omega, by
            rw [← hβ1]
            exact hg'.1 t₁ _ t₂ (by rw [Fin.le_iff_val_le_val]; simp)
              (by rw [Fin.le_iff_val_le_val]; simp; omega) (hβ1.trans hβ2.symm) (by rw [hβ1]; exact hβl)⟩
        refine ⟨t₁.val - 1, by have := t₁.isLt; omega, ?_, ?_⟩
        · rw [← hβ2]
          exact (hg'.1 t₂ _ t₁ (by rw [Fin.le_iff_val_le_val]; simp; omega)
            (by rw [Fin.le_iff_val_le_val]; simp) (hβ2.trans hβ1.symm) (by rw [hβ2]; exact hβl))
        · rw [← hβ1]; congr 1; ext; simp; omega
    set X : Fin n' := ⟨x, by omega⟩
    set X1 : Fin n' := ⟨x + 1, hx⟩
    set u := swap t₁ X t₂
    have hXX1 : X ≠ X1 := by simp [X, X1, Fin.ext_iff]
    have huX : u ≠ X := fun h => ht12 (by
      have : swap t₁ X t₂ = swap t₁ X t₁ := by rw [swap_apply_left]; exact h
      exact (swap t₁ X).injective this |>.symm)
    set θ := (swap t₁ X).trans (swap u X1)
    have hθ1 : θ t₁ = X := by
      simp only [θ, Equiv.trans_apply, swap_apply_left]
      exact swap_apply_of_ne_of_ne huX.symm hXX1
    have hθ2 : θ t₂ = X1 := by simp [θ, u]
    have hgu : g' u = g (q0 n₁ 0) := by
      simp only [u]
      rw [swap_apply_def]; split_ifs
      · exact hgx
      · exact hβ1
      · exact hβ2
    have hθsymm : θ.symm = (swap u X1).trans (swap t₁ X) := by ext; simp [θ, Equiv.symm_swap]
    have e1 : ∀ w, g' (swap t₁ X w) = g' w := fun w => congrFun (comp_swap_of_eq g' (hβ1.trans hgx.symm)) w
    have e2 : ∀ w, g' (swap u X1 w) = g' w := fun w => congrFun (comp_swap_of_eq g' (hgu.trans hgx1.symm)) w
    have hθfix : g' ∘ θ.symm = g' := by
      rw [hθsymm]; funext z
      simp only [Function.comp_apply, Equiv.trans_apply, e1, e2]
    have hθspider : symR hs.toSym θ.symm * spiderK κ τ g' = spiderK κ τ g' := by
      rw [hθsymm, symR_trans, Matrix.mul_assoc,
        symR_swap_spiderK τ hs g' hg' u X1 (hgu.trans hgx1.symm) (by rw [hgu]; exact hβl),
        symR_swap_spiderK τ hs g' hg' t₁ X (hβ1.trans hgx.symm) (by rw [hβ1]; exact hβl)]
    set ϰ' := ϰ.trans θ
    have hϰ' : ϰ = ϰ'.trans θ.symm := by ext; simp [ϰ']
    have hg'' : g ∘ ϰ'.symm = g' := by
      rw [← hθfix]; funext z; simp [ϰ', hg'def]
    rw [hϰ', symR_trans, Matrix.mul_assoc,
      symR_spider_pairK τ hs IH hx ϰ' g hg (by rw [hg'']; exact hg') hpair
        (by show θ t₁ = X; exact hθ1) (by show θ t₂ = X1; exact hθ2), hg'', hθspider]

end Inv

end SymPlGH.Paper.StepsFamilyRule
