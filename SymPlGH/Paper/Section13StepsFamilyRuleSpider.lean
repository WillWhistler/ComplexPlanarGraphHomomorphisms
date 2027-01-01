module

public import SymPlGH.Paper.Section13StepsFamilyRuleSym

/-!
# Several label wires: vectors of standard form (Lemma 13.17)

For a family the vector `c_r` of a kind `k` carries one label of the kind `k` on `r` legs. A product of
such vectors, with basis vectors beside, is `spiderK τ g`: the indicator of the label assignments that
fit `g` (`Fits`, constant on the fibres of `g` and equal to `c` where `g` is `inr c`) and give the
labels of the fibre `j` the kind `τ j` (`KindOK`).

The generators other than the exchange act on these vectors by the rules of the proof
(`lay_cp_spiderK`, `lay_onesK_spiderK`, `lay_basis_spiderK`, `lay_onesKAdj_spiderK`,
`lay_basisAdj_spiderK`, `lay_cpAdj_spiderK`): equations between vectors written in the basis, in which
the exchange does not occur.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv SymPlGH.Paper.Coordinates
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {σ : Type} [DecidableEq σ] {κ : I → σ}

section Kinds

variable (κ)

/-- The labels of the fibre `j` have the kind `τ j`. -/
def KindOK (τ : ℕ → σ) {n : ℕ} (y : Fin n → I) (g : Fin n → ℕ ⊕ I) : Prop :=
  ∀ i j, g i = Sum.inl j → κ (y i) = τ j

noncomputable instance (τ : ℕ → σ) {n : ℕ} (y : Fin n → I) (g : Fin n → ℕ ⊕ I) :
    Decidable (KindOK κ τ y g) := Classical.dec _

/-- The vector `c_{r_1} ⊗ ⋯ ⊗ c_{r_m}` of the kinds `τ`, with basis vectors beside. -/
def spiderK (τ : ℕ → σ) {n : ℕ} (g : Fin n → ℕ ⊕ I) : Mat I n 0 :=
  Matrix.of fun y _ => if Fits y g ∧ KindOK κ τ y g then 1 else 0

variable {κ}

theorem spiderK_zero (τ : ℕ → σ) (g : Fin 0 → ℕ ⊕ I) : spiderK κ τ g = (1 : Mat I 0 0) := by
  refine Matrix.ext fun y u => ?_
  simp only [spiderK, Matrix.of_apply, Matrix.one_apply]
  rw [if_pos ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩, if_pos (Subsingleton.elim _ _)]

theorem kind_comp_section (τ : ℕ → σ) {m m' : ℕ} (c : Fin m' → Fin m) (σ' : Fin m → Fin m')
    (hcs : ∀ i, c (σ' i) = i) (y : Fin m' → I) (hy : y = (y ∘ σ') ∘ c) (h : Fin m → ℕ ⊕ I) :
    KindOK κ τ y (h ∘ c) ↔ KindOK κ τ (y ∘ σ') h := by
  constructor
  · intro H i j hi
    exact H (σ' i) j (by simp [hcs, hi])
  · intro H i j hi
    rw [hy]
    exact H (c i) j hi

variable {a b : ℕ}

theorem kind_skip (τ : ℕ → σ) (g : Fin (a + 1 + b) → ℕ ⊕ I) (y : Fin (a + 1 + b) → I) :
    KindOK κ τ y g ↔ (∀ j, g (pt a b) = Sum.inl j → κ (y (pt a b)) = τ j) ∧
      KindOK κ τ (y ∘ skip a b) (g ∘ skip a b) := by
  constructor
  · intro H
    exact ⟨fun j hj => H _ j hj, fun i j hi => H _ j hi⟩
  · rintro ⟨h0, h1⟩ i j hi
    rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
    · exact h0 j hi
    · exact h1 k j hi

end Kinds

section Rules

variable {a b : ℕ} (τ : ℕ → σ)

/-- The copying tensor at a leg of `c_r` gives `c_{r+1}`. -/
theorem lay_cp_spiderK (h : Fin (a + 1 + b) → ℕ ⊕ I) :
    lay a b ((cpM I) : Mat I 2 1) * spiderK κ τ h = spiderK κ τ (h ∘ collapse a b) := by
  rw [lay_cpM, pullOp_mul_of_section (collapse a b) (expand a b) collapse_expand]
  refine Matrix.ext fun y u => ?_
  have key := fits_comp_section (collapse a b) (expand a b) collapse_expand y h
  simp only [spiderK, Matrix.of_apply]
  by_cases hy : y = (y ∘ expand a b) ∘ collapse a b
  · have kk := kind_comp_section (κ := κ) τ (collapse a b) (expand a b) collapse_expand y hy h
    rw [if_pos hy]
    exact if_congr (by rw [key, kk]; tauto) rfl rfl
  · rw [if_neg hy, if_neg]
    intro H; exact hy (key.1 H.1).1

/-- The vector `1_k` as the diagonal indicator of the kind `k` applied to `1`. -/
theorem onesK_eq (k : σ) : onesK κ k =
    Matrix.diagonal (fun y : Fin 1 → I => if κ (y 0) = k then (1 : ℂ) else 0) * (onesM I) := by
  refine Matrix.ext fun y x => ?_
  erw [Matrix.diagonal_mul]
  simp [onesK, onesM]

theorem lay_onesK (k : σ) : lay a b (onesK κ k) =
    Matrix.diagonal (fun y : Fin (a + 1 + b) → I => if κ (y (pt a b)) = k then (1 : ℂ) else 0) *
      ((pullOp I) (skip a b))ᴴ := by
  rw [onesK_eq, ← lay_mul, lay_diagonal, lay_onesM]; rfl

theorem lay_onesKH (k : σ) : lay a b (onesK κ k)ᴴ =
    (pullOp I) (skip a b) *
      Matrix.diagonal (fun y : Fin (a + 1 + b) → I => if κ (y (pt a b)) = k then (1 : ℂ) else 0) := by
  rw [← lay_conjTranspose, lay_onesK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext y
  by_cases h : κ (y (pt a b)) = k <;> simp [h]

/-- The vector `1_k` at a new place alone in its fibre `j` of the kind `k`. -/
theorem lay_onesK_spiderK (g : Fin (a + 1 + b) → ℕ ⊕ I) (alone : ∀ k, g k = g (pt a b) → k = pt a b)
    {j : ℕ} (hj : g (pt a b) = Sum.inl j) {k : σ} (hk : τ j = k) :
    lay a b (onesK κ k) * spiderK κ τ (g ∘ skip a b) = spiderK κ τ g := by
  rw [lay_onesK, Matrix.mul_assoc, pullOp_conjTranspose_mul]
  refine Matrix.ext fun y u => ?_
  erw [Matrix.diagonal_mul]
  have untagged : ∀ c, g (pt a b) ≠ Sum.inr c := fun c h => by rw [hj] at h; cases h
  simp only [spiderK, Matrix.of_apply, ite_one_mul_ite_one]
  refine if_congr ?_ rfl rfl
  rw [fits_alone g alone untagged y, kind_skip τ g y]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h1, ⟨fun j' hj' => (by rw [hj] at hj'; cases hj'; rw [h0, hk]), h2⟩⟩
  · rintro ⟨h1, h0, h2⟩
    exact ⟨by rw [← hk]; exact h0 j hj, h1, h2⟩

/-- The basis vector `e_c` at a new place with the label `c`. -/
theorem lay_basis_spiderK (g : Fin (a + 1 + b) → ℕ ⊕ I) {c : I} (hc : g (pt a b) = Sum.inr c) :
    lay a b (basisM I c) * spiderK κ τ (g ∘ skip a b) = spiderK κ τ g := by
  rw [lay_basisM, Matrix.mul_assoc, pullOp_conjTranspose_mul]
  refine Matrix.ext fun y u => ?_
  erw [Matrix.diagonal_mul]
  simp only [spiderK, Matrix.of_apply, ite_one_mul_ite_one]
  refine if_congr ?_ rfl rfl
  rw [fits_tag g hc y, kind_skip τ g y]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1⟩, ⟨fun j hj => (by rw [hc] at hj; cases hj), h2⟩⟩
  · rintro ⟨⟨h0, h1⟩, -, h2⟩
    exact ⟨h0, h1, h2⟩

/-- The number that `1_k^*` at the place `a` contributes. -/
def onesKAdjCoef (g : Fin (a + 1 + b) → ℕ ⊕ I) (k : σ) : ℂ :=
  match g (pt a b) with
  | Sum.inr d => if κ d = k then 1 else 0
  | Sum.inl j => if τ j = k then
      (if ∀ k', g k' = g (pt a b) → k' = pt a b then
        ((Finset.univ.filter fun c : I => κ c = k).card : ℂ) else 1) else 0

/-- The adjoint of `1_k` at a place: the place is removed; a fibre that becomes empty gives the number
of labels of the kind `k` if it has the kind `k`, and zero otherwise. -/
theorem lay_onesKAdj_spiderK (g : Fin (a + 1 + b) → ℕ ⊕ I) (k : σ) :
    lay a b (onesK κ k)ᴴ * spiderK κ τ g = onesKAdjCoef (κ := κ) τ g k • spiderK κ τ (g ∘ skip a b) := by
  rw [lay_onesKH, Matrix.mul_assoc, pullOp_skip_mul]
  refine Matrix.ext fun y u => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : ∀ c', ((Matrix.diagonal fun y : Fin (a + 1 + b) → I =>
      if κ (y (pt a b)) = k then (1 : ℂ) else 0) * spiderK κ τ g) (ins a b y c') u =
      if κ c' = k then spiderK κ τ g (ins a b y c') u else 0 := by
    intro c'
    erw [Matrix.diagonal_mul]
    simp only [ins_pt]
    split_ifs <;> simp
  simp only [hd]
  unfold onesKAdjCoef
  rcases hg : g (pt a b) with j | d
  · simp only
    by_cases hal0 : ∀ k', g k' = g (pt a b) → k' = pt a b
    · have hal : ∀ k', g k' = Sum.inl j → k' = pt a b := by rwa [hg] at hal0
      have untagged : ∀ c, g (pt a b) ≠ Sum.inr c := fun c h => by rw [hg] at h; cases h
      have h : ∀ c, (Fits (ins a b y c) g ∧ KindOK κ τ (ins a b y c) g) ↔ κ c = τ j ∧ (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b)) := fun c => by
        rw [fits_alone g hal0 untagged, kind_skip τ g, ins_pt, ins_comp_skip]
        constructor
        · rintro ⟨h1, h0, h2⟩; exact ⟨h0 j hg, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩
          exact ⟨h1, ⟨fun j' hj' => (by rw [hg] at hj'; cases hj'; exact h0), h2⟩⟩
      simp only [spiderK, Matrix.of_apply, h]
      by_cases hjk : τ j = k
      · rw [if_pos hjk, if_pos hal]
        by_cases hf : (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b))
        · rw [if_pos hf, mul_one]
          have e : ∀ c, (if κ c = k then (if κ c = τ j ∧ (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b)) then (1 : ℂ) else 0) else 0) =
              if κ c = k then 1 else 0 := fun c => by
            by_cases hc : κ c = k
            · rw [if_pos hc, if_pos hc, if_pos ⟨hc.trans hjk.symm, hf⟩]
            · rw [if_neg hc, if_neg hc]
          simp only [e]
          rw [Finset.sum_boole]
        · rw [if_neg hf, mul_zero]
          exact Finset.sum_eq_zero fun c _ => by simp [hf]
      · rw [if_neg hjk, zero_mul]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : κ c = k
        · rw [if_pos hc, if_neg (fun H => hjk (H.1.symm.trans hc))]
        · rw [if_neg hc]
    · have hal : ¬ ∀ k', g k' = Sum.inl j → k' = pt a b := by rwa [hg] at hal0
      push_neg at hal0
      obtain ⟨k', hk', hne⟩ := hal0
      obtain ⟨k0, rfl⟩ := (eq_pt_or_skip k').resolve_left hne
      have h : ∀ c, (Fits (ins a b y c) g ∧ KindOK κ τ (ins a b y c) g) ↔ c = y k0 ∧ (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b)) := fun c => by
        rw [fits_shared g k0 hk', kind_skip τ g, ins_pt, ins_skip, ins_comp_skip]
        constructor
        · rintro ⟨⟨h0, h1⟩, -, h2⟩; exact ⟨h0, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩
          refine ⟨⟨h0, h1⟩, ⟨fun j' hj' => ?_, h2⟩⟩
          rw [h0]
          exact h2 k0 j' (hk'.trans hj')
      simp only [spiderK, Matrix.of_apply, h]
      rw [Finset.sum_eq_single (y k0) (fun c' _ hc' => by simp [hc']) (by simp)]
      by_cases hf : (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b))
      · have hkind : κ (y k0) = τ j := hf.2 k0 j (by simp [hk', hg])
        by_cases hjk : τ j = k <;> simp [hf, hkind, hjk, hal]
      · simp [hf, hal]
  · simp only
    have h : ∀ c, (Fits (ins a b y c) g ∧ KindOK κ τ (ins a b y c) g) ↔ c = d ∧ (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b)) := fun c => by
      rw [fits_tag g hg, kind_skip τ g, ins_pt, ins_comp_skip]
      constructor
      · rintro ⟨⟨h0, h1⟩, -, h2⟩; exact ⟨h0, h1, h2⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨⟨h0, h1⟩, ⟨fun j' hj' => (by rw [hg] at hj'; cases hj'), h2⟩⟩
    simp only [spiderK, Matrix.of_apply, h]
    rw [Finset.sum_eq_single d (fun c' _ hc' => by simp [hc']) (by simp)]
    by_cases hf : (Fits y (g ∘ skip a b) ∧ KindOK κ τ y (g ∘ skip a b)) <;> by_cases hk : κ d = k <;> simp [hf, hk]

open Classical in
/-- The number that `e_c^*` at the place `a` contributes. -/
def basisAdjCoefK (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) : ℂ :=
  if (∀ d, g (pt a b) = Sum.inr d → d = c) ∧ (∀ j, g (pt a b) = Sum.inl j → κ c = τ j) then 1 else 0

theorem fitsK_retag (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) (y : Fin (a + 0 + b) → I) :
    (Fits (ins a b y c) g ∧ KindOK κ τ (ins a b y c) g) ↔
      ((∀ d, g (pt a b) = Sum.inr d → d = c) ∧ (∀ j, g (pt a b) = Sum.inl j → κ c = τ j)) ∧
        (Fits y (retag g c) ∧ KindOK κ τ y (retag g c)) := by
  rw [fits_retag g c y]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun j hj => ?_⟩, h2, fun i j hi => ?_⟩
    · have := h3 (pt a b) j hj; rwa [ins_pt] at this
    · simp only [retag] at hi
      by_cases hA : g (skip a b i) = g (pt a b)
      · rw [if_pos hA] at hi; exact absurd hi (by simp)
      · rw [if_neg hA] at hi
        have := h3 (skip a b i) j hi; rwa [ins_skip] at this
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun i j hi => ?_⟩
    rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
    · rw [ins_pt]; exact h4 j hi
    · rw [ins_skip]
      by_cases hk : g (skip a b k) = g (pt a b)
      · have hyk : y k = c := h2.2 k c (by simp [retag, hk])
        rw [hyk]; exact h4 j (hk.symm.trans hi)
      · exact h3 k j (by simp only [retag, if_neg hk]; exact hi)

/-- The adjoint of a basis vector `e_c` at a place: the place is removed and its fibre carries the
label `c`; the vector is zero if the fibre carries another label or has another kind. -/
theorem lay_basisAdj_spiderK (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) :
    lay a b ((basisM I) c)ᴴ * spiderK κ τ g = basisAdjCoefK (κ := κ) τ g c • spiderK κ τ (retag g c) := by
  classical
  unfold basisAdjCoefK
  rw [lay_basisMH, Matrix.mul_assoc, pullOp_skip_mul]
  refine Matrix.ext fun y u => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : ∀ c', ((Matrix.diagonal fun y : Fin (a + 1 + b) → I =>
      if y (pt a b) = c then (1 : ℂ) else 0) * spiderK κ τ g) (ins a b y c') u =
      if c' = c then spiderK κ τ g (ins a b y c') u else 0 := by
    intro c'
    erw [Matrix.diagonal_mul]
    simp only [ins_pt]
    split_ifs <;> simp
  simp only [hd, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [spiderK, Matrix.of_apply, ite_one_mul_ite_one]
  exact if_congr (fitsK_retag τ g c y) rfl rfl

/-- The kinds agree when two fibres are united. -/
def MergeOK (u v : ℕ ⊕ I) : Prop :=
  (∀ j j', u = Sum.inl j → v = Sum.inl j' → τ j = τ j') ∧
    (∀ j c, u = Sum.inl j → v = Sum.inr c → κ c = τ j) ∧
    (∀ c j, u = Sum.inr c → v = Sum.inl j → κ c = τ j)

noncomputable instance (u v : ℕ ⊕ I) : Decidable (MergeOK (κ := κ) τ u v) := Classical.dec _

theorem kind_merge (g : Fin (a + 2 + b) → ℕ ⊕ I) (y : Fin (a + 1 + b) → I)
    (hf : Fits (y ∘ collapse a b) g) :
    KindOK κ τ (y ∘ collapse a b) g ↔ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b)) ∧
      KindOK κ τ y (merge g) := by
  set u := g (q0 a b)
  set v := g (q1 a b)
  have y0 : (y ∘ collapse a b) (q0 a b) = y (pt a b) := by simp [collapse_q0]
  have y1 : (y ∘ collapse a b) (q1 a b) = y (pt a b) := by simp [collapse_q1]
  have hyk : ∀ k, y k = (y ∘ collapse a b) (expand a b k) := fun k => by simp [collapse_expand]
  have inUV : ∀ i, (g i = u ∨ g i = v) → (y ∘ collapse a b) i = y (pt a b) := by
    rintro i (hi | hi)
    · rw [← y0]; exact hf.1 _ _ hi
    · rw [← y1]; exact hf.1 _ _ hi
  have vr : ∀ c, v = Sum.inr c → y (pt a b) = c := fun c hc => by
    rw [← y1]; exact hf.2 _ c hc
  have ur : ∀ c, u = Sum.inr c → y (pt a b) = c := fun c hc => by
    rw [← y0]; exact hf.2 _ c hc
  constructor
  · intro H
    have k0 : ∀ j, u = Sum.inl j → κ (y (pt a b)) = τ j := fun j hj => by
      rw [← y0]; exact H _ j hj
    have k1 : ∀ j, v = Sum.inl j → κ (y (pt a b)) = τ j := fun j hj => by
      rw [← y1]; exact H _ j hj
    refine ⟨⟨fun j j' hj hj' => (k0 j hj).symm.trans (k1 j' hj'),
      fun j c hj hc => by rw [← vr c hc]; exact k0 j hj,
      fun c j hc hj => by rw [← ur c hc]; exact k1 j hj⟩, fun k j hk => ?_⟩
    simp only [merge] at hk
    by_cases hin : g (expand a b k) = u ∨ g (expand a b k) = v
    · rw [mergeLab_in hin] at hk
      rw [hyk k, inUV _ hin]
      split_ifs at hk with hu
      · rw [hk] at hu; simp at hu
      · exact k1 j hk
    · rw [mergeLab_out hin] at hk
      rw [hyk k]; exact H _ j hk
  · rintro ⟨⟨m1, m2, m3⟩, H⟩ i j hi
    by_cases hin : g i = u ∨ g i = v
    · rw [inUV i hin]
      have hm := H (collapse a b (q0 a b))
      rw [merge_collapse, mergeLab_in (Or.inl rfl), collapse_q0] at hm
      replace hm : ∀ j', (if u.isRight then u else v) = Sum.inl j' → κ (y (pt a b)) = τ j' := hm
      rw [hi] at hin
      rcases hu : u with ju | cu <;> rcases hv : v with jv | cv <;>
        simp only [hu, hv, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, if_false, if_true,
          Sum.inl.injEq, reduceCtorEq, or_false, false_or] at hm hin
      · rcases hin with rfl | rfl
        · rw [hm jv rfl]; exact (m1 j jv hu hv).symm
        · exact hm j rfl
      · subst hin; rw [vr cv hv]; exact m2 j cv hu hv
      · subst hin; rw [ur cu hu]; exact m3 cu j hu hv
    · have hc : (y ∘ collapse a b) i = y (collapse a b i) := rfl
      rw [hc]
      exact H _ j (by rw [merge_collapse, mergeLab_out hin, hi])

open Classical in
/-- The number that `cp^*` at the places `a, a + 1` contributes. -/
def cpAdjCoefK (g : Fin (a + 2 + b) → ℕ ⊕ I) : ℂ :=
  if ¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧
      MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b)) then 1 else 0

/-- The adjoint of the copying tensor at two adjacent places: the two places become one and their
fibres are united; the vector is zero if they carry two different labels or have different kinds. -/
theorem lay_cpAdj_spiderK (g : Fin (a + 2 + b) → ℕ ⊕ I) :
    lay a b ((cpM I)ᴴ : Mat I 1 2) * spiderK κ τ g = cpAdjCoefK (κ := κ) τ g • spiderK κ τ (merge g) := by
  unfold cpAdjCoefK
  rw [lay_cpMH, pullOp_conjTranspose_mul]
  refine Matrix.ext fun y u => ?_
  simp only [spiderK, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hf : Fits (y ∘ collapse a b) g
  · have hk := kind_merge (κ := κ) τ g y hf
    have hm := (fits_merge g y).1 hf
    by_cases hM : MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))
    · have c1 : (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))) := ⟨hm.1, hM⟩
      rw [show (if (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))) then (1 : ℂ) else 0) = 1 from if_pos c1, one_mul]
      exact if_congr ⟨fun H => ⟨hm.2, (hk.1 H.2).2⟩, fun H => ⟨hf, hk.2 ⟨hM, H.2⟩⟩⟩ rfl rfl
    · have c1 : ¬ (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))) := fun H => hM H.2
      rw [show (if (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))) then (1 : ℂ) else 0) = 0 from if_neg c1, zero_mul,
        if_neg (fun H => hM (hk.1 H.2).1)]
  · rw [if_neg (fun H => hf H.1)]
    by_cases hc : (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b)))
    · rw [show (if (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))) then (1 : ℂ) else 0) = 1 from if_pos hc, one_mul,
        if_neg (fun H => hf ((fits_merge g y).2 ⟨hc.1, H.1⟩))]
    · rw [show (if (¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧ MergeOK (κ := κ) τ (g (q0 a b)) (g (q1 a b))) then (1 : ℂ) else 0) = 0 from if_neg hc, zero_mul]

end Rules

end SymPlGH.Paper.StepsFamilyRule
