module

public import SymPlGH.Paper.Section13CoordinatesSpider

/-!
# Vectors of standard form do not depend on the choice of the permutation (Theorem 13.16)

A vector of standard form is `ν s_ϖ (c_{r_1} ⊗ ⋯ ⊗ c_{r_m})`. The proof of Theorem 13.16 uses that
it does not depend on the choice of `ϖ` among the permutations that carry the groups of places to
the sets `B_j`: by (SP3) `c_r` is fixed by `s_ϖ` for every permutation of its legs, and by (SP2) the
map `s_ϖ` that exchanges two groups carries `c_r ⊗ c_{r'}` to `c_{r'} ⊗ c_r`. Here this is
`symR_spider`: `s_κ spider g = spider (g ∘ κ⁻¹)` whenever both `g` and `g ∘ κ⁻¹` are of standard
form, for every map `s` with `IsSymmetry S s`. The proof is by induction on the number of places,
taking the last place apart; it uses only the moves of the generators past wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {S : Set I}

section Preserve

theorem IsSpider.comp_mono {n n' : ℕ} {g : Fin n → ℕ ⊕ I} (hg : IsSpider S g) (φ : Fin n' → Fin n)
    (hφ : Monotone φ) : IsSpider S (g ∘ φ) :=
  ⟨fun _ _ _ hij hjk hik hl => hg.1 _ _ _ (hφ hij) (hφ hjk) hik hl, fun _ c hi => hg.2 _ c hi⟩

variable {a b : ℕ}

theorem skip_mono : Monotone (skip a b) := fun i j h => by
  have h' : i.val ≤ j.val := h
  rw [Fin.le_iff_val_le_val, skip_val, skip_val]; split_ifs <;> omega

theorem collapse_mono : Monotone (collapse a b) := fun i j h => by
  have h' : i.val ≤ j.val := h
  rw [Fin.le_iff_val_le_val, collapse_val, collapse_val]; split_ifs <;> omega

theorem expand_mono : Monotone (expand a b) := fun i j h => by
  have h' : i.val ≤ j.val := h
  rw [Fin.le_iff_val_le_val, expand_val, expand_val]; split_ifs <;> omega

theorem IsSpider.retag {g : Fin (a + 1 + b) → ℕ ⊕ I} (hg : IsSpider S g) {c : I} (hc : c ∈ S) :
    IsSpider S (retag g c) := by
  refine ⟨fun i j k hij hjk hik hl => ?_, fun i d hi => ?_⟩
  · simp only [Coordinates.retag] at hik hl ⊢
    by_cases hi : g (skip a b i) = g (pt a b)
    · rw [if_pos hi] at hl; simp at hl
    · rw [if_neg hi] at hik hl ⊢
      have hk : ¬ g (skip a b k) = g (pt a b) := fun hk => by rw [if_pos hk] at hik; rw [hik] at hl; simp at hl
      rw [if_neg hk] at hik
      have hj := hg.1 _ _ _ (skip_mono hij) (skip_mono hjk) hik hl
      rw [hj, if_neg hi]
  · simp only [Coordinates.retag] at hi
    split_ifs at hi
    · obtain rfl := Sum.inr.inj hi; exact hc
    · exact hg.2 _ d hi

theorem isLeft_of_mergeLab {u v : ℕ ⊕ I} (h : (if u.isRight then u else v).isLeft) :
    u.isLeft ∧ v.isLeft := by
  rcases u with u | u <;> rcases v with v | v <;> simp_all

theorem IsSpider.merge {g : Fin (a + 2 + b) → ℕ ⊕ I} (hg : IsSpider S g) : IsSpider S (merge g) := by
  have q01 : q0 a b ≤ q1 a b := by rw [Fin.le_iff_val_le_val]; simp [q0, q1]
  refine ⟨fun k j l hkj hjl hkl hleft => ?_, fun k d hk => ?_⟩
  · simp only [Coordinates.merge] at hkl hleft ⊢
    have hej := expand_mono hkj
    have hel := expand_mono hjl
    rcases mergeLab_eq hkl with h | ⟨hk, hl⟩
    · by_cases hin : g (expand a b k) = g (q0 a b) ∨ g (expand a b k) = g (q1 a b)
      · rw [mergeLab_in hin] at hleft
        have hlr := isLeft_of_mergeLab hleft
        have hgl : (g (expand a b k)).isLeft := by rcases hin with h' | h' <;> rw [h'] <;> simp [hlr]
        rw [hg.1 _ _ _ hej hel h hgl]
      · rw [mergeLab_out hin] at hleft
        rw [hg.1 _ _ _ hej hel h hleft]
    · rw [mergeLab_in hk] at hleft ⊢
      have hlr := isLeft_of_mergeLab hleft
      have hjin : g (expand a b j) = g (q0 a b) ∨ g (expand a b j) = g (q1 a b) := by
        by_cases hja : (expand a b j).val ≤ a
        · have hjq : expand a b j ≤ q0 a b := by rw [Fin.le_iff_val_le_val]; simpa [q0] using hja
          have hjq1 : expand a b j ≤ q1 a b := le_trans hjq q01
          rcases hk with hk | hk
          · exact Or.inl ((hg.1 _ _ _ hej hjq hk (by rw [hk]; exact hlr.1)).trans hk)
          · exact Or.inr ((hg.1 _ _ _ hej hjq1 hk (by rw [hk]; exact hlr.2)).trans hk)
        · have hjq : q1 a b ≤ expand a b j := by
            rw [Fin.le_iff_val_le_val]; simp only [q1]; omega
          have hjq0 : q0 a b ≤ expand a b j := le_trans q01 hjq
          rcases hl with hl | hl
          · exact Or.inl (hg.1 _ _ _ hjq0 hel hl.symm (by simp [hlr]))
          · exact Or.inr (hg.1 _ _ _ hjq hel hl.symm (by simp [hlr]))
      rw [mergeLab_in hjin]
  · simp only [Coordinates.merge] at hk
    by_cases hin : g (expand a b k) = g (q0 a b) ∨ g (expand a b k) = g (q1 a b)
    · rw [mergeLab_in hin] at hk
      split_ifs at hk
      · exact hg.2 _ d hk
      · exact hg.2 _ d hk
    · rw [mergeLab_out hin] at hk
      exact hg.2 _ d hk

end Preserve

section Inv

variable {s : Mat I 2 2}

theorem castOne_mul_spider {n n' : ℕ} (h : n = n') (g : Fin n → ℕ ⊕ I) :
    castOp h rfl (1 : Mat I n n) * spider g = spider (g ∘ (finCongr h).symm) := by
  subst h; simp [finCongr_refl]

/-- A bijection of places that keeps the positions is a relabelling. -/
theorem symR_spider_of_val (hs : IsSymmetry S s) {n n' : ℕ} (e : Fin n ≃ Fin n')
    (he : ∀ x, (e x).val = x.val) (g : Fin n → ℕ ⊕ I) :
    symR hs e * spider g = spider (g ∘ e.symm) := by
  have h : n = n' := Fin.equiv_iff_eq.mp ⟨e⟩
  have : e = finCongr h := Equiv.ext fun x => Fin.ext (by simp [he])
  subst this
  rw [symR_finCongr, castOne_mul_spider]

theorem sumR_refl (n m : ℕ) : sumR (Equiv.refl (Fin n)) m = Equiv.refl _ := by
  ext x; rw [sumR_val]; split_ifs <;> simp <;> omega

theorem sumR_symm {n n' : ℕ} (e : Fin n ≃ Fin n') (m : ℕ) : (sumR e m).symm = sumR e.symm m := by
  ext x
  have : (sumR e m).symm x = sumR e.symm m x := by
    rw [Equiv.symm_apply_eq, ← Equiv.trans_apply, ← sumR_trans, Equiv.symm_trans_self, sumR_refl]; rfl
  rw [this]

theorem mu_zero_val (a b : ℕ) (x : Fin (a + 0 + b)) : (mu 0 a b x).val = x.val := by
  rw [mu_val]; split_ifs <;> omega

theorem mu_zero_symm_val (a b : ℕ) (x : Fin (a + b + 0)) : ((mu 0 a b).symm x).val = x.val := by
  have := mu_zero_val a b ((mu 0 a b).symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem juxt_one_comm {p q m m' : ℕ} (X : Mat I p q) (G : Mat I m' m) :
    juxt X (1 : Mat I m' m') * juxt (1 : Mat I q q) G = juxt (1 : Mat I p p) G * juxt X (1 : Mat I m m) := by
  rw [juxt_mul, juxt_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

theorem move_inv (hs : IsSymmetry S s) {m m' : ℕ} (g : Gen S m m') (a b : ℕ) :
    symR hs (mu m' a b).symm * juxt (1 : Mat I (a + b) (a + b)) (genVal s g) =
      lay a b (genVal s g) * symR hs (mu m a b).symm := by
  have mv := move hs (genVal s g) (gen_wire hs g) a b
  calc symR hs (mu m' a b).symm * juxt (1 : Mat I (a + b) (a + b)) (genVal s g)
      = symR hs (mu m' a b).symm * (juxt (1 : Mat I (a + b) (a + b)) (genVal s g) *
          symR hs (mu m a b)) * symR hs (mu m a b).symm := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, symR_mul_symm, Matrix.mul_one]
    _ = lay a b (genVal s g) * symR hs (mu m a b).symm := by
        rw [← mv, ← Matrix.mul_assoc, symR_symm_mul, Matrix.one_mul]

theorem lay_end_eq {m m' n : ℕ} (G : Mat I m' m) : lay n 0 G = juxt (1 : Mat I n n) G := by
  simp only [lay]; rw [juxt_zero_right]

/-- The last place of a string of standard form, alone in its fibre or carrying a label. -/
theorem symR_spider_last (hs : IsSymmetry S s) {n : ℕ}
    (IH : ∀ {n'} (κ : Fin n ≃ Fin n') (g : Fin n → ℕ ⊕ I), IsSpider S g →
      IsSpider S (g ∘ κ.symm) → symR hs κ * spider g = spider (g ∘ κ.symm))
    {n' : ℕ} (κ : Fin (n + 1) ≃ Fin n') (g : Fin (n + 1) → ℕ ⊕ I) (hg : IsSpider S g)
    (hg' : IsSpider S (g ∘ κ.symm))
    (hA : (∃ c, g (Fin.last n) = Sum.inr c) ∨
      ((∀ c, g (Fin.last n) ≠ Sum.inr c) ∧ ∀ k, g k = g (Fin.last n) → k = Fin.last n)) :
    symR hs κ * spider g = spider (g ∘ κ.symm) := by
  obtain ⟨t, ht⟩ : ∃ t, t = (κ (Fin.last n)).val := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', n' = t + 1 + b' := ⟨n' - 1 - t, by have := (κ (Fin.last n)).isLt; omega⟩
  subst hb'
  have hκl : κ (Fin.last n) = pt t b' := Fin.ext (by simp [ht])
  have hlast : (pt n 0 : Fin (n + 1 + 0)) = Fin.last n := Fin.ext (by simp)
  have hκs : κ.symm (pt t b') = Fin.last n := by rw [← hκl, Equiv.symm_apply_apply]
  -- the generator at the last place
  obtain ⟨G, hG, hG'⟩ : ∃ G : Gen S 0 1,
      lay n 0 (genVal s G) * spider (g ∘ skip n 0) = spider g ∧
      lay t b' (genVal s G) * spider ((g ∘ κ.symm) ∘ skip t b') = spider (g ∘ κ.symm) := by
    rcases hA with ⟨c, hc⟩ | ⟨hu, hal⟩
    · refine ⟨Gen.basis c (hg.2 _ c hc), lay_basis_spider (a := n) (b := 0) g (by rw [hlast]; exact hc),
        lay_basis_spider _ (by simp [hκs, hc])⟩
    · refine ⟨Gen.ones, lay_ones_spider (a := n) (b := 0) g (fun k hk => ?_) (fun c => ?_),
        lay_ones_spider _ (fun k hk => ?_) (fun c => ?_)⟩
      · rw [hlast] at hk ⊢; exact hal k hk
      · rw [hlast]; exact hu c
      · simp only [Function.comp_apply, hκs] at hk
        rw [← hκl, ← hal _ hk, Equiv.apply_symm_apply]
      · simp only [Function.comp_apply, hκs]; exact hu c
  -- the decomposition of `κ`
  set χ := κ.trans (mu 1 t b') with hχ
  have hχfix : ∀ i : Fin 1, χ (Fin.natAdd n i) = Fin.natAdd (t + b') i := fun i => by
    rw [Subsingleton.elim i 0, hχ, Equiv.trans_apply,
      show (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = Fin.last n from Fin.ext (by simp), hκl]
    exact mu_blk 1 t b' 0
  set ψ := extract χ hχfix with hψ
  have hκ : κ = (sumR ψ 1).trans (mu 1 t b').symm := by
    rw [hψ, sumR_extract]; ext x; simp [hχ]
  have hfun : ((g ∘ skip n 0) ∘ ψ.symm) ∘ mu 0 t b' = (g ∘ κ.symm) ∘ skip t b' := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    apply κ.injective
    rw [Equiv.apply_symm_apply]
    conv_lhs => rw [hκ]
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    have hX : skip n 0 (ψ.symm (mu 0 t b' i)) = Fin.castAdd 1 (ψ.symm (mu 0 t b' i)) := by
      apply Fin.ext; rw [skip_val]; simp [(ψ.symm _).isLt]
    rw [hX, sumR_apply_castAdd, Equiv.apply_symm_apply]
    apply Fin.ext
    rw [mu_val, skip_val, Fin.val_castAdd, mu_zero_val]
    split_ifs <;> omega
  have hsp : IsSpider S ((g ∘ skip n 0) ∘ ψ.symm) := by
    have : (g ∘ skip n 0) ∘ ψ.symm = ((g ∘ κ.symm) ∘ skip t b') ∘ (mu 0 t b').symm := by
      rw [← hfun]; funext i; simp
    rw [this]
    refine (hg'.comp_mono _ skip_mono).comp_mono _ fun x y hxy => ?_
    rw [Fin.le_iff_val_le_val, mu_zero_symm_val, mu_zero_symm_val]; exact hxy
  calc symR hs κ * spider g = symR hs (mu 1 t b').symm * (symR hs (sumR ψ 1) *
        (juxt (1 : Mat I n n) (genVal s G) * spider (g ∘ skip n 0))) := by
        rw [← hG, lay_end_eq, hκ, symR_trans, Matrix.mul_assoc]
    _ = symR hs (mu 1 t b').symm * juxt (1 : Mat I (t + b') (t + b')) (genVal s G) *
        (symR hs ψ * spider (g ∘ skip n 0)) := by
        rw [← Matrix.mul_assoc (symR hs (sumR ψ 1)), symR_sumR, juxt_one_comm, juxt_zero_right]
        simp only [Matrix.mul_assoc]
    _ = lay t b' (genVal s G) * (symR hs (mu 0 t b').symm * spider ((g ∘ skip n 0) ∘ ψ.symm)) := by
        rw [IH ψ _ (hg.comp_mono _ skip_mono) hsp, move_inv hs G t b', Matrix.mul_assoc]
    _ = spider (g ∘ κ.symm) := by
        rw [symR_spider_of_val hs _ (mu_zero_symm_val t b'), Equiv.symm_symm, hfun, hG']

/-- The map `s` at two adjacent places of one fibre fixes a vector of standard form (SP3). -/
theorem symR_swap_adj_spider (hs : IsSymmetry S s) {n : ℕ} (p q : ℕ) (h : p + 2 + q = n)
    (g : Fin n → ℕ ⊕ I) (hg : g ⟨p, by omega⟩ = g ⟨p + 1, by omega⟩) :
    symR hs (swap (⟨p, by omega⟩ : Fin n) ⟨p + 1, by omega⟩) * spider g = spider g := by
  subst h
  have hgc : (g ∘ expand p q) ∘ collapse p q = g := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = q1 p q
    · subst hi; rw [collapse_q1, expand_pt]; exact hg
    · rw [expand_collapse i hi]
  rw [symR_swap hs p q rfl, castOp_self, ← hgc, ← lay_cp_spider, ← Matrix.mul_assoc, lay_mul,
    hs.copy]

theorem symR_swap_spider_aux (hs : IsSymmetry S s) {n : ℕ} (g : Fin n → ℕ ⊕ I) (hg : IsSpider S g) :
    ∀ (d : ℕ) (i : Fin n) (hj : i.val + d + 1 < n), g i = g ⟨i.val + d + 1, hj⟩ → (g i).isLeft →
      symR hs (swap i ⟨i.val + d + 1, hj⟩) * spider g = spider g
  | 0, i, hj, hij, _ => symR_swap_adj_spider hs i.val (n - i.val - 2) (by omega) g hij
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
    have hfs : symR hs f * spider g = spider g := by
      have := symR_swap_adj_spider hs (i.val + d + 1) (n - (i.val + d + 1) - 2) (by omega) g hjk
      simpa [hf, Nat.add_assoc] using this
    have hfs' : symR hs f⁻¹ * spider g = spider g := by
      rw [Equiv.Perm.inv_def, ← hfs, ← Matrix.mul_assoc, symR_symm_mul, Matrix.one_mul, hfs]
    rw [key, show f * swap i ⟨i.val + d + 1, by omega⟩ * f⁻¹ =
        (f⁻¹.trans (swap i ⟨i.val + d + 1, by omega⟩)).trans f from rfl, symR_trans, symR_trans,
      Matrix.mul_assoc, Matrix.mul_assoc, hfs', symR_swap_spider_aux hs g hg d i (by omega) hij' hl,
      hfs]

/-- A transposition inside one fibre fixes a vector of standard form. -/
theorem symR_swap_spider (hs : IsSymmetry S s) {n : ℕ} (g : Fin n → ℕ ⊕ I) (hg : IsSpider S g)
    (i j : Fin n) (hij : g i = g j) (hl : (g i).isLeft) :
    symR hs (swap i j) * spider g = spider g := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hj : i.val + (j.val - i.val - 1) + 1 < n := by have := j.isLt; have : i.val < j.val := h; omega
    have e : j = ⟨i.val + (j.val - i.val - 1) + 1, hj⟩ := Fin.ext (by simp; have : i.val < j.val := h; omega)
    rw [e] at hij ⊢
    exact symR_swap_spider_aux hs g hg _ i hj hij hl
  · rw [swap_self]; exact (symR_refl hs n).symm ▸ Matrix.one_mul _
  · rw [swap_comm]
    have hi : j.val + (i.val - j.val - 1) + 1 < n := by have := i.isLt; have : j.val < i.val := h; omega
    have e : i = ⟨j.val + (i.val - j.val - 1) + 1, hi⟩ := Fin.ext (by simp; have : j.val < i.val := h; omega)
    have hji : g j = g ⟨j.val + (i.val - j.val - 1) + 1, hi⟩ := by rw [← e]; exact hij.symm
    rw [e]
    exact symR_swap_spider_aux hs g hg _ j hi hji (by rw [← hij]; exact hl)

theorem sumR_two_expand {n₁ n'' : ℕ} (ψ : Fin n₁ ≃ Fin n'') (z : Fin (n₁ + 1 + 0)) :
    (sumR ψ 2 (expand n₁ 0 z)).val = (sumR ψ 1 z).val := by
  refine Fin.lastCases ?_ (fun z' => ?_) z
  · have h1 : expand n₁ 0 (Fin.last n₁) = Fin.natAdd n₁ (0 : Fin 2) := Fin.ext (by rw [expand_val]; simp)
    have h2 : (Fin.last n₁ : Fin (n₁ + 1)) = Fin.natAdd n₁ (0 : Fin 1) := Fin.ext (by simp)
    rw [h1, sumR_apply_natAdd]
    conv_rhs => rw [show (Fin.last n₁ : Fin (n₁ + 1 + 0)) = Fin.natAdd n₁ (0 : Fin 1) from h2]
    rw [sumR_apply_natAdd]; simp
  · have h1 : expand n₁ 0 (Fin.castSucc z') = Fin.castAdd 2 z' := Fin.ext (by
      rw [expand_val]; simp only [Fin.coe_castSucc, Fin.val_castAdd]; split_ifs <;> omega)
    have h2 : (Fin.castSucc z' : Fin (n₁ + 1)) = Fin.castAdd 1 z' := rfl
    rw [h1, sumR_apply_castAdd]
    conv_rhs => rw [show (Fin.castSucc z' : Fin (n₁ + 1 + 0)) = Fin.castAdd 1 z' from h2]
    rw [sumR_apply_castAdd]; simp

/-- The last two places of a string of standard form, in one fibre and carried to adjacent places
in the same order. -/
theorem symR_spider_pair (hs : IsSymmetry S s) {n₁ : ℕ}
    (IH : ∀ {n'} (κ : Fin (n₁ + 1) ≃ Fin n') (g : Fin (n₁ + 1) → ℕ ⊕ I), IsSpider S g →
      IsSpider S (g ∘ κ.symm) → symR hs κ * spider g = spider (g ∘ κ.symm))
    {x n' : ℕ} (hx : x + 1 < n') (κ : Fin (n₁ + 2) ≃ Fin n') (g : Fin (n₁ + 2) → ℕ ⊕ I)
    (hg : IsSpider S g) (hg' : IsSpider S (g ∘ κ.symm)) (hpair : g (q0 n₁ 0) = g (q1 n₁ 0))
    (hκ0 : κ (q0 n₁ 0) = ⟨x, by omega⟩) (hκ1 : κ (q1 n₁ 0) = ⟨x + 1, hx⟩) :
    symR hs κ * spider g = spider (g ∘ κ.symm) := by
  obtain ⟨b'', rfl⟩ : ∃ b'', n' = x + 2 + b'' := ⟨n' - x - 2, by omega⟩
  replace hκ0 : κ (q0 n₁ 0) = q0 x b'' := hκ0
  replace hκ1 : κ (q1 n₁ 0) = q1 x b'' := hκ1
  set g₁ : Fin (n₁ + 1 + 0) → ℕ ⊕ I := g ∘ expand n₁ 0 with hg₁
  have hgc : g₁ ∘ collapse n₁ 0 = g := by
    funext i
    simp only [hg₁, Function.comp_apply]
    by_cases hi : i = q1 n₁ 0
    · subst hi; rw [collapse_q1, expand_pt]; exact hpair
    · rw [expand_collapse i hi]
  set χ := κ.trans (mu 2 x b'') with hχ
  have hχfix : ∀ i : Fin 2, χ (Fin.natAdd n₁ i) = Fin.natAdd (x + b'') i := fun i => by
    rw [hχ, Equiv.trans_apply]
    have e : ∀ i : Fin 2, κ (Fin.natAdd n₁ i) = blk x 2 b'' i := by
      intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [show (Fin.natAdd n₁ (0 : Fin 2) : Fin (n₁ + 2)) = q0 n₁ 0 from Fin.ext (by simp [q0]), hκ0]
        exact Fin.ext (by simp [q0, blk])
      · rw [show (Fin.natAdd n₁ (1 : Fin 2) : Fin (n₁ + 2)) = q1 n₁ 0 from Fin.ext (by simp [q1]), hκ1]
        exact Fin.ext (by simp [q1, blk])
    rw [e, mu_blk]
  set ψ := extract χ hχfix with hψ
  have hκ : κ = (sumR ψ 2).trans (mu 2 x b'').symm := by
    rw [hψ, sumR_extract]; ext y; simp [hχ]
  set κ₂ := (sumR ψ 1).trans (mu 1 x b'').symm with hκ₂
  have hfun : (g₁ ∘ κ₂.symm) ∘ collapse x b'' = g ∘ κ.symm := by
    funext k
    simp only [Function.comp_apply, hg₁]
    by_cases hk : k = q1 x b''
    · subst hk
      have hl : κ₂.symm (collapse x b'' (q1 x b'')) = pt n₁ 0 := by
        rw [collapse_q1, Equiv.symm_apply_eq, hκ₂, Equiv.trans_apply, Equiv.eq_symm_apply,
          show (pt n₁ 0 : Fin (n₁ + 1 + 0)) = Fin.natAdd n₁ (0 : Fin 1) from Fin.ext (by simp),
          sumR_apply_natAdd]
        exact mu_blk 1 x b'' 0
      rw [hl, expand_pt, hpair, ← hκ1, Equiv.symm_apply_apply]
    · congr 1
      apply κ.injective
      rw [Equiv.apply_symm_apply]
      conv_lhs => rw [hκ]
      rw [Equiv.trans_apply, Equiv.symm_apply_eq]
      have hw : sumR ψ 1 (κ₂.symm (collapse x b'' k)) = mu 1 x b'' (collapse x b'' k) := by
        have := κ₂.apply_symm_apply (collapse x b'' k)
        rw [hκ₂, Equiv.trans_apply, Equiv.symm_apply_eq] at this
        exact this
      apply Fin.ext
      rw [sumR_two_expand, hw, mu_val, mu_val, collapse_val]
      have : k.val ≠ x + 1 := fun h => hk (Fin.ext h)
      split_ifs <;> omega
  have hsp : IsSpider S (g₁ ∘ κ₂.symm) := by
    have : g₁ ∘ κ₂.symm = (g ∘ κ.symm) ∘ expand x b'' := by
      rw [← hfun]; funext i; simp [collapse_expand]
    rw [this]; exact hg'.comp_mono _ expand_mono
  have hcp : genVal s (Gen.cp : Gen S 1 2) = cpM I := rfl
  calc symR hs κ * spider g
      = symR hs (mu 2 x b'').symm * (symR hs (sumR ψ 2) *
          (juxt (1 : Mat I n₁ n₁) (genVal s (Gen.cp : Gen S 1 2)) * spider g₁)) := by
        rw [hcp, ← lay_end_eq, lay_cp_spider, hgc, hκ, symR_trans, Matrix.mul_assoc]
    _ = symR hs (mu 2 x b'').symm * juxt (1 : Mat I (x + b'') (x + b'')) (genVal s (Gen.cp : Gen S 1 2)) *
          (symR hs (sumR ψ 1) * spider g₁) := by
        rw [← Matrix.mul_assoc (symR hs (sumR ψ 2)), symR_sumR, juxt_one_comm, ← symR_sumR]
        simp only [Matrix.mul_assoc]
    _ = lay x b'' (genVal s (Gen.cp : Gen S 1 2)) * (symR hs κ₂ * spider g₁) := by
        rw [move_inv hs Gen.cp x b'', hκ₂, symR_trans]
        simp only [Matrix.mul_assoc]
    _ = spider (g ∘ κ.symm) := by
        rw [IH κ₂ g₁ (hg.comp_mono _ expand_mono) hsp, hcp, lay_cp_spider, hfun]

theorem comp_swap_of_eq {n : ℕ} (g : Fin n → ℕ ⊕ I) {i j : Fin n} (h : g i = g j) :
    g ∘ swap i j = g := by
  funext z
  simp only [Function.comp_apply]
  rcases eq_or_ne z i with rfl | hi
  · rw [swap_apply_left, h]
  rcases eq_or_ne z j with rfl | hj
  · rw [swap_apply_right, h]
  · rw [swap_apply_of_ne_of_ne hi hj]

/-- **Vectors of standard form do not depend on the permutation** (SP1)–(SP3): for every map `s` with
`IsSymmetry S s` and every bijection `κ` of places, `s_κ spider g = spider (g ∘ κ⁻¹)` when `g` and
`g ∘ κ⁻¹` are of standard form. -/
theorem symR_spider (hs : IsSymmetry S s) : ∀ (n : ℕ) {n' : ℕ} (κ : Fin n ≃ Fin n')
    (g : Fin n → ℕ ⊕ I), IsSpider S g → IsSpider S (g ∘ κ.symm) →
      symR hs κ * spider g = spider (g ∘ κ.symm)
  | 0, n', κ, g, _, _ => by
    obtain rfl := Fin.equiv_iff_eq.mp ⟨κ⟩
    have : κ = Equiv.refl _ := Equiv.ext fun i => i.elim0
    subst this
    rw [symR_refl, Matrix.one_mul]; rfl
  | n + 1, n', κ, g, hg, hg' => by
    have IH : ∀ {n'} (κ : Fin n ≃ Fin n') (g : Fin n → ℕ ⊕ I), IsSpider S g →
        IsSpider S (g ∘ κ.symm) → symR hs κ * spider g = spider (g ∘ κ.symm) :=
      fun κ g hg hg' => symR_spider hs n κ g hg hg'
    by_cases hA : (∃ c, g (Fin.last n) = Sum.inr c) ∨
        ((∀ c, g (Fin.last n) ≠ Sum.inr c) ∧ ∀ k, g k = g (Fin.last n) → k = Fin.last n)
    · exact symR_spider_last hs IH κ g hg hg' hA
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
    set g' := g ∘ κ.symm with hg'def
    set t₁ := κ (q0 n₁ 0)
    set t₂ := κ (q1 n₁ 0)
    have hβ1 : g' t₁ = g (q0 n₁ 0) := by simp [hg'def, t₁]
    have hβ2 : g' t₂ = g (q0 n₁ 0) := by simp [hg'def, t₂, hpair]
    have hβl : (g (q0 n₁ 0)).isLeft := by rw [hpair, hq1]; exact hleft
    have ht12 : t₁ ≠ t₂ := fun h => by
      have := κ.injective h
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
    have hθspider : symR hs θ.symm * spider g' = spider g' := by
      rw [hθsymm, symR_trans, Matrix.mul_assoc,
        symR_swap_spider hs g' hg' u X1 (hgu.trans hgx1.symm) (by rw [hgu]; exact hβl),
        symR_swap_spider hs g' hg' t₁ X (hβ1.trans hgx.symm) (by rw [hβ1]; exact hβl)]
    set κ' := κ.trans θ
    have hκ' : κ = κ'.trans θ.symm := by ext; simp [κ']
    have hg'' : g ∘ κ'.symm = g' := by
      rw [← hθfix]; funext z; simp [κ', hg'def]
    rw [hκ', symR_trans, Matrix.mul_assoc,
      symR_spider_pair hs IH hx κ' g hg (by rw [hg'']; exact hg') hpair
        (by show θ t₁ = X; exact hθ1) (by show θ t₂ = X1; exact hθ2), hg'', hθspider]

end Inv

end SymPlGH.Paper.Coordinates
