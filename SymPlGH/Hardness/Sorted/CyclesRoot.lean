module

public import SymPlGH.Hardness.Sorted.CyclesGraph

/-!
# (Corollary 27.11): the root side of the cycle comparison

Corollary 27.11: the expansion around a simple cycle. For an even set `S` and a simple cycle `C`
of a network with factorization `Z = ∏_g L_g^{m_g}`, the coefficient of
`M_0^{m-1} M_1` (in the notation of the text: the monomial
`(m-1) e_S + e_{S △ C}` of the group `g`) in `Z` is
`m L_g[S]^{m-1} L_g[S △ C]` (`Net.Factorization.coeff_nstar`).

* `coeff_pow_two`: if in every product of a monomial of `L` with a
  monomial of `L^m` landing on `j u + l v` the first factor is `u` or
  `v`, then the coefficient of `j u + l v` in `L^{j+l}` is
  `C(j+l, j) L[u]^j L[v]^l`.
* `Net.evenSet_symmDiff`, `Net.Cycle.minimal`: even sets are closed under
  symmetric difference, and the only even subsets of a cycle are empty
  and full.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open MvPolynomial
open scoped Classical symmDiff

section Two

variable {σ K : Type} [Field K]

/-- **The coefficient of a power with two relevant monomials.** -/
theorem coeff_pow_two (L : MvPolynomial σ K) (u v : σ →₀ ℕ) (huv : u ≠ v)
    (H : ∀ m j l : ℕ, j + l = m + 1 → ∀ x y : σ →₀ ℕ, x + y = j • u + l • v → L.coeff x ≠ 0 →
      (L ^ m).coeff y ≠ 0 → (x = u ∧ 1 ≤ j) ∨ (x = v ∧ 1 ≤ l)) :
    ∀ m j l : ℕ, j + l = m →
      (L ^ m).coeff (j • u + l • v) = (m.choose j : K) * L.coeff u ^ j * L.coeff v ^ l
  | 0, j, l, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 0 := by omega
    simp
  | m + 1, j, l, h => by
    rw [pow_succ', coeff_mul]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (j • u + l • v),
        L.coeff p.1 * (L ^ m).coeff p.2 ≠ 0 →
          (p.1 = u ∧ 1 ≤ j ∧ p.2 = (j - 1) • u + l • v) ∨
            (p.1 = v ∧ 1 ≤ l ∧ p.2 = j • u + (l - 1) • v) := by
      rintro ⟨x, y⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases H m j l h x y hp (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) with
        ⟨rfl, hj⟩ | ⟨rfl, hl⟩
      · refine Or.inl ⟨rfl, hj, ?_⟩
        apply add_left_cancel (a := x)
        rw [hp, ← add_assoc, ← succ_nsmul', Nat.sub_add_cancel hj]
      · refine Or.inr ⟨rfl, hl, ?_⟩
        apply add_left_cancel (a := x)
        rw [hp, add_left_comm, ← succ_nsmul', Nat.sub_add_cancel hl]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      obtain rfl : l = m + 1 := by omega
      rw [Finset.sum_eq_single (v, 0 • u + m • v)]
      · rw [coeff_pow_two L u v huv H m 0 m (by omega)]
        simp [pow_succ]
        ring
      · intro p hp hne
        by_contra h0
        rcases hterm p hp h0 with ⟨_, h1, _⟩ | ⟨h1, _, h2⟩
        · omega
        · exact hne (Prod.ext h1 (by rw [h2]; simp))
      · intro hn
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
          simp only [zero_smul, zero_add]
          rw [succ_nsmul'])) hn
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl
      obtain rfl : j = m + 1 := by omega
      rw [Finset.sum_eq_single (u, m • u + 0 • v)]
      · rw [coeff_pow_two L u v huv H m m 0 (by omega)]
        simp [pow_succ]
        ring
      · intro p hp hne
        by_contra h0
        rcases hterm p hp h0 with ⟨h1, _, h2⟩ | ⟨_, h1, _⟩
        · exact hne (Prod.ext h1 (by rw [h2]; simp))
        · omega
      · intro hn
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
          simp only [zero_smul, add_zero]
          rw [succ_nsmul'])) hn
    rw [Finset.sum_eq_add (u, (j - 1) • u + l • v) (v, j • u + (l - 1) • v)]
    · rw [coeff_pow_two L u v huv H m (j - 1) l (by omega),
        coeff_pow_two L u v huv H m j (l - 1) (by omega)]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ', Nat.cast_add]
      ring
    · intro he
      exact huv (Prod.ext_iff.mp he).1
    · intro p hp hne
      by_contra h0
      rcases hterm p hp h0 with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
      · exact hne.1 (Prod.ext h1 h2)
      · exact hne.2 (Prod.ext h1 h2)
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
        rw [← add_assoc, ← succ_nsmul', Nat.sub_add_cancel hj])) hn
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
        rw [add_left_comm, ← succ_nsmul', Nat.sub_add_cancel hl])) hn

end Two

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable {N : Net Lk Cn V}

/-- A sum over `S ∆ T` plus twice the sum over `S ∩ T` is the sum over `S` plus the sum over `T`. -/
theorem sum_symmDiff_add (S T : Finset Lk) (f : Lk → ℕ) :
    ∑ a ∈ S ∆ T, f a + 2 * ∑ a ∈ S ∩ T, f a = ∑ a ∈ S, f a + ∑ a ∈ T, f a := by
  have h1 : S ∆ T = (S \ T) ∪ (T \ S) := rfl
  rw [h1, Finset.sum_union disjoint_sdiff_sdiff]
  have hS := Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S) (f := f)
  have hT := Finset.sum_sdiff (Finset.inter_subset_right : S ∩ T ⊆ T) (f := f)
  rw [Finset.sdiff_inter_self_left] at hS
  rw [Finset.sdiff_inter_self_right] at hT
  omega

/-- The symmetric difference of two even sets is even. -/
theorem evenSet_symmDiff {S T : Finset Lk} (hS : N.EvenSet S) (hT : N.EvenSet T) :
    N.EvenSet (S ∆ T) := by
  rw [evenSet_iff] at *
  intro x
  have h := sum_symmDiff_add S T fun a => N.ends a x
  have := Nat.even_add.mpr (iff_of_true (hS x) (hT x))
  rw [← h] at this
  exact (Nat.even_add.mp this).mpr (even_two_mul _)

/-- **The only even subsets of a cycle are empty and full.** -/
theorem Cycle.minimal (Z : N.Cycle) {T : Finset Lk} (hTC : T ⊆ Z.links) (hT : N.EvenSet T) :
    T = ∅ ∨ T = Z.links := by
  by_cases hk : Z.k = 1
  · have : Z.links = {Z.lnk ⟨0, Z.pos⟩} := by
      ext a
      simp only [Cycle.links, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨t, rfl⟩; congr; ext; have := t.2; omega
      · rintro rfl; exact ⟨_, rfl⟩
    rw [this] at hTC ⊢
    exact Finset.subset_singleton_iff.mp hTC
  have hk2 : 2 ≤ Z.k := by have := Z.pos; omega
  have hstep : ∀ s, Z.lnk s ∈ T → Z.lnk (nxt s) ∈ T := by
    intro s hs
    have hev := (N.evenSet_iff T).mp hT (Z.vtx (nxt s))
    have hsum : ∑ a ∈ T, N.ends a (Z.vtx (nxt s)) =
        ∑ a ∈ T, ((if a = Z.lnk (nxt s) then 1 else 0) + (if a = Z.lnk s then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp (hTC ha)
      rw [Z.ends_lnk]
      congr 1
      · by_cases h : s' = nxt s
        · simp [h]
        · have h' : Z.lnk s' ≠ Z.lnk (nxt s) := fun e => h (Z.lnk_inj e)
          simp [h, h']
      · by_cases h : nxt s' = nxt s
        · simp [h, Cycle.nxt_inj h]
        · have : s' ≠ s := fun e => h (e ▸ rfl)
          have h' : Z.lnk s' ≠ Z.lnk s := fun e => this (Z.lnk_inj e)
          simp [h, h']
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hev
    simp only [hs, ↓reduceIte] at hev
    by_contra hn
    simp [hn] at hev
  by_cases hne : T.Nonempty
  · right
    obtain ⟨a, ha⟩ := hne
    obtain ⟨s0, -, rfl⟩ := Finset.mem_image.mp (hTC ha)
    have hall : ∀ r : ℕ, Z.lnk ⟨(s0.val + r) % Z.k, Nat.mod_lt _ Z.pos⟩ ∈ T := by
      intro r
      induction r with
      | zero =>
        have e0 : (⟨(s0.val + 0) % Z.k, Nat.mod_lt _ Z.pos⟩ : Fin Z.k) = s0 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt s0.2])
        rw [e0]; exact ha
      | succ r ih =>
        have e1 : nxt (⟨(s0.val + r) % Z.k, Nat.mod_lt _ Z.pos⟩ : Fin Z.k) =
            ⟨(s0.val + (r + 1)) % Z.k, Nat.mod_lt _ Z.pos⟩ :=
          Fin.ext (by simp only [nxt]; rw [Nat.mod_add_mod, Nat.add_assoc])
        rw [← e1]; exact hstep _ ih
    refine Finset.Subset.antisymm hTC fun b hb => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hb
    have et : (⟨(s0.val + (t.val + Z.k - s0.val)) % Z.k, Nat.mod_lt _ Z.pos⟩ : Fin Z.k) = t :=
      Fin.ext (by
        simp only
        rw [show s0.val + (t.val + Z.k - s0.val) = t.val + Z.k by have := s0.2; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt t.2])
    rw [← et]; exact hall _
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Each link of a cycle lies in its link set. -/
theorem Cycle.lnk_mem (Z : N.Cycle) (t : Fin Z.k) : Z.lnk t ∈ Z.links :=
  Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- The monomial `M_0^{m-1} M_1` of Corollary 27.11. -/
def nstar (group : Fin e → G) (g : G) (S C : Finset Lk) : Lk × G →₀ ℕ :=
  (mult group g - 1) • eS g S + 1 • eS g (S ∆ C)

/-- The multiplicity of every group is positive. -/
theorem mult_pos {group : Fin e → G} (g : Grp group) : 0 < mult group g.1 := by
  obtain ⟨i, hi⟩ := g.2
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- For normalized constraints, every monomial in the support of a factor is the indicator of an
    even set at its group. -/
theorem Factorization.support_eq {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (g : Grp group) {x : Lk × G →₀ ℕ}
    (hx : (F.L g).coeff x ≠ 0) :
    ∃ T : Finset Lk, x = eS g.1 T ∧ N.EvenSet T := by
  have hmem : x ∈ (F.L g).support := Finsupp.mem_support_iff.mpr hx
  have hle : ∀ a h, x (a, h) ≤ if h = g.1 then 1 else 0 := by
    intro a h
    have := monomial_le_degreeOf (a, h) hmem
    split_ifs with hh
    · subst hh; exact this.trans (F.affine g a)
    · rw [F.free g a h hh] at this; exact this
  refine ⟨Finset.univ.filter fun a => x (a, g.1) ≠ 0, ?_, ?_⟩
  · ext ⟨a, h⟩
    rw [eS_apply]
    have := hle a h
    by_cases hh : h = g.1
    · subst hh
      simp only [↓reduceIte] at this
      by_cases h0 : x (a, g.1) = 0
      · simp [h0]
      · simp [h0]; omega
    · simp only [hh, ↓reduceIte] at this
      simp [hh]; omega
  · have hx' : x = eS g.1 (Finset.univ.filter fun a => x (a, g.1) ≠ 0) := by
      ext ⟨a, h⟩
      rw [eS_apply]
      have := hle a h
      by_cases hh : h = g.1
      · subst hh
        simp only [↓reduceIte] at this
        by_cases h0 : x (a, g.1) = 0
        · simp [h0]
        · simp [h0]; omega
      · simp only [hh, ↓reduceIte] at this
        simp [hh]; omega
    rw [hx'] at hx
    exact (F.coeff_ne_zero_iff hA g _).mp hx

/-- **(for Lemma 27.10), root side**: the coefficient of `M_0^{m-1} M_1` in
`Z` is `m L_g[S]^{m-1} L_g[S △ C]`. -/
theorem Factorization.coeff_nstar {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (g : Grp group) {S : Finset Lk} (hS : N.EvenSet S)
    (Z : N.Cycle) :
    (N.Z group A).coeff (nstar group g.1 S Z.links) =
      (mult group g.1 : ℂ) * (F.L g).coeff (eS g.1 S) ^ (mult group g.1 - 1) *
        (F.L g).coeff (eS g.1 (S ∆ Z.links)) := by
  set m := mult group g.1 with hm
  have hm1 : 0 < m := mult_pos g
  set C := Z.links
  have hC : C.Nonempty := ⟨_, Z.lnk_mem ⟨0, Z.pos⟩⟩
  obtain ⟨a0, ha0⟩ := hC
  rw [F.eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g), coeff_mul_of_free]
  · rw [map_prod, Finset.prod_eq_one fun h _ => by rw [map_pow, F.one, one_pow], mul_one]
    have hpow := coeff_pow_two (F.L g) (eS g.1 S) (eS g.1 (S ∆ C)) ?_ ?_ m (m - 1) 1 (by omega)
    · rw [nstar, hpow, Nat.choose_symm_of_eq_add (show m = (m - 1) + 1 by omega),
        Nat.choose_one_right, pow_one]
    · intro h
      have := congrArg (fun f => f (a0, g.1)) h
      simp only [eS_apply, and_true] at this
      by_cases ha : a0 ∈ S
      · have : a0 ∉ S ∆ C := by simp [Finset.mem_symmDiff, ha, ha0]
        simp_all
      · have : a0 ∈ S ∆ C := by simp [Finset.mem_symmDiff, ha, ha0]
        simp_all
    · intro m' j l hjl x y hxy hx hy
      obtain ⟨T, rfl, hT⟩ := F.support_eq hA g hx
      have hyb : ∀ a, y (a, g.1) ≤ m' := fun a =>
        (monomial_le_degreeOf (a, g.1) (Finsupp.mem_support_iff.mpr hy)).trans
          ((degreeOf_pow_le _ _ _).trans (by
            have := F.affine g a
            calc m' * degreeOf (a, g.1) (F.L g) ≤ m' * 1 := Nat.mul_le_mul_left _ this
              _ = m' := mul_one m'))
      have hpt : ∀ a, (if a ∈ T then 1 else 0) + y (a, g.1) =
          j * (if a ∈ S then 1 else 0) + l * (if a ∈ S ∆ C then 1 else 0) := by
        intro a
        have := congrArg (fun f => f (a, g.1)) hxy
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, eS_apply, and_true] at this
        convert this using 2
      have hoff : T ∆ S ⊆ C := by
        intro a ha
        by_contra haC
        have h := hpt a
        have hyb' := hyb a
        rcases Finset.mem_symmDiff.mp ha with ⟨haT, haS⟩ | ⟨haS, haT⟩
        · have : a ∉ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
          simp [haT, haS, this] at h
        · have : a ∈ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
          simp [haT, haS, this] at h
          omega
      rcases Z.minimal hoff (N.evenSet_symmDiff hT hS) with h0 | h0
      · have hTS : T = S := symmDiff_eq_bot.mp h0
        subst hTS
        refine Or.inl ⟨rfl, ?_⟩
        by_contra hj
        have hj0 : j = 0 := by omega
        have h := hpt a0
        have hyb' := hyb a0
        by_cases ha : a0 ∈ T
        · have : a0 ∉ T ∆ C := by simp [Finset.mem_symmDiff, ha, ha0]
          simp [ha, this, hj0] at h
        · have : a0 ∈ T ∆ C := by simp [Finset.mem_symmDiff, ha, ha0]
          simp [ha, this, hj0] at h
          omega
      · have hTS : T = S ∆ C := by
          have : T = S ∆ (S ∆ T) := by rw [symmDiff_symmDiff_cancel_left]
          rw [this, symmDiff_comm S T, h0]
        subst hTS
        refine Or.inr ⟨rfl, ?_⟩
        by_contra hl
        have hl0 : l = 0 := by omega
        have h := hpt a0
        have hyb' := hyb a0
        by_cases ha : a0 ∈ S
        · have : a0 ∉ S ∆ C := by simp [Finset.mem_symmDiff, ha, ha0]
          simp [ha, this, hl0] at h
          omega
        · have : a0 ∈ S ∆ C := by simp [Finset.mem_symmDiff, ha, ha0]
          simp [ha, this, hl0] at h
  · intro v hv
    have hv2 : v.2 = g.1 := by
      have hv' := Finsupp.mem_support_iff.mp hv
      obtain ⟨a, h⟩ := v
      simp only [nstar, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, eS_apply] at hv'
      by_contra hh
      simp [hh] at hv'
    apply Nat.le_zero.mp
    refine (degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun h hh => degreeOf_pow_le v (F.L h) _).trans ?_
    rw [Finset.sum_eq_zero fun h hh => by
      obtain ⟨a, h'⟩ := v
      simp only at hv2
      subst hv2
      rw [F.free h a g.1 (fun e => (Finset.ne_of_mem_erase hh) (Subtype.ext e.symm)), mul_zero]]

end Net

end SymPlGH.Hardness.Sorted.Cycles
