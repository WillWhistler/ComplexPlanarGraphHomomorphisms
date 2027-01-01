module

public import SymPlGH.Hardness.Sorted.CyclesFlip

/-!
# The phase around a simple cycle (Lemma 27.10)

Lemma 27.10: the expansion around a simple cycle and the ratio of the coefficients around it. For an
even set `S`, a simple cycle
`C` and a group `g`, the coefficient of `M_0^{m-1} M_1` in the network
polynomial is, on the network side, `m` times the weight of the flip of
one bit of `G_g` around `C` (`Net.coeff_nstar_eq`), and on the root side
`m L_g[S]^{m-1} L_g[S △ C]` (`Net.Factorization.coeff_nstar`). Hence
(`Net.Factorization.cycle_relation`, the form of the ratio around a cycle used below)

  `wt(etaS g S) · L_g[S △ C] = L_g[S] · wt(etaFlip g S C i)`

for every bit `i` of `G_g`, where both weights are products over the
constraints and differ only at the constraints of the cycle.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open MvPolynomial
open scoped Classical symmDiff

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

/-- Adding the same label on the left cancels. -/
theorem cadd_cancel_left' (x c c' : Cube e) (h : cadd x c = cadd x c') : c = c' := by
  rw [← cadd_cancel_left x c, h, cadd_cancel_left]

/-- A weighted count of the xor of two bit functions plus twice that of their and is the sum of the
    two counts. -/
theorem sum_parity_xor (f : Lk → ℕ) (b d : Lk → Bool) :
    (∑ a, f a * (if xor (b a) (d a) then 1 else 0)) + 2 * ∑ a, f a * (if b a && d a then 1 else 0) =
      (∑ a, f a * (if b a then 1 else 0)) + ∑ a, f a * (if d a then 1 else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases b a <;> cases d a <;> simp [two_mul]

/-- If the xor count and one count are even, so is the other. -/
theorem even_of_parity_xor {f : Lk → ℕ} {b d : Lk → Bool}
    (h1 : Even (∑ a, f a * (if xor (b a) (d a) then 1 else 0)))
    (h2 : Even (∑ a, f a * (if b a then 1 else 0))) :
    Even (∑ a, f a * (if d a then 1 else 0)) := by
  have h := sum_parity_xor f b d
  have : Even ((∑ a, f a * (if xor (b a) (d a) then 1 else 0)) +
      2 * ∑ a, f a * (if b a && d a then 1 else 0)) := h1.add (even_two_mul _)
  rw [h] at this
  exact (Nat.even_add.mp this).mp h2

namespace Net

variable {N : Net Lk Cn V}

/-- Every position on a cycle has a predecessor. -/
theorem Cycle.exists_pred (Z : N.Cycle) (t : Fin Z.k) : ∃ s, nxt s = t := by
  refine ⟨⟨(t.val + Z.k - 1) % Z.k, Nat.mod_lt _ Z.pos⟩, Fin.ext ?_⟩
  simp only [nxt]
  rw [Nat.mod_add_mod, show t.val + Z.k - 1 + 1 = t.val + Z.k by have := Z.pos; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt t.2]

/-- A sum over the links of a cycle is a sum over its positions. -/
theorem Cycle.sum_links (Z : N.Cycle) (F : Lk → ℕ) :
    ∑ a ∈ Z.links, F a = ∑ s, F (Z.lnk s) :=
  Finset.sum_image fun _ _ _ _ h => Z.lnk_inj h

/-- A link of the cycle meeting a vertex `x_{t}` of the cycle is `a_{t-1}`
or `a_t`. -/
theorem Cycle.eq_of_ends_pos (Z : N.Cycle) {s s' : Fin Z.k}
    (h : 0 < N.ends (Z.lnk s') (Z.vtx (nxt s))) : s' = s ∨ s' = nxt s := by
  rw [Z.ends_lnk] at h
  by_cases h1 : s' = nxt s
  · exact Or.inr h1
  · by_cases h2 : nxt s' = nxt s
    · exact Or.inl (Cycle.nxt_inj h2)
    · simp [h1, h2] at h

/-- A link joining a constraint has that constraint as source. -/
theorem src_of_joins_inl {a : Lk} {x : Cn ⊕ V} {c : Cn} (h : N.Joins a x (.inl c)) :
    N.src a = .inl c := by
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 Sum.inr_ne_inl
  · exact h1

/-- A link joining from a constraint has that constraint as source. -/
theorem src_of_joins_inl' {a : Lk} {x : Cn ⊕ V} {c : Cn} (h : N.Joins a (.inl c) x) :
    N.src a = .inl c := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact absurd h2 Sum.inr_ne_inl

/-- A cycle through a constraint has length at least two. -/
theorem Cycle.two_le_of_inl (Z : N.Cycle) {t : Fin Z.k} {c : Cn} (ht : Z.vtx t = .inl c) :
    2 ≤ Z.k := by
  by_contra hk
  have hk1 : Z.k = 1 := by have := Z.pos; omega
  have ht0 : t.val = 0 := by have := t.2; omega
  have hnt : nxt t = t := Fin.ext (by simp only [nxt, hk1, Nat.mod_one]; omega)
  have := Z.joins t
  rw [hnt, ht] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd h2 Sum.inr_ne_inl

/-- **The two legs of a constraint on the cycle.** -/
theorem Cycle.legs_at (Z : N.Cycle) {s : Fin Z.k} {c : Cn} (hc : Z.vtx (nxt s) = .inl c) :
    ∃ p q : Fin (N.ar c), p ≠ q ∧ N.leg c p = Z.lnk s ∧ N.leg c q = Z.lnk (nxt s) ∧
      ∀ r, N.leg c r ∈ Z.links → r = p ∨ r = q := by
  have hk := Z.two_le_of_inl hc
  have hs := src_of_joins_inl (by rw [← hc]; exact Z.joins s)
  have hn := src_of_joins_inl' (by rw [← hc]; exact Z.joins (nxt s))
  obtain ⟨p, hp⟩ := N.leg_of_src _ c hs
  obtain ⟨q, hq⟩ := N.leg_of_src _ c hn
  refine ⟨p, q, fun h => ?_, hp, hq, fun r hr => ?_⟩
  · subst h
    exact Cycle.nxt_ne hk s (Z.lnk_inj (hq.symm.trans hp))
  · obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp hr
    have hsrc : N.src (Z.lnk s') = .inl c := by rw [hs']; exact N.src_leg c r
    have hpos : 0 < N.ends (Z.lnk s') (Z.vtx (nxt s)) := by
      rw [hc]; simp [ends, hsrc]
    rcases Z.eq_of_ends_pos hpos with rfl | rfl
    · exact Or.inl (N.leg_inj c (hs'.symm.trans hp.symm))
    · exact Or.inr (N.leg_inj c (hs'.symm.trans hq.symm))

/-- A constraint off the cycle has no leg on it. -/
theorem Cycle.legs_off (Z : N.Cycle) {c : Cn} (hc : ∀ t, Z.vtx t ≠ .inl c) (r : Fin (N.ar c)) :
    N.leg c r ∉ Z.links := by
  intro hr
  obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp hr
  have hsrc : N.src (Z.lnk s') = .inl c := by rw [hs']; exact N.src_leg c r
  rcases Z.joins s' with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hc s' (h1.symm.trans hsrc)
  · exact hc (nxt s') (h1.symm.trans hsrc)

/-- **The flip of one bit around an even cycle keeps the labels summing to
zero at every variable.** -/
theorem varOK_etaFlip (group : Fin e → G) {g : G} (hg : ∃ i, group i = g) {S : Finset Lk}
    (hS : N.EvenSet S) (Z : N.Cycle) (i : Fin e) :
    N.VarOK (etaFlip group g S Z.links i) := by
  intro v j
  have h2 := (N.varOK_etaS_iff group hg S).mpr hS.2 v j
  have hδ : Even (∑ a, N.endCount v a *
      (if (if a ∈ Z.links then decide (j = i) else false) then 1 else 0)) := by
    have hC := ((N.evenSet_iff Z.links).mp Z.even_set (.inr v))
    by_cases hji : j = i
    · have hfun : ∀ a, N.endCount v a *
          (if (if a ∈ Z.links then decide (j = i) else false) then 1 else 0) =
            if a ∈ Z.links then N.ends a (.inr v) else 0 := fun a => by
        by_cases ha : a ∈ Z.links <;> simp [ha, hji, ends_inr]
      rw [Finset.sum_congr rfl fun a _ => hfun a, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact hC
    · simp [hji]
  have hx : ∀ a, (etaFlip group g S Z.links i a j) =
      xor (etaS group g S a j) (if a ∈ Z.links then decide (j = i) else false) := fun a => by
    by_cases ha : a ∈ Z.links
    · simp [etaFlip, ha, bitInd]
    · simp [etaFlip, ha]
  simp only [hx]
  have h := sum_parity_xor (fun a => N.endCount v a) (fun a => etaS group g S a j)
    (fun a => if a ∈ Z.links then decide (j = i) else false)
  have := h2.add hδ
  rw [← h] at this
  exact (Nat.even_add.mp this).mpr (even_two_mul _)

/-- Every entry of a full-group labelling is constant. -/
theorem isConst_etaS (group : Fin e → G) (g : G) (S : Finset Lk) (a : Lk) :
    IsConst group (etaS group g S a) := by
  unfold etaS
  split_ifs
  · exact isConst_groupInd group g
  · exact isConst_cube0 group

/-- A labelling of nonzero weight has nonzero constraint values. -/
theorem wt_ne_zero_factor {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} {η : Lk → Cube e}
    (h : N.wt A η ≠ 0) (c : Cn) : A c (η ∘ N.leg c) ≠ 0 := by
  unfold wt at h
  split_ifs at h with hv
  · exact (Finset.prod_ne_zero_iff.mp h) c (Finset.mem_univ c)
  · exact absurd rfl h

/-- A labelling of nonzero weight is admissible. -/
theorem varOK_of_wt_ne_zero {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} {η : Lk → Cube e}
    (h : N.wt A η ≠ 0) : N.VarOK η := by
  unfold wt at h
  split_ifs at h with hv
  · exact hv
  · exact absurd rfl h

/-- At a constraint of the cycle, a labelling flipped on the links of the
cycle is the starting tuple flipped at the two legs of the cycle. -/
theorem Cycle.comp_leg (Z : N.Cycle) {s : Fin Z.k} {c : Cn} {p q : Fin (N.ar c)} (hpq : p ≠ q)
    (hp : N.leg c p = Z.lnk s) (hq : N.leg c q = Z.lnk (nxt s))
    (hr : ∀ r, N.leg c r ∈ Z.links → r = p ∨ r = q) {η₀ η : Lk → Cube e} (ι : Lk → Fin e)
    (hoff : ∀ a, a ∉ Z.links → η a = η₀ a)
    (hon : ∀ a, a ∈ Z.links → η a = cadd (η₀ a) (bitInd (ι a))) :
    η ∘ N.leg c = Function.update (Function.update (η₀ ∘ N.leg c) p
      (cadd (η₀ (N.leg c p)) (bitInd (ι (Z.lnk s))))) q
        (cadd (η₀ (N.leg c q)) (bitInd (ι (Z.lnk (nxt s))))) := by
  funext r
  by_cases hrq : r = q
  · subst hrq
    rw [Function.update_self, Function.comp_apply, hon _ (by rw [hq]; exact Z.lnk_mem _), hq]
  · rw [Function.update_of_ne hrq]
    by_cases hrp : r = p
    · subst hrp
      rw [Function.update_self, Function.comp_apply, hon _ (by rw [hp]; exact Z.lnk_mem _), hp]
    · rw [Function.update_of_ne hrp, Function.comp_apply, Function.comp_apply, hoff]
      intro hm
      rcases hr r hm with h | h
      · exact hrp h
      · exact hrq h

/-- **The bits flipped around the cycle agree** (Corollary 27.11: at a variable
by the parity of the labels, at a constraint by the two-leg slice). -/
theorem flip_step (group : Fin e → G) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {g : G} (hg : ∃ i, group i = g) {S : Finset Lk}
    (hS : N.EvenSet S) (Z : N.Cycle) {η : Lk → Cube e} (ι : Lk → Fin e)
    (hoff : ∀ a, a ∉ Z.links → η a = etaS group g S a)
    (hon : ∀ a, a ∈ Z.links → η a = cadd (etaS group g S a) (bitInd (ι a)))
    (hwt : N.wt A η ≠ 0) (s : Fin Z.k) :
    ι (Z.lnk s) = ι (Z.lnk (nxt s)) := by
  have hS0 : N.wt A (etaS group g S) ≠ 0 := (N.wt_etaS_ne_zero_iff group hA hg S).mpr hS
  rcases hx : Z.vtx (nxt s) with c | v
  · obtain ⟨p, q, hpq, hp, hq, hr⟩ := Z.legs_at hx
    have hcomp := Z.comp_leg hpq hp hq hr ι hoff hon
    have h1 := wt_ne_zero_factor hwt c
    rw [hcomp] at h1
    have := (hA c).flip_eq (fun k => isConst_etaS group g S _) (wt_ne_zero_factor hS0 c) hpq _ _ h1
    exact bitInd_inj this
  · set j := ι (Z.lnk s)
    have h1 := varOK_of_wt_ne_zero hwt v j
    have h2 := (N.varOK_etaS_iff group hg S).mpr hS.2 v j
    have hx' : ∀ a, η a j = xor (etaS group g S a j)
        (if a ∈ Z.links then decide (j = ι a) else false) := fun a => by
      by_cases ha : a ∈ Z.links
      · rw [hon a ha]; simp [ha, bitInd]
      · rw [hoff a ha]; simp [ha]
    simp only [hx'] at h1
    have h3 := even_of_parity_xor h1 h2
    have hsum : (∑ a, N.endCount v a *
        (if (if a ∈ Z.links then decide (j = ι a) else false) then 1 else 0)) =
        (if j = ι (Z.lnk (nxt s)) then 1 else 0) + (if j = ι (Z.lnk s) then 1 else 0) := by
      have hfun : ∀ a, N.endCount v a *
          (if (if a ∈ Z.links then decide (j = ι a) else false) then 1 else 0) =
            if a ∈ Z.links then N.ends a (Z.vtx (nxt s)) * (if j = ι a then 1 else 0) else 0 :=
        fun a => by
          rw [hx]
          by_cases ha : a ∈ Z.links <;> simp [ha, ends_inr]
      rw [Finset.sum_congr rfl fun a _ => hfun a, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Z.sum_links]
      simp only [Z.ends_lnk, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (nxt s) (fun b _ hb => by simp [hb]) (by simp)]
        simp
      · rw [Finset.sum_eq_single s (fun b _ hb => by
          have : nxt b ≠ nxt s := fun h => hb (Cycle.nxt_inj h)
          simp [this]) (by simp)]
        simp
    rw [hsum] at h3
    simp only [j, ↓reduceIte] at h3
    by_contra hne
    have : ¬ ι (Z.lnk s) = ι (Z.lnk (nxt s)) := hne
    simp [this] at h3

/-- For normalized constraints, the flip phase is constant along a cycle. -/
theorem flip_const (group : Fin e → G) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {g : G} (hg : ∃ i, group i = g) {S : Finset Lk}
    (hS : N.EvenSet S) (Z : N.Cycle) {η : Lk → Cube e} (ι : Lk → Fin e)
    (hoff : ∀ a, a ∉ Z.links → η a = etaS group g S a)
    (hon : ∀ a, a ∈ Z.links → η a = cadd (etaS group g S a) (bitInd (ι a)))
    (hwt : N.wt A η ≠ 0) (s : Fin Z.k) :
    ι (Z.lnk s) = ι (Z.lnk ⟨0, Z.pos⟩) := by
  by_cases hk : Z.k = 1
  · congr; ext; have := s.2; omega
  have hall : ∀ r (hr : r < Z.k), ι (Z.lnk ⟨r, hr⟩) = ι (Z.lnk ⟨0, Z.pos⟩) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [← ih (by omega)]
      have hn : nxt (⟨r, by omega⟩ : Fin Z.k) = ⟨r + 1, hr⟩ :=
        Fin.ext (by simp only [nxt]; exact Nat.mod_eq_of_lt hr)
      rw [← hn]
      exact (flip_step group hA hg hS Z ι hoff hon hwt _).symm
  exact hall s.val s.2

/-- **Every flip of one bit of `G_g` around the cycle has the same weight.** -/
theorem wt_etaFlip_eq (group : Fin e → G) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {g : G} (hg : ∃ i, group i = g) {S : Finset Lk}
    (hS : N.EvenSet S) (Z : N.Cycle) {i i' : Fin e} (hi : group i = g) (hi' : group i' = g) :
    N.wt A (etaFlip group g S Z.links i) = N.wt A (etaFlip group g S Z.links i') := by
  have hv := N.varOK_etaFlip group hg hS Z i
  have hv' := N.varOK_etaFlip group hg hS Z i'
  simp only [wt, hv, hv', ↓reduceIte]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hoff : ∀ i₀ : Fin e, ∀ a, a ∉ Z.links →
      etaFlip group g S Z.links i₀ a = etaS group g S a := fun i₀ a ha => by simp [etaFlip, ha]
  have hon : ∀ i₀ : Fin e, ∀ a, a ∈ Z.links →
      etaFlip group g S Z.links i₀ a = cadd (etaS group g S a) (bitInd ((fun _ => i₀) a)) :=
    fun i₀ a ha => by simp [etaFlip, ha]
  by_cases hc : ∃ t, Z.vtx t = .inl c
  · obtain ⟨t, ht⟩ := hc
    obtain ⟨s, rfl⟩ := Z.exists_pred t
    obtain ⟨p, q, hpq, hp, hq, hr⟩ := Z.legs_at ht
    rw [Z.comp_leg hpq hp hq hr _ (hoff i) (hon i), Z.comp_leg hpq hp hq hr _ (hoff i') (hon i')]
    exact (hA c).flip_same (fun k => isConst_etaS group g S _) hpq (hi.trans hi'.symm)
  · push Not at hc
    have h1 : etaFlip group g S Z.links i ∘ N.leg c = etaS group g S ∘ N.leg c :=
      funext fun r => hoff i _ (Z.legs_off hc r)
    have h2 : etaFlip group g S Z.links i' ∘ N.leg c = etaS group g S ∘ N.leg c :=
      funext fun r => hoff i' _ (Z.legs_off hc r)
    rw [h1, h2]

/-- **(Corollary 27.11), network side**: the coefficient of `M_0^{m-1} M_1` is
`m` times the weight of the flip of one bit of `G_g` around the cycle. -/
theorem coeff_nstar_eq (group : Fin e → G) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {g : G} (hg : ∃ i, group i = g) {S : Finset Lk}
    (hS : N.EvenSet S) (Z : N.Cycle) {i₀ : Fin e} (hi₀ : group i₀ = g) :
    (N.Z group A).coeff (nstar group g S Z.links) =
      (mult group g : ℂ) * N.wt A (etaFlip group g S Z.links i₀) := by
  set Gg := Finset.univ.filter fun i => group i = g
  set I := Gg.image (etaFlip group g S Z.links)
  have a0mem := Z.lnk_mem ⟨0, Z.pos⟩
  have hinj : ∀ i ∈ Gg, ∀ i' ∈ Gg, etaFlip group g S Z.links i = etaFlip group g S Z.links i' →
      i = i' := by
    intro i _ i' _ h
    have := congrFun h (Z.lnk ⟨0, Z.pos⟩)
    simp only [etaFlip, a0mem, ↓reduceIte] at this
    exact bitInd_inj (cadd_cancel_left' _ _ _ this)
  rw [coeff_Z, ← Finset.sum_subset (s₁ := I)]
  · rw [Finset.sum_image hinj, Finset.sum_congr rfl fun i hi =>
      wt_etaFlip_eq group hA hg hS Z (Finset.mem_filter.mp hi).2 hi₀]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro η hη
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hη
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, deg_etaFlip group hg S Z.links
      (Finset.mem_filter.mp hi).2⟩
  · intro η hη hnI
    by_contra hwt
    obtain ⟨hoff, hon⟩ := deg_eq_nstar group hg (Finset.mem_filter.mp hη).2
    have : Nonempty (Fin e) := ⟨i₀⟩
    choose! ι hι using hon
    have hon' : ∀ a, a ∈ Z.links → η a = cadd (etaS group g S a) (bitInd (ι a)) :=
      fun a ha => (hι a ha).2
    have hconst := flip_const group hA hg hS Z ι hoff hon' hwt
    apply hnI
    refine Finset.mem_image.mpr ⟨ι (Z.lnk ⟨0, Z.pos⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hι _ a0mem).1⟩, funext fun a => ?_⟩
    by_cases ha : a ∈ Z.links
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ha
      simp only [etaFlip, ha, ↓reduceIte]
      rw [hon' _ ha, hconst s]
    · simp only [etaFlip, ha, ↓reduceIte]
      rw [hoff a ha]

/-- **(Lemma 27.10)**: around a simple cycle `C`,
`wt(etaS g S) · L_g[S △ C] = L_g[S] · wt(etaFlip g S C i)`. -/
theorem Factorization.cycle_relation {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (g : Grp group) {S : Finset Lk} (hS : N.EvenSet S)
    (Z : N.Cycle) {i : Fin e} (hi : group i = g.1) :
    N.wt A (etaS group g.1 S) * (F.L g).coeff (eS g.1 (S ∆ Z.links)) =
      (F.L g).coeff (eS g.1 S) * N.wt A (etaFlip group g.1 S Z.links i) := by
  have h1 := F.coeff_nstar hA g hS Z
  rw [coeff_nstar_eq group hA g.2 hS Z hi] at h1
  have hm := mult_pos g
  have hm0 : (mult group g.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2 : (F.L g).coeff (eS g.1 S) ^ (mult group g.1 - 1) *
      (F.L g).coeff (eS g.1 (S ∆ Z.links)) = N.wt A (etaFlip group g.1 S Z.links i) := by
    apply mul_left_cancel₀ hm0
    rw [← mul_assoc, ← h1]
  rw [← F.coeff_pow_eq g S, ← h2]
  obtain ⟨m', hm'⟩ : ∃ m', mult group g.1 = m' + 1 := ⟨mult group g.1 - 1, by omega⟩
  rw [hm', Nat.add_sub_cancel, pow_succ]
  ring

end Net

end SymPlGH.Hardness.Sorted.Cycles
