module

public import SymPlGH.Hardness.Sorted.PolynomialsNet
public import SymPlGH.Hardness.Sorted.CyclesPhase

/-!
# Linkage along a cycle

Lemmas 27.7 and 27.8, for the
networks of Lemma 27.9 in Walsh coordinates. Links in series through a
degree-two variable multiply their parameters; a cycle whose vertices,
except one variable, carry no other link evaluates to a separate factor.

* `Net.constantCoeff_Z`: `Z(0) = 1`.
* `NormalFn.exists_ratio`: a normalized constraint with all legs but two
  at zero is a diagonal tied binary with nonzero entries.
* `Net.eval_cycle`: if every link outside the cycle `Y` that meets a
  vertex of `Y` other than the variable `x_{t₀}` is evaluated at zero,
  then
  `Z(s) = Z(s with the cycle at zero) · ∏_i (1 + λ_{g_i} ∏_t s(a_t, g_i))`
  with `λ_g ≠ 0` depending only on the constraints of the cycle.
* `Net.linked_of_cycle`: two links of a cycle with at least two links are
  linked in every group. Specializing the other links of the cycle to one,
  the links meeting the cycle to zero and everything else to zero gives
  `(1 + λ_g u v)^{m_g}`, and `linked_of_eval` applies.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open MvPolynomial PlanarHom.Boolean
open SymPlGH.Hardness.Sorted
open scoped BigOperators Classical

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

/-- The sum of zero labels is zero. -/
theorem fsum_cube0 {n : ℕ} : fsum (fun _ : Fin n => (cube0 : Cube e)) = cube0 := by
  funext i
  rw [Net.fsum_apply]
  simp [cube0]

/-- A normalized constraint with all legs but `p, q` at zero is the
diagonal tied binary `∏_i (1, r_{g_i})` (Section 27, two-leg slices). -/
theorem NormalFn.exists_ratio {group : Fin e → G} {n : ℕ} {A : (Fin n → Cube e) → ℂ}
    (hA : NormalFn group n A) {p q : Fin n} (hpq : p ≠ q) :
    ∃ r : G → ℂ, (∀ g, r g ≠ 0) ∧ ∀ a b : Cube e,
      A (Function.update (Function.update (fun _ => cube0) p a) q b) =
        if b = a then ∏ i, (if a i then r (group i) else 1) else 0 := by
  obtain ⟨κ, w, -, hw, h⟩ := hA.two p q hpq (fun _ => cube0) (fun _ => isConst_cube0 group)
  have hcond : ∀ a b : Cube e, (b = cadd a (cadd (fsum (fun _ : Fin n => (cube0 : Cube e)))
      (cadd cube0 cube0))) ↔ b = a := fun a b => by
    rw [fsum_cube0, cadd_self, cadd_cube0, cadd_cube0]
  have h00 := h cube0 cube0
  rw [ite_eq_left_iff.mpr (fun h' => absurd ((hcond _ _).mpr rfl) h')] at h00
  have hupd : Function.update (Function.update (fun _ : Fin n => (cube0 : Cube e)) p cube0) q cube0 =
      fun _ => cube0 := by
    funext k
    simp only [Function.update_apply]
    split_ifs <;> rfl
  rw [hupd, hA.one] at h00
  let r : G → ℂ := fun g => if h : ∃ i, group i = g then
    w (group h.choose) true / w (group h.choose) false else 1
  have hr : ∀ i, r (group i) = w (group i) true / w (group i) false := fun i => by
    have hex : ∃ j, group j = group i := ⟨i, rfl⟩
    simp only [r, hex, ↓reduceDIte]
    rw [hex.choose_spec]
  refine ⟨r, fun g => ?_, ?_⟩
  · by_cases h : ∃ i, group i = g
    · obtain ⟨i, rfl⟩ := h
      rw [hr]
      exact div_ne_zero (hw i true) (hw i false)
    · simp only [r, h, ↓reduceDIte]
      exact one_ne_zero
  · intro a b
    rw [h a b]
    by_cases hb : b = a
    · rw [ite_eq_left_iff.mpr (fun h' => absurd ((hcond a b).mpr hb) h'), ite_eq_left_iff.mpr (fun h' => absurd hb h')]
      have hsplit : ∀ i, w (group i) (a i) =
          w (group i) false * (if a i then r (group i) else 1) := by
        intro i
        rw [hr]
        by_cases hai : a i
        · simp only [hai, ↓reduceIte]
          rw [mul_div_cancel₀ _ (hw i false)]
        · simp only [Bool.not_eq_true] at hai
          simp [hai]
      rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib, ← mul_assoc]
      have h1 : κ * ∏ i, w (group i) false = 1 := by
        rw [h00]
        rfl
      rw [h1, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd ((hcond a b).mp h') hb), ite_eq_right_iff.mpr (fun h' => absurd h' hb)]

namespace Net

variable (N : Net Lk Cn V) {group : Fin e → G}

/-- A labelling has zero degree exactly when it is zero. -/
theorem deg_eq_zero_iff (η : Lk → Cube e) : deg group η = 0 ↔ η = fun _ => cube0 := by
  constructor
  · intro h
    funext a i
    by_contra hai
    have h1 := deg_apply group η a (group i)
    rw [h, Finsupp.coe_zero, Pi.zero_apply] at h1
    have hi : i ∈ Finset.univ.filter fun j => group j = group i ∧ η a j = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [cube0] using hai
    exact (Finset.card_pos.mpr ⟨i, hi⟩).ne' h1.symm
  · rintro rfl
    simp [deg, cube0]

/-- **`Z(0) = 1`** for normalized constraints. -/
theorem constantCoeff_Z {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) : constantCoeff (N.Z group A) = 1 := by
  rw [constantCoeff_eq, coeff_Z]
  have hset : (Finset.univ.filter fun η : Lk → Cube e => deg group η = 0) = {fun _ => cube0} := by
    ext η
    simp [deg_eq_zero_iff]
  rw [hset, Finset.sum_singleton]
  have hv : N.VarOK (fun _ : Lk => (cube0 : Cube e)) := fun v i => by simp [cube0]
  simp only [wt, hv, ↓reduceIte]
  exact Finset.prod_eq_one fun c _ => (hA c).one

variable {N}

/-- The links off the cycle `Y` that meet a vertex of `Y` other than
`x_{t₀}`. -/
def Cycle.Touch (Y : N.Cycle) (t0 : Fin Y.k) (d : Lk) : Prop :=
  d ∉ Y.links ∧ ∃ t, t ≠ t0 ∧ N.Inc d (Y.vtx t)

/-- The labelling `ρ` with the label `α` on every link of the cycle. -/
def Cycle.fill (Y : N.Cycle) (α : Cube e) (ρ : Lk → Cube e) : Lk → Cube e :=
  fun b => if b ∈ Y.links then α else ρ b

/-- A link with an end at a variable is incident to it. -/
theorem inc_of_endCount {v : V} {a : Lk} (h : N.endCount v a ≠ 0) : N.Inc a (.inr v) := by
  unfold endCount at h
  unfold Inc
  by_cases h1 : N.src a = .inr v
  · exact Or.inl h1
  · by_cases h2 : N.tgt a = v
    · exact Or.inr (by rw [h2])
    · simp [h1, h2] at h

/-- At an interior variable of the cycle, consecutive links carry equal
labels. -/
theorem Cycle.step_var (Y : N.Cycle) {t0 : Fin Y.k} {η : Lk → Cube e}
    (hiso : ∀ d, Y.Touch t0 d → η d = cube0) (hV : N.VarOK η) {u : Fin Y.k}
    (hu : nxt u ≠ t0) {v : V} (hv : Y.vtx (nxt u) = .inr v) :
    η (Y.lnk u) = η (Y.lnk (nxt u)) := by
  funext i
  have heven := hV v i
  let b : Lk → ℕ := fun a => if η a i then 1 else 0
  have hsum : ∑ a, N.endCount v a * b a = b (Y.lnk u) + b (Y.lnk (nxt u)) := by
    rw [← Finset.sum_subset (Finset.subset_univ Y.links) (fun a _ ha => ?_)]
    · rw [Y.sum_links (fun a => N.endCount v a * b a)]
      have hends : ∀ t, N.endCount v (Y.lnk t) =
          (if t = nxt u then 1 else 0) + (if nxt t = nxt u then 1 else 0) := fun t => by
        rw [← ends_inr, ← hv, Y.ends_lnk]
      simp only [hends, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : ∀ t, (nxt t = nxt u) ↔ t = u := fun t => ⟨Cycle.nxt_inj, fun h => h ▸ rfl⟩
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · by_cases hc : N.endCount v a = 0
      · rw [hc, zero_mul]
      · have hinc := inc_of_endCount hc
        rw [← hv] at hinc
        have := hiso a ⟨ha, nxt u, hu, hinc⟩
        simp [b, this, cube0]
  rw [hsum] at heven
  simp only [b] at heven
  cases h1 : η (Y.lnk u) i <;> cases h2 : η (Y.lnk (nxt u)) i <;> simp_all

/-- At a constraint of the cycle, consecutive links carry equal labels. -/
theorem Cycle.step_con (Y : N.Cycle) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {t0 : Fin Y.k} {v0 : V} (h0 : Y.vtx t0 = .inr v0)
    {η : Lk → Cube e} (hiso : ∀ d, Y.Touch t0 d → η d = cube0)
    (hwt : ∀ c, A c (η ∘ N.leg c) ≠ 0) {u : Fin Y.k} {c : Cn} (hc : Y.vtx (nxt u) = .inl c) :
    η (Y.lnk u) = η (Y.lnk (nxt u)) := by
  obtain ⟨p, q, hpq, hp, hq, hr⟩ := Y.legs_at hc
  obtain ⟨r, -, hratio⟩ := (hA c).exists_ratio hpq
  have hu0 : nxt u ≠ t0 := fun h => by rw [h, h0] at hc; exact Sum.inr_ne_inl hc
  have hcomp : η ∘ N.leg c =
      Function.update (Function.update (fun _ => cube0) p (η (Y.lnk u))) q (η (Y.lnk (nxt u))) := by
    funext k
    simp only [Function.comp_apply, Function.update_apply]
    by_cases hkq : k = q
    · simp only [hkq, ↓reduceIte, hq]
    · simp only [hkq, ↓reduceIte]
      by_cases hkp : k = p
      · simp only [hkp, ↓reduceIte, hp]
      · simp only [hkp, ↓reduceIte]
        have hnot : N.leg c k ∉ Y.links := fun hm => by
          rcases hr k hm with h | h
          · exact hkp h
          · exact hkq h
        apply hiso
        refine ⟨hnot, nxt u, hu0, Or.inl ?_⟩
        rw [hc]
        exact N.src_leg c k
  have := hwt c
  rw [hcomp, hratio] at this
  by_contra hne
  exact this (by rw [ite_eq_right_iff]; intro h; exact absurd h.symm hne)

/-- Equal labels on consecutive links at every vertex but `x_{t₀}` make
the labels constant on the cycle. -/
theorem Cycle.const_of_step {β : Type} (Y : N.Cycle) {t0 : Fin Y.k} {f : Lk → β}
    (hstep : ∀ u, nxt u ≠ t0 → f (Y.lnk u) = f (Y.lnk (nxt u))) (t : Fin Y.k) :
    f (Y.lnk t) = f (Y.lnk t0) := by
  have hk := Y.pos
  have hmod : ∀ x, x < 2 * Y.k → x % Y.k = if x < Y.k then x else x - Y.k := fun x hx => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have key : ∀ m, m < Y.k → f (Y.lnk ⟨(t0.val + m) % Y.k, Nat.mod_lt _ hk⟩) = f (Y.lnk t0) := by
    intro m
    induction m with
    | zero =>
        intro _
        congr 2
        exact Fin.ext (by simp [Nat.mod_eq_of_lt t0.2])
    | succ m ih =>
        intro hm
        have hu : nxt (⟨(t0.val + m) % Y.k, Nat.mod_lt _ hk⟩ : Fin Y.k) =
            ⟨(t0.val + (m + 1)) % Y.k, Nat.mod_lt _ hk⟩ := by
          apply Fin.ext
          simp only [nxt, Nat.mod_add_mod]
          rfl
        rw [← hu, ← hstep _ ?_, ih (by omega)]
        rw [hu]
        intro h
        have h' := congrArg Fin.val h
        simp only at h'
        rw [hmod _ (by have := t0.2; omega)] at h'
        split_ifs at h' <;> omega
  have ht := key ((t.val + Y.k - t0.val) % Y.k) (Nat.mod_lt _ hk)
  convert ht using 3
  apply Fin.ext
  simp only
  rw [Nat.add_mod_mod, show t0.val + (t.val + Y.k - t0.val) = t.val + Y.k by have := t0.2; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt t.2]

/-- The tied ratios of the constraints along the cycle. -/
theorem Cycle.exists_ratios (Y : N.Cycle) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) :
    ∃ r : Fin Y.k → G → ℂ, (∀ u g, r u g ≠ 0) ∧
      (∀ u, (∀ c, Y.vtx (nxt u) ≠ .inl c) → r u = fun _ => 1) ∧
      ∀ u c, Y.vtx (nxt u) = .inl c → ∀ p q, N.leg c p = Y.lnk u → N.leg c q = Y.lnk (nxt u) →
        ∀ a b : Cube e, A c (Function.update (Function.update (fun _ => cube0) p a) q b) =
          if b = a then ∏ i, (if a i then r u (group i) else 1) else 0 := by
  have hex : ∀ u : Fin Y.k, ∃ r : G → ℂ, (∀ g, r g ≠ 0) ∧
      ((∀ c, Y.vtx (nxt u) ≠ .inl c) → r = fun _ => 1) ∧
      ∀ c, Y.vtx (nxt u) = .inl c → ∀ p q, N.leg c p = Y.lnk u → N.leg c q = Y.lnk (nxt u) →
        ∀ a b : Cube e, A c (Function.update (Function.update (fun _ => cube0) p a) q b) =
          if b = a then ∏ i, (if a i then r (group i) else 1) else 0 := by
    intro u
    cases hv : Y.vtx (nxt u) with
    | inr v =>
        refine ⟨fun _ => 1, fun _ => one_ne_zero, fun _ => rfl, fun c hc => ?_⟩
        exact absurd hc Sum.inr_ne_inl
    | inl c =>
        obtain ⟨p, q, hpq, hp, hq, -⟩ := Y.legs_at hv
        obtain ⟨r, hr0, hr⟩ := (hA c).exists_ratio hpq
        refine ⟨r, hr0, fun h => absurd rfl (h c), fun c' hc' p' q' hp' hq' => ?_⟩
        cases hc'
        rw [N.leg_inj c (hp'.trans hp.symm), N.leg_inj c (hq'.trans hq.symm)]
        exact hr
  choose r hr0 hr1 hr2 using hex
  exact ⟨r, hr0, hr1, hr2⟩

/-- **Weight of a filled labelling.** -/
theorem Cycle.wt_fill (Y : N.Cycle) {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {t0 : Fin Y.k} {v0 : V} (h0 : Y.vtx t0 = .inr v0)
    {r : Fin Y.k → G → ℂ} (hr1 : ∀ u, (∀ c, Y.vtx (nxt u) ≠ .inl c) → r u = fun _ => 1)
    (hr2 : ∀ u c, Y.vtx (nxt u) = .inl c → ∀ p q, N.leg c p = Y.lnk u →
      N.leg c q = Y.lnk (nxt u) → ∀ a b : Cube e,
        A c (Function.update (Function.update (fun _ => cube0) p a) q b) =
          if b = a then ∏ i, (if a i then r u (group i) else 1) else 0)
    {ρ : Lk → Cube e} (hρL : ∀ b ∈ Y.links, ρ b = cube0) (hρT : ∀ d, Y.Touch t0 d → ρ d = cube0)
    (α : Cube e) :
    N.wt A (Y.fill α ρ) = N.wt A ρ * ∏ i, (if α i then ∏ u, r u (group i) else 1) := by
  have hvar : N.VarOK (Y.fill α ρ) ↔ N.VarOK ρ := by
    unfold VarOK
    refine forall_congr' fun v => forall_congr' fun i => ?_
    have hC := (N.evenSet_iff Y.links).mp Y.even_set (.inr v)
    have hterm : ∀ a, N.endCount v a * (if Y.fill α ρ a i then 1 else 0) =
        N.endCount v a * (if ρ a i then 1 else 0) +
          (if a ∈ Y.links then (if α i then 1 else 0) * N.ends a (.inr v) else 0) := fun a => by
      by_cases ha : a ∈ Y.links
      · simp [Cycle.fill, ha, hρL a ha, cube0, ends_inr, mul_comm]
      · simp [Cycle.fill, ha]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, ← Finset.mul_sum, Nat.even_add]
    exact ⟨fun h => h.mpr (hC.mul_left _), fun h => iff_of_true h (hC.mul_left _)⟩
  let X : Fin Y.k → ℂ := fun u => ∏ i, (if α i then r u (group i) else 1)
  have hcon : ∀ c, A c (Y.fill α ρ ∘ N.leg c) =
      A c (ρ ∘ N.leg c) * ∏ u, (if Y.vtx (nxt u) = .inl c then X u else 1) := by
    intro c
    by_cases hc : ∃ u, Y.vtx (nxt u) = .inl c
    · obtain ⟨u, hu⟩ := hc
      obtain ⟨p, q, -, hp, hq, hpq⟩ := Y.legs_at hu
      have hu0 : nxt u ≠ t0 := fun h => by rw [h, h0] at hu; exact Sum.inr_ne_inl hu
      have hoff : ∀ k, k ≠ p → k ≠ q → N.leg c k ∉ Y.links ∧ ρ (N.leg c k) = cube0 :=
        fun k hkp hkq => by
          have hnot : N.leg c k ∉ Y.links := fun hm => by
            rcases hpq k hm with h | h
            · exact hkp h
            · exact hkq h
          refine ⟨hnot, hρT _ ⟨hnot, nxt u, hu0, Or.inl ?_⟩⟩
          rw [hu]
          exact N.src_leg c k
      have hfill : Y.fill α ρ ∘ N.leg c =
          Function.update (Function.update (fun _ => cube0) p α) q α := by
        funext k
        simp only [Function.comp_apply, Function.update_apply, Cycle.fill]
        by_cases hkq : k = q
        · simp [hkq, hq, Y.lnk_mem]
        · by_cases hkp : k = p
          · simp [hkp, hp, Y.lnk_mem]
          · simp [hkq, hkp, (hoff k hkp hkq).1, (hoff k hkp hkq).2]
      have hρc : ρ ∘ N.leg c = fun _ => cube0 := by
        funext k
        simp only [Function.comp_apply]
        by_cases hkq : k = q
        · rw [hkq, hq]; exact hρL _ (Y.lnk_mem _)
        · by_cases hkp : k = p
          · rw [hkp, hp]; exact hρL _ (Y.lnk_mem _)
          · exact (hoff k hkp hkq).2
      rw [hfill, hρc, (hA c).one, one_mul, hr2 u c hu p q hp hq α α, Finset.prod_eq_single u]
      · simp [hu, X]
      · intro w _ hw
        have : Y.vtx (nxt w) ≠ .inl c := fun h =>
          hw (Cycle.nxt_inj (Y.vtx_inj (h.trans hu.symm)))
        simp [this]
      · simp
    · push Not at hc
      have hoffc : ∀ t, Y.vtx t ≠ .inl c := fun t ht => by
        obtain ⟨u, rfl⟩ := Y.exists_pred t
        exact hc u ht
      have hfill : Y.fill α ρ ∘ N.leg c = ρ ∘ N.leg c := by
        funext k
        simp [Cycle.fill, Y.legs_off hoffc k]
      rw [hfill, Finset.prod_eq_one fun u _ => by simp [hc u], mul_one]
  have hprod : ∏ c, A c (Y.fill α ρ ∘ N.leg c) =
      (∏ c, A c (ρ ∘ N.leg c)) * ∏ i, (if α i then ∏ u, r u (group i) else 1) := by
    rw [Finset.prod_congr rfl fun c _ => hcon c, Finset.prod_mul_distrib, Finset.prod_comm]
    congr 1
    have hu : ∀ u, ∏ c, (if Y.vtx (nxt u) = .inl c then X u else 1) = X u := by
      intro u
      cases hv : Y.vtx (nxt u) with
      | inl c0 =>
          simp only [Sum.inl.injEq]
          rw [Finset.prod_ite_eq]
          simp
      | inr v =>
          have h1 := hr1 u (fun c h => Sum.inr_ne_inl (hv.symm.trans h))
          simp [X, h1]
    rw [Finset.prod_congr rfl fun u _ => hu u, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : α i <;> simp [hi]
  unfold wt
  by_cases hρ : N.VarOK ρ
  · simp only [hvar.mpr hρ, hρ, ↓reduceIte, hprod]
  · have h' : ¬ N.VarOK (Y.fill α ρ) := fun h => hρ (hvar.mp h)
    simp only [h', hρ, ↓reduceIte, zero_mul]

/-- **Monomial of a filled labelling.** -/
theorem Cycle.mono_fill (Y : N.Cycle) (s : Lk × G → ℂ) {ρ : Lk → Cube e}
    (hρL : ∀ b ∈ Y.links, ρ b = cube0) (α : Cube e) :
    (∏ b, ∏ i, (if Y.fill α ρ b i then s (b, group i) else 1)) =
      (∏ b, ∏ i, (if ρ b i then s (b, group i) else 1)) *
        ∏ i, (if α i then ∏ t, s (Y.lnk t, group i) else 1) := by
  have hterm : ∀ b, ∏ i, (if Y.fill α ρ b i then s (b, group i) else 1) =
      (∏ i, (if ρ b i then s (b, group i) else 1)) *
        (if b ∈ Y.links then ∏ i, (if α i then s (b, group i) else 1) else (1 : ℂ)) := fun b => by
    by_cases hb : b ∈ Y.links
    · simp [Cycle.fill, hb, hρL b hb, cube0]
    · simp [Cycle.fill, hb]
  rw [Finset.prod_congr rfl fun b _ => hterm b, Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.univ_inter, Cycle.links, Finset.prod_image fun _ _ _ _ h => Y.lnk_inj h]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun (i : Fin e) _ => ?_
  by_cases hi : α i <;> simp [hi]

/-- Evaluating the network polynomial sums the weights of the labellings times the parameters of
    their set bits. -/
theorem eval_Z_eq (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (y : Lk × G → ℂ) :
    eval y (N.Z group A) = ∑ η, N.wt A η * ∏ b, ∏ i, (if η b i then y (b, group i) else 1) := by
  rw [Z, map_sum]
  simp_rw [Net.eval_monomial_deg]

/-- **An isolated cycle is a separate factor** (Lemma 27.7, the criterion, in
Walsh coordinates). If every link off the cycle meeting a vertex of the
cycle other than the variable `x_{t₀}` is evaluated at zero, the value is
the value with the cycle at zero times `∏_i (1 + λ_{g_i} ∏_t s(a_t, g_i))`. -/
theorem eval_cycle {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (Y : N.Cycle) {t0 : Fin Y.k} {v0 : V}
    (h0 : Y.vtx t0 = .inr v0) :
    ∃ lam : G → ℂ, (∀ g, lam g ≠ 0) ∧ ∀ s : Lk × G → ℂ, (∀ d, Y.Touch t0 d → ∀ h, s (d, h) = 0) →
      eval s (N.Z group A) =
        eval (fun w => if w.1 ∈ Y.links then 0 else s w) (N.Z group A) *
          ∏ i, (1 + lam (group i) * ∏ t, s (Y.lnk t, group i)) := by
  obtain ⟨r, hr0, hr1, hr2⟩ := Y.exists_ratios hA
  refine ⟨fun g => ∏ u, r u g, fun g => Finset.prod_ne_zero_iff.mpr fun u _ => hr0 u g, ?_⟩
  intro s hs
  let M : (Lk → Cube e) → ℂ := fun η => ∏ b, ∏ i, (if η b i then s (b, group i) else 1)
  let F : (Lk → Cube e) → ℂ := fun η => N.wt A η * M η
  let T := Finset.univ.filter fun ρ : Lk → Cube e => ∀ b ∈ Y.links, ρ b = cube0
  let c : Cube e → ℂ := fun α =>
    ∏ i, (if α i then (∏ u, r u (group i)) * ∏ t, s (Y.lnk t, group i) else 1)
  -- a nonzero monomial vanishes on every touching link
  have hM : ∀ η, M η ≠ 0 → ∀ d, Y.Touch t0 d → η d = cube0 := by
    intro η hη d hd
    funext i
    by_contra hi
    apply hη
    refine Finset.prod_eq_zero (Finset.mem_univ d) (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    have : η d i = true := by simpa [cube0] using hi
    simp [this, hs d hd]
  -- the value with the cycle at zero
  have hrest : eval (fun w => if w.1 ∈ Y.links then 0 else s w) (N.Z group A) = ∑ ρ ∈ T, F ρ := by
    rw [eval_Z_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hT : ∀ b ∈ Y.links, η b = cube0
    · rw [show (if (∀ b ∈ Y.links, η b = cube0) then F η else 0) = F η from ite_eq_left_iff.mpr fun h => absurd hT h]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun i _ => ?_
      by_cases hb : b ∈ Y.links
      · simp [hT b hb, cube0]
      · simp [hb]
    · rw [show (if (∀ b ∈ Y.links, η b = cube0) then F η else 0) = 0 from ite_eq_right_iff.mpr fun h => absurd h hT]
      push Not at hT
      obtain ⟨b, hb, hne⟩ := hT
      obtain ⟨i, hi⟩ : ∃ i, η b i = true := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i => by simpa [cube0] using hall i)
      rw [Finset.prod_eq_zero (Finset.mem_univ b) (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [hi, hb])), mul_zero]
  -- the filled labellings exhaust the nonzero terms
  have hsum : ∑ η, F η = ∑ α, ∑ ρ ∈ T, F (Y.fill α ρ) := by
    rw [← Finset.sum_product (s := Finset.univ) (t := T) (f := fun p => F (Y.fill p.1 p.2))]
    rw [← Finset.sum_image (s := Finset.univ ×ˢ T) (g := fun p => Y.fill p.1 p.2) (f := F)]
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro η _ hη
      by_contra hF
      apply hη
      have hwt : N.wt A η ≠ 0 := left_ne_zero_of_mul hF
      have hMη : M η ≠ 0 := right_ne_zero_of_mul hF
      have hiso := hM η hMη
      have hV : N.VarOK η := by
        by_contra hV
        exact hwt (by simp [wt, hV])
      have hcon : ∀ c, A c (η ∘ N.leg c) ≠ 0 := by
        intro c hc
        apply hwt
        simp only [wt, hV, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ c) hc
      have hconst : ∀ t, η (Y.lnk t) = η (Y.lnk t0) := Y.const_of_step fun u hu => by
        cases hv : Y.vtx (nxt u) with
        | inl c => exact Y.step_con hA h0 hiso hcon hv
        | inr v => exact Y.step_var hiso hV hu hv
      refine Finset.mem_image.mpr ⟨(η (Y.lnk t0), fun b => if b ∈ Y.links then cube0 else η b),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun b hb => by simp [hb]⟩⟩, ?_⟩
      funext b
      simp only [Cycle.fill]
      by_cases hb : b ∈ Y.links
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hb
        simp [hconst t, Y.lnk_mem]
      · simp [hb]
    · intro p hp p' hp' heq
      have hpT := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      have hpT' := (Finset.mem_filter.mp (Finset.mem_product.mp hp').2).2
      have h1 : p.1 = p'.1 := by
        have := congrFun heq (Y.lnk t0)
        simpa [Cycle.fill, Y.lnk_mem] using this
      have h2 : p.2 = p'.2 := by
        funext b
        by_cases hb : b ∈ Y.links
        · rw [hpT b hb, hpT' b hb]
        · have := congrFun heq b
          simpa [Cycle.fill, hb] using this
      exact Prod.ext h1 h2
  -- each filled term factors
  have hfill : ∀ α, ∀ ρ ∈ T, F (Y.fill α ρ) = F ρ * c α := by
    intro α ρ hρ
    have hρL := (Finset.mem_filter.mp hρ).2
    by_cases hT : ∀ d, Y.Touch t0 d → ρ d = cube0
    · simp only [F, M, c]
      rw [Y.wt_fill hA h0 hr1 hr2 hρL hT α, Y.mono_fill s hρL α]
      have : (∏ i, (if α i then ∏ u, r u (group i) else 1)) *
          ∏ i, (if α i then ∏ t, s (Y.lnk t, group i) else 1) =
          ∏ i, (if α i then (∏ u, r u (group i)) * ∏ t, s (Y.lnk t, group i) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : α i <;> simp [hi]
      rw [← this]
      ring
    · push Not at hT
      obtain ⟨d, hd, hne⟩ := hT
      obtain ⟨i, hi⟩ : ∃ i, ρ d i = true := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i => by simpa [cube0] using hall i)
      have hz : ∀ η : Lk → Cube e, η d i = true → M η = 0 := fun η hη =>
        Finset.prod_eq_zero (Finset.mem_univ d) (Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [hη, hs d hd]))
      have hfd : Y.fill α ρ d i = true := by simp [Cycle.fill, hd.1, hi]
      simp only [F]
      rw [hz _ hfd, hz _ hi]
      ring
  -- assemble
  have hc : ∑ α, c α = ∏ i, (1 + (∏ u, r u (group i)) * ∏ t, s (Y.lnk t, group i)) := by
    have h1 : ∀ i, (1 + (∏ u, r u (group i)) * ∏ t, s (Y.lnk t, group i)) =
        ∑ b ∈ (Finset.univ : Finset Bool),
          (if b then (∏ u, r u (group i)) * ∏ t, s (Y.lnk t, group i) else 1) := fun i => by
      rw [Fintype.sum_bool]
      simp [add_comm]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [eval_Z_eq, show (∑ η, N.wt A η * ∏ b, ∏ i, (if η b i then s (b, group i) else 1)) =
    ∑ η, F η from rfl, hsum, hrest, ← hc, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ hρ => hfill α ρ hρ

/-- A cycle has a variable vertex. -/
theorem Cycle.exists_var (Y : N.Cycle) : ∃ t v, Y.vtx t = .inr v := by
  let t : Fin Y.k := ⟨0, Y.pos⟩
  rcases Y.joins t with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨nxt t, _, h.symm⟩
  · exact ⟨t, _, h.symm⟩

/-- **Two links of a cycle are linked** in every group in use (Lemma 27.7,
items 1–2, in Walsh coordinates). -/
theorem linked_of_cycle {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (Y : N.Cycle) {t1 t2 : Fin Y.k} (h12 : t1 ≠ t2)
    {g : G} (hg : ∃ i, group i = g) : Linked (N.Z group A) g (Y.lnk t1) (Y.lnk t2) := by
  obtain ⟨t0, v0, h0⟩ := Y.exists_var
  obtain ⟨lam, hlam, hev⟩ := eval_cycle hA Y h0
  have hl12 : Y.lnk t1 ≠ Y.lnk t2 := fun h => h12 (Y.lnk_inj h)
  have huv : (Y.lnk t1, g) ≠ (Y.lnk t2, g) := fun h => hl12 (Prod.ext_iff.mp h).1
  let s : Lk × G → ℂ := fun w =>
    if w.1 ∈ Y.links ∧ w.1 ≠ Y.lnk t1 ∧ w.1 ≠ Y.lnk t2 then 1 else 0
  have hm : 0 < fiberCount group g := by
    obtain ⟨i, hi⟩ := hg
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  refine linked_of_eval huv s (c := 1) (A := 1) (B := lam g) hm one_ne_zero one_ne_zero (hlam g)
    fun x y => ?_
  set s' := Function.update (Function.update s (Y.lnk t1, g) x) (Y.lnk t2, g) y with hs'
  have hval : ∀ b h, s' (b, h) = if b = Y.lnk t2 ∧ h = g then y else
      if b = Y.lnk t1 ∧ h = g then x else s (b, h) := fun b h => by
    simp only [hs', Function.update_apply, Prod.mk.injEq]
  have hiso : ∀ d, Y.Touch t0 d → ∀ h, s' (d, h) = 0 := by
    intro d hd h
    have h1 : d ≠ Y.lnk t1 := fun e => hd.1 (e ▸ Y.lnk_mem t1)
    have h2 : d ≠ Y.lnk t2 := fun e => hd.1 (e ▸ Y.lnk_mem t2)
    simp [hval, h1, h2, s, hd.1]
  rw [hev s' hiso]
  have hzero : (fun w : Lk × G => if w.1 ∈ Y.links then 0 else s' w) = 0 := by
    funext w
    obtain ⟨b, h⟩ := w
    by_cases hb : b ∈ Y.links
    · simp [hb]
    · have h1 : b ≠ Y.lnk t1 := fun e => hb (e ▸ Y.lnk_mem t1)
      have h2 : b ≠ Y.lnk t2 := fun e => hb (e ▸ Y.lnk_mem t2)
      simp [hb, hval, h1, h2, s]
  rw [hzero, eval_zero, N.constantCoeff_Z hA, one_mul, one_mul]
  have hcyc : ∀ h, ∏ t, s' (Y.lnk t, h) = if h = g then x * y else 0 := by
    intro h
    by_cases hh : h = g
    · subst hh
      have hterm : ∀ t, s' (Y.lnk t, h) = (if t = t1 then x else 1) * (if t = t2 then y else 1) := by
        intro t
        rw [hval]
        by_cases ht2 : t = t2
        · subst ht2
          simp [Ne.symm h12]
        · by_cases ht1 : t = t1
          · subst ht1
            simp [hl12, ht2]
          · have e1 : Y.lnk t ≠ Y.lnk t1 := fun e => ht1 (Y.lnk_inj e)
            have e2 : Y.lnk t ≠ Y.lnk t2 := fun e => ht2 (Y.lnk_inj e)
            simp [ht1, ht2, e1, e2, s, Y.lnk_mem]
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq']
      simp
    · simp only [hh, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ t1) ?_
      rw [hval]
      simp [hh, s]
  simp only [hcyc]
  have hterm : ∀ i, (1 + lam (group i) * (if group i = g then x * y else 0)) =
      if group i = g then 1 + lam g * x * y else 1 := fun i => by
    by_cases hi : group i = g
    · simp [hi, mul_assoc]
    · simp [hi]
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  rfl

end Net

end SymPlGH.Hardness.Sorted.Cycles
