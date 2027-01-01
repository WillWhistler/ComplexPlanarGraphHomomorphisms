module

public import SymPlGH.Evaluation.Odd.Record.KernelLists

/-!
# The kernel of two partial overlaps as a sum over eight letter lists

Lemma 15.23 and Theorem 15.22.

For two pairs on words of one length whose second block lists cover the same positions (the earlier caps) and a
window `Y` off these positions on which the two words agree, the positions split into the covered positions (class
`0`), the window (class `1`) and the other positions (class `2`). The partial overlap of a pair at a letter list sums
over the letters of class `0` (`bpoL_eq`); the pairing along the window sums over the letters of class `1` (`kpL_eq`);
and the kernel of the two fibre states, `fibreKernelC`, is a positive count times the sum over eight letter lists of
the product of four summands of partial overlaps (`fibreKernelC_eq_kernelQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap Koszul KernelSign
open scoped BigOperators

variable {S : SiteAlphabet} {cls : ℕ → Fin 3} {n : ℕ}

/-- **Two letter lists agree at the positions of class `k`** exactly when the letters of class `k` agree. -/
theorem agree_class_iff (a : Fin 3 → List ℕ) (k : Fin 3) (ha : (a k).length = (idxK cls n k).length)
    (l : List ℕ) :
    (∀ p < n, cls p = k → (mrgL cls n a).getD p 0 = l.getD p 0) ↔ a k = selL cls n k l := by
  constructor
  · intro h
    apply List.ext_getElem
    · rw [ha, length_selL]
    · intro i h1 h2
      have hi : i < (idxK cls n k).length := by rwa [ha] at h1
      have hp := getElem_idxK hi
      rw [getElem_selL, ← h _ hp.1 hp.2, getD_mrgL a hp.1, hp.2, rankK_getElem hi, List.getD_eq_getElem _ _ h1]
  · intro h p hp hk
    subst hk
    rw [getD_mrgL a hp, h, List.getD_eq_getElem _ _ (by rw [length_selL]; exact rankK_lt hp), getElem_selL]
    simp only [getElem_rankK hp]

/-- Two merged letter lists agree at the positions of class `k` exactly when their letters of class `k` agree. -/
theorem agree_class_iff' (a a' : Fin 3 → List ℕ) (k : Fin 3) (ha : (a k).length = (idxK cls n k).length)
    (ha' : (a' k).length = (idxK cls n k).length) :
    (∀ p < n, cls p = k → (mrgL cls n a).getD p 0 = (mrgL cls n a').getD p 0) ↔ a k = a' k := by
  rw [agree_class_iff a k ha, selL_mrgL a' k ha']

/-- A valid letter list of the selected word at class `k` has as many entries as the class-`k` positions. -/
theorem length_of_mem_validLists {u : List (Fin S.types)} (hu : u.length = n) {k : Fin 3} {c : List ℕ}
    (hc : c ∈ Factor.validLists (selW cls n k u)) : c.length = (idxK cls n k).length := by
  rw [((Factor.mem_validLists _ _).mp hc).1, length_selW k hu]

/-! ### The classes of the kernel test -/

/-- **The classes of the positions of the kernel test**: the covered positions (`0`), the window (`1`), the other
positions (`2`). -/
def kcls (cov Y : List ℕ) (p : ℕ) : Fin 3 := if p ∈ cov then 0 else if p ∈ Y then 1 else 2

/-- A position is of class `0` exactly when it is covered. -/
theorem kcls_eq_zero {cov Y : List ℕ} {p : ℕ} : kcls cov Y p = 0 ↔ p ∈ cov := by
  unfold kcls; split_ifs <;> simp_all

/-- A position is of class `1` exactly when it is uncovered and in the window. -/
theorem kcls_eq_one {cov Y : List ℕ} {p : ℕ} : kcls cov Y p = 1 ↔ p ∉ cov ∧ p ∈ Y := by
  unfold kcls; split_ifs <;> simp_all

/-- A position is of class `2` exactly when it is neither covered nor in the window. -/
theorem kcls_eq_two {cov Y : List ℕ} {p : ℕ} : kcls cov Y p = 2 ↔ p ∉ cov ∧ p ∉ Y := by
  unfold kcls; split_ifs <;> simp_all

variable {m : ℕ} (cf : Fin m → List ℕ → ℂ) (cov Y : List ℕ) {D : List ℕ}

/-- An element of `Fin 3` other than `0` is `1` or `2`. -/
theorem fin3_ne_zero {k : Fin 3} : k ≠ 0 ↔ k = 1 ∨ k = 2 := by fin_cases k <;> simp

/-- An element of `Fin 3` other than `1` is `0` or `2`. -/
theorem fin3_ne_one {k : Fin 3} : k ≠ 1 ↔ k = 0 ∨ k = 2 := by fin_cases k <;> simp

/-- Agreement off the covered positions of two letter lists, one merged, is agreement of their letters of classes
`1` and `2`. -/
theorem agreeOffL_cov_iff (hcov' : ∀ p, p ∈ D ↔ p ∈ cov) (a : Fin 3 → List ℕ)
    (h₁ : (a 1).length = (idxK (kcls cov Y) n 1).length) (h₂ : (a 2).length = (idxK (kcls cov Y) n 2).length)
    (l : List ℕ) :
    AgreeOffL n D (mrgL (kcls cov Y) n a) l ↔ a 1 = selL (kcls cov Y) n 1 l ∧ a 2 = selL (kcls cov Y) n 2 l := by
  rw [← agree_class_iff a 1 h₁, ← agree_class_iff a 2 h₂]
  unfold AgreeOffL
  constructor
  · intro h
    exact ⟨fun p hp hk => h p hp fun hD => by rw [hcov'] at hD; exact absurd (kcls_eq_zero.mpr hD) (by rw [hk]; decide),
      fun p hp hk => h p hp fun hD => by rw [hcov'] at hD; exact absurd (kcls_eq_zero.mpr hD) (by rw [hk]; decide)⟩
  · rintro ⟨h1, h2⟩ p hp hD
    have hk : kcls cov Y p ≠ 0 := fun hk => hD ((hcov' p).mpr (kcls_eq_zero.mp hk))
    rcases fin3_ne_zero.mp hk with hk | hk
    · exact h1 p hp hk
    · exact h2 p hp hk

/-- **The partial overlap at a letter list sums over the letters of the covered positions.** -/
theorem bpoL_eq (raw : RawProductPair S m) (hn : raw.1.length = n) (hcov : ∀ p, p ∈ positions raw.2.2 ↔ p ∈ cov)
    {l : List ℕ} (hl : l ∈ Factor.validLists raw.1) :
    bpoL cf raw l = ∑ c ∈ Factor.validLists (selW (kcls cov Y) n 0 raw.1),
      gL cf raw (mrgL (kcls cov Y) n ![c, selL (kcls cov Y) n 1 l, selL (kcls cov Y) n 2 l]) := by
  classical
  unfold bpoL
  rw [hn, sum_three (cls := kcls cov Y) hn]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  have hl₁ := selL_mem (cls := kcls cov Y) hn hl 1
  have hl₂ := selL_mem (cls := kcls cov Y) hn hl 2
  have key : ∀ a₁ ∈ Factor.validLists (selW (kcls cov Y) n 1 raw.1), ∀ a₂ ∈ Factor.validLists (selW (kcls cov Y) n 2 raw.1),
      (AgreeOffL n (positions raw.2.2) (mrgL (kcls cov Y) n ![a₀, a₁, a₂]) l ↔
        a₁ = selL (kcls cov Y) n 1 l ∧ a₂ = selL (kcls cov Y) n 2 l) := fun a₁ h₁ a₂ h₂ =>
    agreeOffL_cov_iff cov Y hcov _ (length_of_mem_validLists hn h₁) (length_of_mem_validLists hn h₂) l
  rw [Finset.sum_eq_single (selL (kcls cov Y) n 1 l) (fun b hb hne => Finset.sum_eq_zero fun a₂ h₂ =>
    ite_eq_right fun hA => hne ((key b hb a₂ h₂).mp hA).1) (fun h => absurd hl₁ h)]
  rw [Finset.sum_eq_single (selL (kcls cov Y) n 2 l) (fun b hb hne =>
    ite_eq_right fun hA => hne ((key _ hl₁ b hb).mp hA).2) (fun h => absurd hl₂ h)]
  rw [ite_eq_left ((key _ hl₁ _ hl₂).mpr ⟨rfl, rfl⟩)]

/-- When the window avoids the covered positions, a position is of class `1` exactly when it lies in the window. -/
theorem kcls_one_iff (hYcov : ∀ p ∈ Y, p ∉ cov) {p : ℕ} : kcls cov Y p = 1 ↔ p ∈ Y :=
  kcls_eq_one.trans ⟨fun h => h.2, fun h => ⟨hYcov p h, h⟩⟩

/-- Agreement off the window of a merged letter list is agreement of its letters of classes `0` and `2`. -/
theorem agreeOffL_win_iff (hYcov : ∀ p ∈ Y, p ∉ cov) (a : Fin 3 → List ℕ)
    (h₀ : (a 0).length = (idxK (kcls cov Y) n 0).length) (h₂ : (a 2).length = (idxK (kcls cov Y) n 2).length)
    (l : List ℕ) :
    AgreeOffL n Y (mrgL (kcls cov Y) n a) l ↔ a 0 = selL (kcls cov Y) n 0 l ∧ a 2 = selL (kcls cov Y) n 2 l := by
  rw [← agree_class_iff a 0 h₀, ← agree_class_iff a 2 h₂]
  unfold AgreeOffL
  constructor
  · intro h
    exact ⟨fun p hp hk => h p hp fun hY => by
        have := (kcls_one_iff cov Y hYcov).mpr hY; rw [hk] at this; exact absurd this (by decide),
      fun p hp hk => h p hp fun hY => by
        have := (kcls_one_iff cov Y hYcov).mpr hY; rw [hk] at this; exact absurd this (by decide)⟩
  · rintro ⟨h0, h2⟩ p hp hY
    have hk : kcls cov Y p ≠ 1 := fun hk => hY ((kcls_one_iff cov Y hYcov).mp hk)
    rcases fin3_ne_one.mp hk with hk | hk
    · exact h0 p hp hk
    · exact h2 p hp hk

/-- Agreement on the window of two merged letter lists is agreement of their letters of class `1`. -/
theorem agree_win_iff (hY : ∀ p ∈ Y, p < n) (hYcov : ∀ p ∈ Y, p ∉ cov) (a a' : Fin 3 → List ℕ)
    (h₁ : (a 1).length = (idxK (kcls cov Y) n 1).length) (h₁' : (a' 1).length = (idxK (kcls cov Y) n 1).length) :
    (∀ p ∈ Y, (mrgL (kcls cov Y) n a).getD p 0 = (mrgL (kcls cov Y) n a').getD p 0) ↔ a 1 = a' 1 := by
  rw [← agree_class_iff' a a' 1 h₁ h₁']
  constructor
  · intro h p _ hk
    exact h p ((kcls_one_iff cov Y hYcov).mp hk)
  · intro h p hp
    exact h p (hY p hp) ((kcls_one_iff cov Y hYcov).mpr hp)

/-- Six sums collapsing to one under a condition fixing five of their variables. -/
theorem collapse6 {α M : Type} [AddCommMonoid M] [DecidableEq α] {A₀ A₁ A₂ B₀ B₁ B₂ : Finset α} {s₀ s₂ t₀ t₂ : α}
    (h₀ : s₀ ∈ A₀) (h₂ : s₂ ∈ A₂) (h₀' : t₀ ∈ B₀) (h₂' : t₂ ∈ B₂) (h₁ : A₁ ⊆ B₁)
    (F : α → α → α → α → α → α → M) :
    (∑ a₀ ∈ A₀, ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ∑ b₀ ∈ B₀, ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
      if (a₀ = s₀ ∧ a₂ = s₂) ∧ (b₀ = t₀ ∧ b₂ = t₂) ∧ a₁ = b₁ then F a₀ a₁ a₂ b₀ b₁ b₂ else 0) =
      ∑ a₁ ∈ A₁, F s₀ a₁ s₂ t₀ a₁ t₂ := by
  rw [Finset.sum_eq_single s₀ (fun a₀ _ hne => Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ =>
    Finset.sum_eq_zero fun b₀ _ => Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ =>
      ite_eq_right fun h => hne h.1.1) (fun h => absurd h₀ h)]
  refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
  rw [Finset.sum_eq_single s₂ (fun a₂ _ hne => Finset.sum_eq_zero fun b₀ _ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun b₂ _ => ite_eq_right fun h => hne h.1.2) (fun h => absurd h₂ h)]
  rw [Finset.sum_eq_single t₀ (fun b₀ _ hne => Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ =>
    ite_eq_right fun h => hne h.2.1.1) (fun h => absurd h₀' h)]
  rw [Finset.sum_eq_single a₁ (fun b₁ _ hne => Finset.sum_eq_zero fun b₂ _ =>
    ite_eq_right fun h => hne h.2.2.symm) (fun h => absurd (h₁ ha₁) h)]
  rw [Finset.sum_eq_single t₂ (fun b₂ _ hne => ite_eq_right fun h => hne h.2.1.2) (fun h => absurd h₂' h)]
  exact ite_eq_left ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- **The pairing of two partial overlaps along the window sums over the letters of the window.** -/
theorem kpL_eq (raw raw' : RawProductPair S m) (hn : raw.1.length = n) (hn' : raw'.1.length = n)
    (hY : ∀ p ∈ Y, p < n) (hYcov : ∀ p ∈ Y, p ∉ cov)
    (hwin : selW (kcls cov Y) n 1 raw'.1 = selW (kcls cov Y) n 1 raw.1)
    {l l' : List ℕ} (hl : l ∈ Factor.validLists raw.1) (hl' : l' ∈ Factor.validLists raw'.1) :
    kpL cf raw raw' Y l l' = ∑ y ∈ Factor.validLists (selW (kcls cov Y) n 1 raw.1),
      bpoL cf raw (mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l, y, selL (kcls cov Y) n 2 l]) *
        star (bpoL cf raw' (mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l', y, selL (kcls cov Y) n 2 l'])) := by
  classical
  set c := kcls cov Y with hc
  have hl₀ := selL_mem (cls := c) hn hl 0
  have hl₂ := selL_mem (cls := c) hn hl 2
  have hl₀' := selL_mem (cls := c) hn' hl' 0
  have hl₂' := selL_mem (cls := c) hn' hl' 2
  have lens : ∀ {u : List (Fin S.types)} (_ : u.length = n) (a₀ a₁ a₂ : List ℕ),
      a₀ ∈ Factor.validLists (selW c n 0 u) → a₁ ∈ Factor.validLists (selW c n 1 u) →
      a₂ ∈ Factor.validLists (selW c n 2 u) → ∀ k, (![a₀, a₁, a₂] k).length = (idxK c n k).length := by
    intro u hu a₀ a₁ a₂ h₀ h₁ h₂ k
    fin_cases k
    · exact length_of_mem_validLists hu h₀
    · exact length_of_mem_validLists hu h₁
    · exact length_of_mem_validLists hu h₂
  have key : ∀ a : Fin 3 → List ℕ, (∀ k, (a k).length = (idxK c n k).length) →
      ∀ a' : Fin 3 → List ℕ, (∀ k, (a' k).length = (idxK c n k).length) →
      ((AgreeOffL n Y (mrgL c n a) l ∧ AgreeOffL n Y (mrgL c n a') l' ∧
          ∀ p ∈ Y, (mrgL c n a).getD p 0 = (mrgL c n a').getD p 0) ↔
        (a 0 = selL c n 0 l ∧ a 2 = selL c n 2 l) ∧ (a' 0 = selL c n 0 l' ∧ a' 2 = selL c n 2 l') ∧ a 1 = a' 1) := by
    intro a ha a' ha'
    rw [hc, agreeOffL_win_iff cov Y hYcov a (ha 0) (ha 2), agreeOffL_win_iff cov Y hYcov a' (ha' 0) (ha' 2),
      agree_win_iff cov Y hY hYcov a a' (ha 1) (ha' 1)]
  unfold kpL
  rw [hn, hn', sum_three (cls := c) hn]
  calc _ = ∑ a₀ ∈ Factor.validLists (selW c n 0 raw.1), ∑ a₁ ∈ Factor.validLists (selW c n 1 raw.1),
        ∑ a₂ ∈ Factor.validLists (selW c n 2 raw.1), ∑ b₀ ∈ Factor.validLists (selW c n 0 raw'.1),
        ∑ b₁ ∈ Factor.validLists (selW c n 1 raw'.1), ∑ b₂ ∈ Factor.validLists (selW c n 2 raw'.1),
        if (a₀ = selL c n 0 l ∧ a₂ = selL c n 2 l) ∧ (b₀ = selL c n 0 l' ∧ b₂ = selL c n 2 l') ∧ a₁ = b₁ then
          bpoL cf raw (mrgL c n ![a₀, a₁, a₂]) * star (bpoL cf raw' (mrgL c n ![b₀, b₁, b₂])) else 0 := by
        refine Finset.sum_congr rfl fun a₀ h₀ => Finset.sum_congr rfl fun a₁ h₁ => Finset.sum_congr rfl fun a₂ h₂ => ?_
        rw [sum_three (cls := c) hn']
        refine Finset.sum_congr rfl fun b₀ g₀ => Finset.sum_congr rfl fun b₁ g₁ => Finset.sum_congr rfl fun b₂ g₂ => ?_
        exact if_congr (key _ (lens hn _ _ _ h₀ h₁ h₂) _ (lens hn' _ _ _ g₀ g₁ g₂)) rfl rfl
    _ = _ := by
        rw [collapse6 hl₀ hl₂ hl₀' hl₂' (by rw [hwin])]

/-- **The pairing of the two fibre states at the free letters `t`, `t'`**: the sum over the letters of the window and
of the covered positions of the two states. -/
def kernelK (raw raw' : RawProductPair S m) (t t' : List ℕ) : ℂ :=
  ∑ y ∈ Factor.validLists (selW (kcls cov Y) n 1 raw.1), ∑ c₁ ∈ Factor.validLists (selW (kcls cov Y) n 0 raw.1),
    ∑ c₄ ∈ Factor.validLists (selW (kcls cov Y) n 0 raw'.1),
      gL cf raw (mrgL (kcls cov Y) n ![c₁, y, t]) * star (gL cf raw' (mrgL (kcls cov Y) n ![c₄, y, t']))

/-- The number of letter lists of the covered positions and of the window of two words. -/
def kernelCount (u u' : List (Fin S.types)) : ℕ :=
  (Factor.validLists (selW (kcls cov Y) n 0 u)).card * (Factor.validLists (selW (kcls cov Y) n 1 u)).card *
    ((Factor.validLists (selW (kcls cov Y) n 0 u')).card * (Factor.validLists (selW (kcls cov Y) n 1 u')).card)

variable {cf cov Y} in
/-- On valid letter lists of two pairs with the same covered positions and the same window sites, the list form of the
kernel pair is the kernel at the class-`2` letters. -/
theorem kpL_eq_kernelK (raw raw' : RawProductPair S m) (hn : raw.1.length = n) (hn' : raw'.1.length = n)
    (hcov : ∀ p, p ∈ positions raw.2.2 ↔ p ∈ cov) (hcov' : ∀ p, p ∈ positions raw'.2.2 ↔ p ∈ cov)
    (hY : ∀ p ∈ Y, p < n) (hYcov : ∀ p ∈ Y, p ∉ cov)
    (hwin : selW (kcls cov Y) n 1 raw'.1 = selW (kcls cov Y) n 1 raw.1)
    {l l' : List ℕ} (hl : l ∈ Factor.validLists raw.1) (hl' : l' ∈ Factor.validLists raw'.1) :
    kpL cf raw raw' Y l l' =
      kernelK cf cov Y (n := n) raw raw' (selL (kcls cov Y) n 2 l) (selL (kcls cov Y) n 2 l') := by
  rw [kpL_eq cf cov Y raw raw' hn hn' hY hYcov hwin hl hl']
  unfold kernelK
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : y ∈ Factor.validLists (selW (kcls cov Y) n 1 raw'.1) := by rw [hwin]; exact hy
  have hm : mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l, y, selL (kcls cov Y) n 2 l] ∈ Factor.validLists raw.1 :=
    mrgL_mem hn fun k => by
      fin_cases k
      · exact selL_mem hn hl 0
      · exact hy
      · exact selL_mem hn hl 2
  have hm' : mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l', y, selL (kcls cov Y) n 2 l'] ∈
      Factor.validLists raw'.1 :=
    mrgL_mem hn' fun k => by
      fin_cases k
      · exact selL_mem hn' hl' 0
      · exact hy'
      · exact selL_mem hn' hl' 2
  rw [bpoL_eq cf cov Y raw hn hcov hm, bpoL_eq cf cov Y raw' hn' hcov' hm', star_sum, Finset.sum_mul_sum]
  have e1 : selL (kcls cov Y) n 1 (mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l, y, selL (kcls cov Y) n 2 l]) = y :=
    selL_mrgL _ 1 (length_of_mem_validLists hn hy)
  have e2 : selL (kcls cov Y) n 2 (mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l, y, selL (kcls cov Y) n 2 l]) =
      selL (kcls cov Y) n 2 l :=
    selL_mrgL _ 2 (length_of_mem_validLists hn (selL_mem hn hl 2))
  have e1' : selL (kcls cov Y) n 1 (mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l', y, selL (kcls cov Y) n 2 l']) = y :=
    selL_mrgL _ 1 (length_of_mem_validLists hn' hy')
  have e2' : selL (kcls cov Y) n 2 (mrgL (kcls cov Y) n ![selL (kcls cov Y) n 0 l', y, selL (kcls cov Y) n 2 l']) =
      selL (kcls cov Y) n 2 l' :=
    selL_mrgL _ 2 (length_of_mem_validLists hn' (selL_mem hn' hl' 2))
  rw [e1, e2, e1', e2']

/-- A sum over valid letter lists of a function of the letters of class `2`. -/
theorem sum_selL_two {u : List (Fin S.types)} {c : ℕ → Fin 3} (hu : u.length = n) (G : List ℕ → ℂ) :
    ∑ l ∈ Factor.validLists u, G (selL c n 2 l) =
      ((Factor.validLists (selW c n 0 u)).card * (Factor.validLists (selW c n 1 u)).card : ℂ) *
        ∑ t ∈ Factor.validLists (selW c n 2 u), G t := by
  rw [sum_three (cls := c) hu]
  have h : ∀ a₀ ∈ Factor.validLists (selW c n 0 u), ∀ a₁ ∈ Factor.validLists (selW c n 1 u),
      ∑ a₂ ∈ Factor.validLists (selW c n 2 u), G (selL c n 2 (mrgL c n ![a₀, a₁, a₂])) =
        ∑ t ∈ Factor.validLists (selW c n 2 u), G t := fun a₀ _ a₁ _ =>
    Finset.sum_congr rfl fun a₂ h₂ => by rw [selL_mrgL _ 2 (length_of_mem_validLists hu h₂)]; rfl
  rw [Finset.sum_congr rfl fun a₀ h₀ => Finset.sum_congr rfl fun a₁ h₁ => h a₀ h₀ a₁ h₁]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

variable {cf cov Y} in
/-- **The kernel of the two fibre states on the window is a positive count times the sum of the squared moduli of the
pairings at the free letters.** -/
theorem fibreKernelC_eq_kernelQ (raw raw' : RawProductPair S m) (hn : raw.1.length = n) (hn' : raw'.1.length = n)
    (hcov : ∀ p, p ∈ positions raw.2.2 ↔ p ∈ cov) (hcov' : ∀ p, p ∈ positions raw'.2.2 ↔ p ∈ cov)
    (hY : ∀ p ∈ Y, p < n) (hYcov : ∀ p ∈ Y, p ∉ cov)
    (hwin : selW (kcls cov Y) n 1 raw'.1 = selW (kcls cov Y) n 1 raw.1) :
    fibreKernelC cf raw raw' Y = (kernelCount cov Y (n := n) raw.1 raw'.1 : ℂ) *
      ∑ t ∈ Factor.validLists (selW (kcls cov Y) n 2 raw.1), ∑ t' ∈ Factor.validLists (selW (kcls cov Y) n 2 raw'.1),
        kernelK cf cov Y (n := n) raw raw' t t' * star (kernelK cf cov Y (n := n) raw raw' t t') := by
  rw [fibreKernelC_eq_L]
  rw [Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' hl' => by
    rw [kpL_eq_kernelK raw raw' hn hn' hcov hcov' hY hYcov hwin hl hl']]
  rw [Finset.sum_congr rfl fun l _ => sum_selL_two hn' fun t' =>
    kernelK cf cov Y (n := n) raw raw' (selL (kcls cov Y) n 2 l) t' *
      star (kernelK cf cov Y (n := n) raw raw' (selL (kcls cov Y) n 2 l) t')]
  rw [sum_selL_two hn fun t => ((Factor.validLists (selW (kcls cov Y) n 0 raw'.1)).card *
      (Factor.validLists (selW (kcls cov Y) n 1 raw'.1)).card : ℂ) *
    ∑ t' ∈ Factor.validLists (selW (kcls cov Y) n 2 raw'.1),
      kernelK cf cov Y (n := n) raw raw' t t' * star (kernelK cf cov Y (n := n) raw raw' t t')]
  rw [← Finset.mul_sum]
  unfold kernelCount
  push_cast
  ring

end KernelLists

end SymPlGH.Evaluation.Odd.Record
