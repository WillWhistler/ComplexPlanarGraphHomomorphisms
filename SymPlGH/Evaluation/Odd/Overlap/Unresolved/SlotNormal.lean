module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TailExpect

/-!
# Normalised factors of a product vector

See Section 15.

A nonzero product vector `Ψ = (∏ φ_m) · χ` on a word with `M` front pairs, with algebraic entries and
homogeneous, is also `(∏ φ'_m) · χ'` with every factor read off from entries of `Ψ`: the factors have
algebraic entries and are homogeneous, and `χ'` is a nonzero multiple of `χ` (`prod_normal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open GradedDensity (SpinIdx idxList tot)

variable {S : SiteAlphabet}

/-- A quotient of algebraic numbers is algebraic. -/
theorem isAlgebraic_div {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x / y) :=
  ShiftClock.mem_algNum.mp (div_mem (ShiftClock.mem_algNum.mpr hx) (ShiftClock.mem_algNum.mpr hy))

/-- The product form of a vector on a word with `M` front pairs. -/
def ProdForm (M : ℕ) (u : List (Fin S.types)) (Ψ : SpinIdx S u → ℂ) (Φ : Fin M → ℕ → ℕ → ℂ)
    (χ : SpinIdx S (restW M u) → ℂ) : Prop :=
  ∀ a, Ψ a = (∏ m : Fin M, Φ m ((idxList a).getD (2 * (m : ℕ)) 0)
    ((idxList a).getD (2 * (m : ℕ) + 1) 0)) * χ (restIdx M u a)

/-- Normalised factors: algebraic, homogeneous, the rest a nonzero multiple of `χ`. -/
def NormalOut (M : ℕ) (u : List (Fin S.types)) (Ψ : SpinIdx S u → ℂ)
    (χ : SpinIdx S (restW M u) → ℂ) : Prop :=
  ∃ (Φ' : Fin M → ℕ → ℕ → ℂ) (χ' : SpinIdx S (restW M u) → ℂ) (lam : ℂ), lam ≠ 0 ∧ χ' = lam • χ ∧
    ProdForm M u Ψ Φ' χ' ∧
    (∀ m i j, IsAlgebraic ℚ (Φ' m i j)) ∧ (∀ b, IsAlgebraic ℚ (χ' b)) ∧
    (∀ b b', χ' b ≠ 0 → χ' b' ≠ 0 → tot b = tot b') ∧
    (∀ (m : Fin M) (a a' : SpinIdx S u),
      Φ' m ((idxList a).getD (2 * (m : ℕ)) 0) ((idxList a).getD (2 * (m : ℕ) + 1) 0) ≠ 0 →
      Φ' m ((idxList a').getD (2 * (m : ℕ)) 0) ((idxList a').getD (2 * (m : ℕ) + 1) 0) ≠ 0 →
      parL u (idxList a) (2 * m) + parL u (idxList a) (2 * m + 1) =
        parL u (idxList a') (2 * m) + parL u (idxList a') (2 * m + 1))

/-- The inductive step of the normalisation of a product vector by its front pair. -/
theorem prod_normal_step (M : ℕ) (f g : Fin S.types) (v : List (Fin S.types))
    (ih : ∀ (Ψ : SpinIdx S v → ℂ) (Φ : Fin M → ℕ → ℕ → ℂ) (χ : SpinIdx S (restW M v) → ℂ),
      ProdForm M v Ψ Φ χ → Ψ ≠ 0 → (∀ a, IsAlgebraic ℚ (Ψ a)) →
      (∀ a b, Ψ a ≠ 0 → Ψ b ≠ 0 → tot a = tot b) → NormalOut M v Ψ χ)
    (Ψ : SpinIdx S (f :: g :: v) → ℂ) (Φ : Fin (M + 1) → ℕ → ℕ → ℂ)
    (χ : SpinIdx S (restW M v) → ℂ)
    (hprod : ∀ a : SpinIdx S (f :: g :: v), Ψ a = (∏ m : Fin (M + 1), Φ m ((idxList a).getD (2 * (m : ℕ)) 0)
      ((idxList a).getD (2 * (m : ℕ) + 1) 0)) * χ (restIdx M v a.2.2))
    (hΨ : Ψ ≠ 0) (halg : ∀ a, IsAlgebraic ℚ (Ψ a)) (hhom : ∀ a b, Ψ a ≠ 0 → Ψ b ≠ 0 → tot a = tot b) :
    ∃ (Φ' : Fin (M + 1) → ℕ → ℕ → ℂ) (χ' : SpinIdx S (restW M v) → ℂ) (lam : ℂ), lam ≠ 0 ∧
      χ' = lam • χ ∧
      (∀ a : SpinIdx S (f :: g :: v), Ψ a = (∏ m : Fin (M + 1), Φ' m ((idxList a).getD (2 * (m : ℕ)) 0)
        ((idxList a).getD (2 * (m : ℕ) + 1) 0)) * χ' (restIdx M v a.2.2)) ∧
      (∀ m i j, IsAlgebraic ℚ (Φ' m i j)) ∧ (∀ b, IsAlgebraic ℚ (χ' b)) ∧
      (∀ b b', χ' b ≠ 0 → χ' b' ≠ 0 → tot b = tot b') ∧
      (∀ (m : Fin (M + 1)) (a a' : SpinIdx S (f :: g :: v)),
        Φ' m ((idxList a).getD (2 * (m : ℕ)) 0) ((idxList a).getD (2 * (m : ℕ) + 1) 0) ≠ 0 →
        Φ' m ((idxList a').getD (2 * (m : ℕ)) 0) ((idxList a').getD (2 * (m : ℕ) + 1) 0) ≠ 0 →
        parL (f :: g :: v) (idxList a) (2 * m) + parL (f :: g :: v) (idxList a) (2 * m + 1) =
          parL (f :: g :: v) (idxList a') (2 * m) + parL (f :: g :: v) (idxList a') (2 * m + 1)) := by
  classical
  set Ψv : SpinIdx S v → ℂ := fun b => (∏ j : Fin M, Φ j.succ ((idxList b).getD (2 * (j : ℕ)) 0)
    ((idxList b).getD (2 * (j : ℕ) + 1) 0)) * χ (restIdx M v b) with hΨv
  set φ : FrontIdx S f g → ℂ := fun p => Φ 0 p.1.val p.2.val
  have hsplit : ∀ a : SpinIdx S (f :: g :: v), Ψ a = φ (a.1, a.2.1) * Ψv a.2.2 := by
    intro a
    rw [hprod, Fin.prod_univ_succ, mul_assoc]
    refine congrArg (HMul.hMul _) ?_
    rfl
  obtain ⟨a0, ha0⟩ := Function.ne_iff.mp hΨ
  rw [hsplit] at ha0
  have hφ0 : φ (a0.1, a0.2.1) ≠ 0 := left_ne_zero_of_mul ha0
  have hv0 : Ψv a0.2.2 ≠ 0 := right_ne_zero_of_mul ha0
  set κ := (Ψv a0.2.2)⁻¹
  have hκ : κ ≠ 0 := inv_ne_zero hv0
  set Ψv' : SpinIdx S v → ℂ := fun b => Ψ (a0.1, (a0.2.1, b)) / Ψ a0
  have hΨa0 : Ψ a0 = φ (a0.1, a0.2.1) * Ψv a0.2.2 := hsplit a0
  have hv' : Ψv' = κ • Ψv := by
    funext b
    simp only [Ψv', Pi.smul_apply, smul_eq_mul, κ]
    rw [hsplit (a0.1, (a0.2.1, b)), hΨa0]
    field_simp
  have hprodv : ProdForm M v Ψv' (fun j => Φ j.succ) (κ • χ) := by
    intro b
    rw [hv', Pi.smul_apply, smul_eq_mul, hΨv, Pi.smul_apply, smul_eq_mul]
    ring
  have hv'ne : Ψv' ≠ 0 := by
    intro h0
    have := congrFun h0 a0.2.2
    simp only [Ψv', Pi.zero_apply] at this
    rcases div_eq_zero_iff.mp this with h | h
    · exact (by rw [hsplit] at h; exact ha0 (by simpa using h) : False)
    · exact (by rw [hΨa0] at h; exact ha0 h : False)
  have hv'alg : ∀ b, IsAlgebraic ℚ (Ψv' b) := fun b => isAlgebraic_div (halg _) (halg _)
  have hv'hom : ∀ b b', Ψv' b ≠ 0 → Ψv' b' ≠ 0 → tot b = tot b' := by
    intro b b' hb hb'
    have h1 : Ψ (a0.1, (a0.2.1, b)) ≠ 0 := fun h => hb (by simp only [Ψv']; rw [h, zero_div])
    have h2 : Ψ (a0.1, (a0.2.1, b')) ≠ 0 := fun h => hb' (by simp only [Ψv']; rw [h, zero_div])
    have := hhom _ _ h1 h2
    change S.parity f a0.1.val + (S.parity g a0.2.1.val + tot b) =
      S.parity f a0.1.val + (S.parity g a0.2.1.val + tot b') at this
    exact add_left_cancel (add_left_cancel this)
  obtain ⟨Φ'', χ'', lam, hlam, hχ'', hprod'', hΦalg, hχalg, hχhom, hpairhom⟩ :=
    ih Ψv' (fun j => Φ j.succ) (κ • χ) hprodv hv'ne hv'alg hv'hom
  let φ' : ℕ → ℕ → ℂ := fun i k =>
    if h : i < S.spin f ∧ k < S.spin g then Ψ (⟨i, h.1⟩, (⟨k, h.2⟩, a0.2.2)) else 0
  have hφ'a : ∀ a : SpinIdx S (f :: g :: v), φ' ((idxList a).getD 0 0) ((idxList a).getD 1 0) =
      Ψ (a.1, (a.2.1, a0.2.2)) := by
    intro a
    simp only [φ', idxList_cons a, idxList_cons a.2, List.getD_cons_zero, List.getD_cons_succ,
      a.1.isLt, a.2.1.isLt, and_self, ↓reduceDIte]
  refine ⟨Fin.cons φ' Φ'', χ'', lam * κ, mul_ne_zero hlam hκ, by rw [hχ'', smul_smul], ?_, ?_, hχalg,
    hχhom, ?_⟩
  · intro a
    rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.val_zero, mul_zero, zero_add, hφ'a, mul_assoc]
    have hs : ∀ j : Fin M, (Fin.cons φ' Φ'' : Fin (M + 1) → ℕ → ℕ → ℂ) j.succ
        ((idxList a).getD (2 * (j.succ : ℕ)) 0) ((idxList a).getD (2 * (j.succ : ℕ) + 1) 0) =
        Φ'' j ((idxList a.2.2).getD (2 * (j : ℕ)) 0) ((idxList a.2.2).getD (2 * (j : ℕ) + 1) 0) := by
      intro j
      rw [Fin.cons_succ, Fin.val_succ, show 2 * ((j : ℕ) + 1) = 2 * j + 2 by ring,
        show 2 * (j : ℕ) + 2 + 1 = 2 * j + 1 + 2 by ring, getD_idxList_two, getD_idxList_two]
    rw [Finset.prod_congr rfl fun j _ => hs j, ← hprod'' a.2.2]
    simp only [Ψv']
    rw [mul_div_assoc', hsplit (a.1, (a.2.1, a0.2.2)), hsplit (a0.1, (a0.2.1, a.2.2)), hsplit a,
      hΨa0]
    field_simp
  · intro m i k
    induction m using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, φ']
      split_ifs
      · exact halg _
      · exact isAlgebraic_zero
    | succ j => simp only [Fin.cons_succ]; exact hΦalg j i k
  · intro m a a' h1 h2
    induction m using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.val_zero, mul_zero, zero_add, hφ'a] at h1 h2
      have := hhom _ _ h1 h2
      change S.parity f a.1.val + (S.parity g a.2.1.val + tot a0.2.2) =
        S.parity f a'.1.val + (S.parity g a'.2.1.val + tot a0.2.2) at this
      simp only [Fin.val_zero, mul_zero, zero_add, idxList_cons a, idxList_cons a', parL_cons_zero]
      rw [parL_cons_succ, parL_cons_succ, idxList_cons a.2, idxList_cons a'.2, parL_cons_zero,
        parL_cons_zero]
      rw [← add_assoc, ← add_assoc] at this
      exact add_right_cancel this
    | succ j =>
      simp only [Fin.cons_succ, Fin.val_succ] at h1 h2 ⊢
      rw [show 2 * ((j : ℕ) + 1) = 2 * j + 2 by ring, show 2 * (j : ℕ) + 2 + 1 = 2 * j + 1 + 2 by ring,
        getD_idxList_two, getD_idxList_two] at h1 h2
      have := hpairhom j a.2.2 a'.2.2 h1 h2
      rw [show 2 * ((j : ℕ) + 1) = 2 * j + 1 + 1 by ring, show 2 * (j : ℕ) + 1 + 1 + 1 = 2 * j + 1 + 1 + 1 by ring,
        idxList_cons a, idxList_cons a', parL_cons_succ, parL_cons_succ, parL_cons_succ, parL_cons_succ,
        idxList_cons a.2, idxList_cons a'.2, parL_cons_succ, parL_cons_succ, parL_cons_succ,
        parL_cons_succ]
      exact this

/-- **Normalised factors.** -/
theorem prod_normal : ∀ (M : ℕ) (u : List (Fin S.types)), 2 * M ≤ u.length →
    ∀ (Ψ : SpinIdx S u → ℂ) (Φ : Fin M → ℕ → ℕ → ℂ) (χ : SpinIdx S (restW M u) → ℂ),
    ProdForm M u Ψ Φ χ → Ψ ≠ 0 → (∀ a, IsAlgebraic ℚ (Ψ a)) →
    (∀ a b, Ψ a ≠ 0 → Ψ b ≠ 0 → tot a = tot b) → NormalOut M u Ψ χ
  | 0, u, _, Ψ, Φ, χ, hprod, _, halg, hhom => by
    have e : Ψ = χ := by funext a; rw [hprod]; simp [restIdx]
    subst e
    exact ⟨Φ, Ψ, 1, one_ne_zero, (one_smul _ _).symm, hprod, fun m => m.elim0, halg, hhom,
      fun m => m.elim0⟩
  | M + 1, [], h, _, _, _, _, _, _, _ => absurd h (by simp)
  | M + 1, [_], h, _, _, _, _, _, _, _ => absurd h (by simp; omega)
  | M + 1, f :: g :: v, h, Ψ, Φ, χ, hprod, hΨ, halg, hhom =>
    prod_normal_step M f g v (prod_normal M v (by simp at h; omega)) Ψ Φ χ hprod hΨ halg hhom

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
