module

public import SymPlGH.Decision.Branch.PrimQuadSem

/-!
# The quadratic test on a code: completeness

Lemma 45.1. Where the numbered elements multiply uniquely, a mark passing the
test `QuadIdx` on its values passes the Boolean test `quadB` (`quadB_complete`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open scoped ComplexConjugate

variable {c : SheetCode} {w : PrimCert} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
  {side : Bool} {s u : ℕ} {T : Fin w.m → Fin w.m → ℂ} {f : Fin w.m → ℂ}
  (hT : ∀ a b : Fin w.m, NumC.Good (envOf L) (tabN c w side a b) ∧
    NumC.val (envOf L) (tabN c w side a b) = T a b)
  (hf : ∀ a : Fin w.m, NumC.Good (envOf L) (markN c w side s u a) ∧
    NumC.val (envOf L) (markN c w side s u a) = f a)
  (huniq : ∀ a a' : Fin w.m, (∀ β, T a β = T a' β) → a = a')
  (hclos : ∀ a b : Fin w.m, ∃ d, SRel T a b d)
include hL hT hf hclos huniq

/-- **A mark passing `QuadIdx` passes the quadratic test on the code.** -/
theorem quadB_complete (hq : QuadIdx T f) : quadB c w side s u = true := by
  have nzB : ∀ a : Fin w.m, (!zB c (markN c w side s u a)) = true ↔ f a ≠ 0 := by
    intro a
    rw [Bool.not_eq_true', ← Bool.not_eq_true, zB_iff hL (hf a).1, (hf a).2]
  have zB' : ∀ a : Fin w.m, zB c (markN c w side s u a) = true ↔ f a = 0 := by
    intro a
    rw [zB_iff hL (hf a).1, (hf a).2]
  let pr : Fin w.m → Fin w.m → Fin w.m := fun a b => ⟨_, (prodIdx_spec hL hT huniq hclos a b).1⟩
  have prS : ∀ a b, SRel T a b (pr a b) := fun a b => (prodIdx_spec hL hT huniq hclos a b).2.1
  have prV : ∀ a b : Fin w.m, prodIdx c w side a b = (pr a b : ℕ) := fun _ _ => rfl
  have nzN : ∀ k : ℕ, ∀ hk : k < w.m, (!zB c (markN c w side s u k)) = true ↔ f ⟨k, hk⟩ ≠ 0 :=
    fun k hk => nzB ⟨k, hk⟩
  simp only [quadB, Bool.or_eq_true, Bool.and_eq_true, allLt_iff]
  rcases hq with h0 | ⟨hcos, hmod, hind⟩
  · exact .inl fun a ha => (zB' ⟨a, ha⟩).2 (h0 _)
  refine .inr ⟨⟨fun x hx y hy z hz a ha => ?_, fun x hx y hy => ?_⟩,
    fun x hx x' hx' g hg h hh => ?_⟩
  · rw [prV ⟨x, hx⟩ ⟨z, hz⟩]
    by_cases H : ((!zB c (markN c w side s u x)) && (!zB c (markN c w side s u y)) &&
        (!zB c (markN c w side s u z)) && srelB c w side a y (pr ⟨x, hx⟩ ⟨z, hz⟩)) = true
    · simp only [Bool.and_eq_true] at H
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
      have hs := (srelB_iff hL hT ⟨a, ha⟩ ⟨y, hy⟩ _).1 h4
      have := hcos ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨a, ha⟩ _ (prS _ _) hs ((nzN x hx).1 h1) ((nzN y hy).1 h2)
        ((nzN z hz).1 h3)
      simp [(nzN a ha).2 this]
    · simp only [Bool.not_eq_true] at H
      simp [H]
  · by_cases H : ((!zB c (markN c w side s u x)) && (!zB c (markN c w side s u y))) = true
    · simp only [Bool.and_eq_true] at H
      have g1 := (hf ⟨x, hx⟩).1; have g2 := (hf ⟨y, hy⟩).1
      have e := hmod ⟨x, hx⟩ ⟨y, hy⟩ ((nzN x hx).1 H.1) ((nzN y hy).1 H.2)
      have : eqB c (NumC.mul (markN c w side s u x) (NumC.conj (markN c w side s u x)))
          (NumC.mul (markN c w side s u y) (NumC.conj (markN c w side s u y))) = true := by
        rw [eqB_iff hL (NumC.good_mul _ g1 (NumC.good_conj _ g1)) (NumC.good_mul _ g2 (NumC.good_conj _ g2))]
        simpa [(hf ⟨x, hx⟩).2, (hf ⟨y, hy⟩).2] using e
      simp [this]
    · simp only [Bool.not_eq_true] at H
      simp [H]
  · set X : Fin w.m := ⟨x, hx⟩
    set X' : Fin w.m := ⟨x', hx'⟩
    set Gg : Fin w.m := ⟨g, hg⟩
    set Hh : Fin w.m := ⟨h, hh⟩
    rw [prV X Gg, prV X Hh, prV X' Gg, prV X' Hh, prV (pr X Gg) Hh, prV (pr X' Gg) Hh]
    by_cases H : ((!zB c (markN c w side s u x)) && (!zB c (markN c w side s u x')) &&
        (!zB c (markN c w side s u (pr X Gg))) && (!zB c (markN c w side s u (pr X Hh))) &&
        (!zB c (markN c w side s u (pr X' Gg))) && (!zB c (markN c w side s u (pr X' Hh)))) = true
    · simp only [Bool.and_eq_true] at H
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := H
      have e := hind X X' Gg Hh _ _ _ _ _ _ (prS X Gg) (prS X Hh) (prS (pr X Gg) Hh) (prS X' Gg)
        (prS X' Hh) (prS (pr X' Gg) Hh) ((nzN x hx).1 h1) ((nzN x' hx').1 h2) ((nzB _).1 h3)
        ((nzB _).1 h4) ((nzB _).1 h5) ((nzB _).1 h6)
      have gg := fun a => (hf a).1
      have : eqB c (NumC.mul (NumC.mul (NumC.mul (markN c w side s u (pr (pr X Gg) Hh))
            (markN c w side s u x)) (markN c w side s u (pr X' Gg))) (markN c w side s u (pr X' Hh)))
          (NumC.mul (NumC.mul (NumC.mul (markN c w side s u (pr (pr X' Gg) Hh))
            (markN c w side s u x')) (markN c w side s u (pr X Gg))) (markN c w side s u (pr X Hh))) =
            true := by
        rw [eqB_iff hL (NumC.good_mul _ (NumC.good_mul _ (NumC.good_mul _ (gg _) (gg X)) (gg _)) (gg _))
          (NumC.good_mul _ (NumC.good_mul _ (NumC.good_mul _ (gg _) (gg X')) (gg _)) (gg _))]
        have e1 : NumC.val (envOf L) (markN c w side s u x) = f X := (hf X).2
        have e2 : NumC.val (envOf L) (markN c w side s u x') = f X' := (hf X').2
        rw [NumC.val_mul, NumC.val_mul, NumC.val_mul, NumC.val_mul, NumC.val_mul, NumC.val_mul, e1, e2,
          (hf _).2, (hf _).2, (hf _).2, (hf _).2, (hf _).2, (hf _).2]
        exact e
      simp [this]
    · simp only [Bool.not_eq_true] at H
      simp [H]

end SymPlGH.Decision.Branch
