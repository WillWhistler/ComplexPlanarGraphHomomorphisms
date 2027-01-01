module

public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import PlanarHom.Structures

/-!
# Ising coordinates of a complete bipartite support

A positive cross block connects both nonempty shores. The nonnegative
structural classification therefore gives a single bipartite Ising
block. Its chart restricts to bijections on the two original shores
after choosing its orientation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.Structures

private theorem shore_equivalences
    {L R A B : Type} (e : L ⊕ R ≃ A ⊕ B)
    (hl : ∀ x : L, ∃ a : A, e (.inl x) = .inl a)
    (hr : ∀ y : R, ∃ b : B, e (.inr y) = .inr b) :
    ∃ (eL : L ≃ A) (eR : R ≃ B),
      (∀ x, e (.inl x) = .inl (eL x)) ∧ (∀ y, e (.inr y) = .inr (eR y)) := by
  choose f hf using hl
  choose g hg using hr
  have hfBij : Function.Bijective f := by
    constructor
    · intro x y h
      rw [← Sum.inl.injEq, ← hf, ← hf] at h
      exact Sum.inl.inj (e.injective h)
    · intro a
      obtain ⟨x, hx⟩ := e.surjective (.inl a)
      cases x with
      | inl x => exact ⟨x, Sum.inl.inj ((hf x).symm.trans hx)⟩
      | inr x => exact False.elim (Sum.inr_ne_inl ((hg x).symm.trans hx))
  have hgBij : Function.Bijective g := by
    constructor
    · intro x y h
      rw [← Sum.inr.injEq, ← hg, ← hg] at h
      exact Sum.inr.inj (e.injective h)
    · intro b
      obtain ⟨x, hx⟩ := e.surjective (.inr b)
      cases x with
      | inl x => exact False.elim (Sum.inl_ne_inr ((hf x).symm.trans hx))
      | inr x => exact ⟨x, Sum.inr.inj ((hg x).symm.trans hx)⟩
  exact ⟨Equiv.ofBijective f hfBij, Equiv.ofBijective g hgBij, hf, hg⟩

private theorem oriented_cross_tensor
    {L R : Type} {k l d : ℕ} (B : L → R → ℝ)
    (positive : ∀ x y, 0 < B x y)
    (x₀ : L) (y₀ : R) (e : L ⊕ R ≃ (Fin k ⊕ Fin l) × Boolean.Cube d)
    (a : Fin k → ℝ) (b : Fin l → ℝ) (ρ : Fin d → ℝ)
    (i₀ : Fin k) (hstart : (e (.inl x₀)).1 = .inl i₀)
    (read : ∀ x y, B x y = bipartiteAmplitude a b (e (.inl x)).1 (e (.inr y)).1 *
      Boolean.tensor ρ (e (.inl x)).2 (e (.inr y)).2) :
    ∃ eL : L ≃ Fin k × Boolean.Cube d, ∃ eR : R ≃ Fin l × Boolean.Cube d,
      ∀ x y, B x y = a (eL x).1 * b (eR y).1 * Boolean.tensor ρ (eL x).2 (eR y).2 := by
  have hr (y : R) : ∃ j : Fin l, (e (.inr y)).1 = .inr j := by
    cases hy : (e (.inr y)).1 with
    | inl j =>
      have hzero : B x₀ y = 0 := by
        rw [read x₀ y, hstart, hy]
        simp [bipartiteAmplitude]
      exact False.elim ((positive x₀ y).ne' hzero)
    | inr j => exact ⟨j, rfl⟩
  obtain ⟨j₀, hj₀⟩ := hr y₀
  have hl (x : L) : ∃ i : Fin k, (e (.inl x)).1 = .inl i := by
    cases hx : (e (.inl x)).1 with
    | inl i => exact ⟨i, rfl⟩
    | inr i =>
      have hzero : B x y₀ = 0 := by
        rw [read x y₀, hx, hj₀]
        simp [bipartiteAmplitude]
      exact False.elim ((positive x y₀).ne' hzero)
  let E := e.trans (Equiv.sumProdDistrib (Fin k) (Fin l) (Boolean.Cube d))
  obtain ⟨eL, eR, hL, hR⟩ := shore_equivalences E
    (by
      intro x
      obtain ⟨i, hi⟩ := hl x
      refine ⟨(i, (e (.inl x)).2), ?_⟩
      change (Equiv.sumProdDistrib _ _ _) (e (.inl x)) = _
      simp [Equiv.sumProdDistrib, hi])
    (by
      intro y
      obtain ⟨j, hj⟩ := hr y
      refine ⟨(j, (e (.inr y)).2), ?_⟩
      change (Equiv.sumProdDistrib _ _ _) (e (.inr y)) = _
      simp [Equiv.sumProdDistrib, hj])
  refine ⟨eL, eR, ?_⟩
  intro x y
  have hEx : e (.inl x) = (Sum.inl (eL x).1, (eL x).2) := by
    simpa only [E, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sumProdDistrib_symm_apply_left] using
      congrArg (Equiv.sumProdDistrib (Fin k) (Fin l) (Boolean.Cube d)).symm (hL x)
  have hEy : e (.inr y) = (Sum.inr (eR y).1, (eR y).2) := by
    simpa only [E, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sumProdDistrib_symm_apply_right] using
      congrArg (Equiv.sumProdDistrib (Fin k) (Fin l) (Boolean.Cube d)).symm (hR y)
  simpa only [hEx, hEy, bipartiteAmplitude] using read x y

/-- A complete bipartite component in the nonnegative structural class
has an Ising chart on the two specified shores. -/
theorem positiveCrossTensor_of_nonnegativeClass
    {left right : ℕ} (B : Fin left → Fin right → ℝ)
    (hleft : 0 < left) (hright : 0 < right) (positive : ∀ x y, 0 < B x y)
    (hclass : NonnegativeClass (symmetricBlock B)) :
    ∃ (k l d : ℕ) (a : Fin k → ℝ) (b : Fin l → ℝ) (ρ : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ (∀ t, 0 < ρ t) ∧
      ∃ (eL : Fin left ≃ Fin k × Boolean.Cube d)
        (eR : Fin right ≃ Fin l × Boolean.Cube d),
        ∀ x y, B x y = a (eL x).1 * b (eR y).1 *
          Boolean.tensor ρ (eL x).2 (eR y).2 := by
  obtain ⟨t, block, _, off, forms⟩ := hclass
  let x₀ : Fin left := ⟨0, hleft⟩
  let y₀ : Fin right := ⟨0, hright⟩
  let r := block (Fin.castAdd right x₀)
  have hsame (x : Fin left) (y : Fin right) :
      block (Fin.castAdd right x) = block (Fin.natAdd left y) := by
    by_contra hne
    have hz := off _ _ hne
    rw [symmetricBlock_left_right B] at hz
    exact (positive x y).ne' hz
  have hall (i : Fin (left + right)) : block i = r := by
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl x =>
      change block (Fin.castAdd right x) = block (Fin.castAdd right x₀)
      exact (hsame x y₀).trans (hsame x₀ y₀).symm
    | inr y =>
      change block (Fin.natAdd left y) = block (Fin.castAdd right x₀)
      exact (hsame x₀ y).symm
  let coord : Fin (left + right) ≃ {i // block i = r} :=
    (Equiv.subtypeUnivEquiv hall).symm
  let u := Fin.castAdd right x₀
  let v := Fin.natAdd left y₀
  cases forms r with
  | zero _ hz =>
    have h := hz (coord u) (coord v)
    change symmetricBlock B u v = 0 at h
    rw [symmetricBlock_left_right B] at h
    exact False.elim ((positive x₀ y₀).ne' h)
  | positive k d _ a ρ ha _ e hM =>
    have h := hM (coord u) (coord u)
    change symmetricBlock B u u = _ at h
    rw [symmetricBlock_left_left B, Boolean.tensor_diag, mul_one] at h
    exact False.elim ((mul_ne_zero (ha _).ne' (ha _).ne') h.symm)
  | bipartite k l d _ _ a b ρ ha hb hρ e hM =>
    let E := finSumFinEquiv.trans (coord.trans e)
    have read (x : Fin left) (y : Fin right) :
        B x y = bipartiteAmplitude a b (E (.inl x)).1 (E (.inr y)).1 *
          Boolean.tensor ρ (E (.inl x)).2 (E (.inr y)).2 := by
      have h := hM (coord (Fin.castAdd right x)) (coord (Fin.natAdd left y))
      change symmetricBlock B (Fin.castAdd right x) (Fin.natAdd left y) = _ at h
      rw [symmetricBlock_left_right B] at h
      exact h
    cases hstart : (E (.inl x₀)).1 with
    | inl i₀ =>
      exact ⟨k, l, d, a, b, ρ, ha, hb, hρ,
        oriented_cross_tensor B positive x₀ y₀ E a b ρ i₀ hstart read⟩
    | inr j₀ =>
      let e' := E.trans ((Equiv.sumComm (Fin k) (Fin l)).prodCongr
        (Equiv.refl (Boolean.Cube d)))
      have hstart' : (e' (.inl x₀)).1 = .inl j₀ := by
        change (E (.inl x₀)).1.swap = _
        rw [hstart]
        rfl
      have swap (s t : Fin k ⊕ Fin l) :
          bipartiteAmplitude b a s.swap t.swap = bipartiteAmplitude a b s t := by
        cases s <;> cases t <;> simp [bipartiteAmplitude, mul_comm]
      have read' (x : Fin left) (y : Fin right) :
          B x y = bipartiteAmplitude b a (e' (.inl x)).1 (e' (.inr y)).1 *
            Boolean.tensor ρ (e' (.inl x)).2 (e' (.inr y)).2 := by
        change B x y = bipartiteAmplitude b a (E (.inl x)).1.swap (E (.inr y)).1.swap *
          Boolean.tensor ρ (E (.inl x)).2 (E (.inr y)).2
        rw [swap]
        exact read x y
      exact ⟨l, k, d, b, a, ρ, hb, ha, hρ,
        oriented_cross_tensor B positive x₀ y₀ e' b a ρ j₀ hstart' read'⟩

end SymPlGH.TwoSorted
