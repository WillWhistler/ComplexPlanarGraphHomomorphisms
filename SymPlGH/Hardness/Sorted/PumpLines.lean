module

public import SymPlGH.Hardness.Sorted.PumpClosure
public import SymPlGH.Hardness.Sorted.ThreadCompress

/-!
# Corollary 29.8 and Lemma 29.9: every threaded gadget lies on a line

Corollary 29.8 and Lemma 29.9. For a gadget `G` whose threaded tensor `T`
satisfies the identity of Theorem 29.2 (`Thread.CrossIdentity` or `Thread.ParIdentity`) and is
a product over the bit axes of one-axis tensors passing the four-leg
matchgate test Lemma 29.5, the compressed table of `G` lies on one of
the lines of Corollary 29.8 (`onPumpLines_of_cross`, `onPumpLines_of_par`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

variable {e : ℕ}

/-- The zero table lies on the pump lines. -/
theorem onPumpLines_zero {G : (Fin e → Bool) → (Fin e → Bool) → ℂ} (hG : ∀ x y, G x y = 0) :
    OnPumpLines (fun p : (Fin e → Bool) × (Fin e → Bool) => G p.1 p.2) :=
  Or.inl ⟨0, fun _ => false, fun _ => false, fun x y => by simp [hG]⟩

/-- **Crossing order.** -/
theorem onPumpLines_of_cross {w : Fin e → ℝ} (hw : ∀ i, w i ≠ 0)
    {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
    {G : (Fin e → Bool) → (Fin e → Bool) → ℂ} (hI : Thread.CrossIdentity w T C G) (hC : C ≠ 0)
    (tt : Fin e → Bool → Bool → Bool → Bool → ℂ)
    (hprod : ∀ x t y b, T x t y b = ∏ i, tt i (x i) (t i) (y i) (b i))
    (hmg : ∀ i, IsFourMatchgate (walsh4 (tt i))) :
    OnPumpLines (fun p : (Fin e → Bool) × (Fin e → Bool) => G p.1 p.2) := by
  by_cases hG : ∃ x y, G x y ≠ 0
  · obtain ⟨hS, hlegs⟩ := Thread.threadedSlices_cross hI tt hprod hC hG
    have hw' : ∀ i, (w i : ℝ) ≠ 0 := hw
    obtain ⟨c, β, β', hc⟩ := hS.cross_lines hw' two_ne_zero fun i => by rw [hlegs i]; exact hmg i
    exact Or.inl ⟨c, β, β', fun x y => hc x y⟩
  · push Not at hG
    exact onPumpLines_zero hG

/-- **Parallel order.** -/
theorem onPumpLines_of_par {w : Fin e → ℝ} (hw : ∀ i, w i ≠ 0)
    {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
    {G : (Fin e → Bool) → (Fin e → Bool) → ℂ} (hI : Thread.ParIdentity w T C G) (hC : C ≠ 0)
    (tt : Fin e → Bool → Bool → Bool → Bool → ℂ)
    (hprod : ∀ x t t' y, T x t t' y = ∏ i, tt i (x i) (t i) (t' i) (y i))
    (hmg : ∀ i, IsFourMatchgate (walsh4 (tt i))) :
    OnPumpLines (fun p : (Fin e → Bool) × (Fin e → Bool) => G p.1 p.2) := by
  by_cases hG : ∃ x y, G x y ≠ 0
  · obtain ⟨hS, hlegs⟩ := Thread.threadedSlices_par hI tt hprod hC hG
    obtain ⟨c, β, s, hc⟩ := hS.parallel_lines hw two_ne_zero fun i => by
      rw [hlegs i]; exact hmg i
    exact Or.inr (Or.inl ⟨c, β, s, fun x y => hc x y⟩)
  · push Not at hG
    exact onPumpLines_zero hG

end SymPlGH.Hardness.Sorted
