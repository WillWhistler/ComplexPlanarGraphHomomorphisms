module

public import SymPlGH.Paper.FacesEulerianAnyTerminals

/-!
# Lemma 16.1 in full (only Eulerian graphs count)

`classMark_eq_zero_of_odd_full` states both sentences of Lemma 16.1: the value on twin classes of a
gadget with an inner vertex of odd degree is zero at any number of terminals, and in particular the
value of every graph that is not Eulerian is zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Faces

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Evaluation.Parity
open scoped BigOperators Classical

/-- **Lemma 16.1 (only Eulerian graphs count)**, in full. If all moments vanish at odd degrees, the
value on twin classes of every gadget with an inner vertex of odd degree is zero, whatever the
number of its terminals (at an ordinary lift, and for a twinned Hadamard matrix); in particular the
value of every graph that is not Eulerian is zero, and so is the value of the problem of a
presentation at every plane graph that is not Eulerian. -/
theorem classMark_eq_zero_of_odd_full :
    (∀ {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D), OddMomentsVanish L →
      ∀ {k : ℕ} {V E : Type} [Fintype V] [Fintype E] (Gr : PlanarHom.MultiGraph (Fin k ⊕ V) E)
        {v : V}, Odd (Gr.degree (.inr v)) → ∀ pin : Fin k → Fin L.order, classMark L Gr pin = 0) ∧
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M),
      (∀ a d, Odd d → T.moment a d = 0) →
      (∀ {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (v : V),
        Odd (vertexDegree G (.inr v)) → ∀ α : Fin n → Fin T.order, T.classValue G α = 0) ∧
      (∀ {W E : Type} [Fintype W] [Fintype E] (G : MultiGraph W E),
        ¬ (∀ w, Even (vertexDegree G w)) →
        ∑ σ : W → Fin q, ∏ e, M (σ (G.src e)) (σ (G.dst e)) = 0)) ∧
    (∀ {q : ℕ} (P : Presentation q) (T : TwinnedHadamard P.denotation.table),
      (∀ a d, Odd d → T.moment a d = 0) →
      ∀ (input : PlaneGraphInput) (h : input.val.Valid),
        ¬ (∀ w, Even (vertexDegree (input.val.toGraph h) w)) → value P input = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q D L hodd k V E _ _ Gr v hv pin
    exact classMark_eq_zero_of_odd_core L hodd Gr hv pin
  · intro q M T odd
    refine ⟨?_, ?_⟩
    · intro n V E _ _ G v hv α
      exact TwinnedHadamard.classValue_eq_zero_of_odd odd G v hv α
    · intro W E _ _ G hG
      push Not at hG
      obtain ⟨w, hw⟩ := hG
      exact TwinnedHadamard.closedValue_eq_zero_of_odd' odd G w hw
  · intro q P T odd input h hG
    push Not at hG
    obtain ⟨w, hw⟩ := hG
    exact TwinnedHadamard.value_eq_zero_of_odd' P T odd input h w hw

/-- **Lemma 16.1 (only Eulerian graphs count).** The printed statement: `classMark_eq_zero_of_odd_full`. -/
alias classMark_eq_zero_of_odd := classMark_eq_zero_of_odd_full

end SymPlGH.Paper.Faces
