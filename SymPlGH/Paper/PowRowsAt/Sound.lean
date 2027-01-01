module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Sound
public import SymPlGH.Paper.PowRowsAt.Code

/-!
# The drawn table of the synchronised power at a period `ℓ`
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly

open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile

open PlanarHom SymPlGH

open scoped BigOperators Classical

/-- The conjugate of the drawn digit product of the class tables at the digit exponents `expL ℓ t` of a
two-mark graph at the values `y`, as a state on `A A` (the literal state of the drawn graph assembled from the
palette, whose edge state on `X X` is the conjugate edge and whose vertex weights are the conjugate
weights). -/
def drawnTabL (c : SheetCode) (ℓ : ℕ) [NeZero (nCls c)] (y : ℕ → ℝ) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) : FM :=
  flat (C := Fin (degL ℓ) → Fin (nCls c)) 2 0
    (fun z _ => star (twoMarkTab G (Matrix.of fun a b : Fin (degL ℓ) → Fin (nCls c) =>
        ∏ t : Fin (degL ℓ), NumC.val y (NumC.npow (hN c (a t) (b t)) (expL ℓ t)))
      (fun v col => ∏ t : Fin (degL ℓ), NumC.val y (momN c (expL ℓ t) (G.degree (.inr v)) (col t))) z))


section Transfer

variable {c : SheetCode} {ℓ : ℕ} {q : ℕ} {y y' : ℕ → ℝ} (hr : c.rows = q)
  (hag : ∀ x z : Fin q, NumC.Good y (c.entry x z) ∧ NumC.Good y' (c.entry x z) ∧
    NumC.val y (c.entry x z) = NumC.val y' (c.entry x z) ∧ NumC.val y (c.entry x z) ≠ 0)

include hr hag in
theorem drawnTabL_agree (hpos : 0 < c.rows) [NeZero (nCls c)] {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) : drawnTabL c ℓ y G = drawnTabL c ℓ y' G := by
  have h1 : (Matrix.of fun a b : Fin (degL ℓ) → Fin (nCls c) =>
        ∏ t : Fin (degL ℓ), NumC.val y (NumC.npow (hN c (a t) (b t)) (expL ℓ t))) =
      Matrix.of fun a b : Fin (degL ℓ) → Fin (nCls c) =>
        ∏ t : Fin (degL ℓ), NumC.val y' (NumC.npow (hN c (a t) (b t)) (expL ℓ t)) := by
    ext a b
    simp only [Matrix.of_apply]
    exact Finset.prod_congr rfl fun t _ => by
      rw [NumC.val_npow, NumC.val_npow, hN_agree hr hag (a t).isLt (b t).isLt]
  have h2 : (fun (v : V) (col : Fin (degL ℓ) → Fin (nCls c)) =>
      ∏ t : Fin (degL ℓ), NumC.val y (momN c (expL ℓ t) (G.degree (.inr v)) (col t))) =
      fun v col => ∏ t : Fin (degL ℓ), NumC.val y' (momN c (expL ℓ t) (G.degree (.inr v)) (col t)) := by
    funext v col
    exact Finset.prod_congr rfl fun t _ => momN_agree hr hag hpos _ _ _
  rw [drawnTabL, drawnTabL, h1, h2]

end Transfer

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
