module

public import PlanarHom.ColoredParallelConjugate

/-!
# Series composition of edge-labelled two-terminal signatures

Each edge occurrence may carry its own matrix. Gluing two terminals
creates one internal vertex, whose background weight occurs once.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

local instance (priority := 10000) (α : Type*) : DecidableEq α := Classical.decEq α

variable {I J E F C R : Type}
  [Fintype I] [Fintype J] [Fintype E] [Fintype F]
  [Fintype C] [CommSemiring R]

omit [Fintype C] in
private theorem coloredAssignment_series
    (G : TwoTerminal I E) (H : TwoTerminal J F)
    (W : E → Matrix C C R) (Z : F → Matrix C C R)
    (w : C → R) (i j : C) (σ : PUnit ⊕ (I ⊕ J) → C) :
    ((∏ v : PUnit ⊕ (I ⊕ J), w (σ v)) *
      ∏ e : E ⊕ F,
        (Sum.elim W Z) e
          (extend i j σ ((G.series H).src e))
          (extend i j σ ((G.series H).dst e))) =
      ((∏ v : I, w (σ (.inr (.inl v)))) *
        ∏ e : E,
          W e
            (extend i (σ (.inl PUnit.unit))
              (fun x => σ (.inr (.inl x))) (G.src e))
            (extend i (σ (.inl PUnit.unit))
              (fun x => σ (.inr (.inl x))) (G.dst e))) *
      w (σ (.inl PUnit.unit)) *
      ((∏ v : J, w (σ (.inr (.inr v)))) *
        ∏ e : F,
          Z e
            (extend (σ (.inl PUnit.unit)) j
              (fun x => σ (.inr (.inr x))) (H.src e))
            (extend (σ (.inl PUnit.unit)) j
              (fun x => σ (.inr (.inr x))) (H.dst e))) := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, TwoTerminal.series,
    Sum.elim_inl, Sum.elim_inr, extend_seriesLeft, extend_seriesRight]
  ac_rfl

/-- Colored series composition inserts exactly one junction weight. -/
theorem coloredSignature_series
    (G : TwoTerminal I E) (H : TwoTerminal J F)
    (W : E → Matrix C C R) (Z : F → Matrix C C R)
    (w : C → R) (i j : C) :
    coloredSignature (G.series H) (Sum.elim W Z) w i j =
      ∑ k, coloredSignature G W w i k * w k *
        coloredSignature H Z w k j := by
  unfold coloredSignature
  rw [sum_colorings_sum]
  calc
    _ = ∑ k : C, ∑ σ : I ⊕ J → C,
        (∏ v : PUnit ⊕ (I ⊕ J),
            w ((Sum.elim (fun _ => k) σ) v)) *
          ∏ e : E ⊕ F,
            (Sum.elim W Z) e
              (extend i j (Sum.elim (fun _ => k) σ) ((G.series H).src e))
              (extend i j (Sum.elim (fun _ => k) σ) ((G.series H).dst e)) := by
      apply Finset.sum_equiv (Equiv.funUnique (PUnit : Type) C)
      · simp
      · intro μ _
        congr 1
    _ = _ := by
      simp only [coloredAssignment_series, Sum.elim_inl, Sum.elim_inr]
      apply Finset.sum_congr rfl
      intro k _
      rw [sum_colorings_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

end PlanarHom.TwoTerminal
