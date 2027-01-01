module

public import SymPlGH.Statement.Classification

/-!
# Section 2.6: vertices without edges in the bipartite problem

In the bipartite problem of `B` (`sidedValue`: left vertices coloured by rows, right vertices
by columns), a vertex without edges contributes the number of the rows of `B` if it is on the
left and the number of the columns if it is on the right. In `Pl-GH(M)` (`graphValue`) a
vertex without edges contributes the number of colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision
open scoped BigOperators

open Classical in
theorem sum_sumArrow_isolated {X Y C : Type} [Fintype X] [Fintype Y] [Fintype C] (f : (X → C) → Qbar) :
    ∑ σ : X ⊕ Y → C, f (fun x => σ (.inl x)) = (Fintype.card C : Qbar) ^ Fintype.card Y *
      ∑ σ : X → C, f σ := by
  rw [← (Equiv.sumArrowEquivProdArrow X Y C).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
    Nat.cast_pow]

/-- **Section 2.6.** Adding vertices without edges, a set `I` of them on the left and a set
`J` on the right, multiplies the value of the bipartite problem by `|L|^{|I|} |R|^{|J|}`: each
contributes the number of the rows of `B` if it is on the left and of the columns if it is on
the right. -/
theorem sidedValue_isolatedVertices {VL VR I J E L R : Type} [Fintype VL] [Fintype VR] [Fintype I]
    [Fintype J] [Fintype E] [Fintype L] [Fintype R] (left : E → VL) (right : E → VR)
    (B : L → R → Qbar) :
    sidedValue (fun e => (Sum.inl (left e) : VL ⊕ I)) (fun e => (Sum.inl (right e) : VR ⊕ J)) B =
      (Fintype.card L : Qbar) ^ Fintype.card I * (Fintype.card R : Qbar) ^ Fintype.card J *
        sidedValue left right B := by
  classical
  have inner (σ : VL ⊕ I → L) :
      ∑ τ : VR ⊕ J → R, ∏ e, B (σ (.inl (left e))) (τ (.inl (right e))) =
        (Fintype.card R : Qbar) ^ Fintype.card J *
          ∑ τ : VR → R, ∏ e, B (σ (.inl (left e))) (τ (right e)) :=
    sum_sumArrow_isolated (Y := J) (f := fun τ => ∏ e, B (σ (.inl (left e))) (τ (right e)))
  have outer := sum_sumArrow_isolated (Y := I) (f := fun σ : VL → L => (Fintype.card R : Qbar) ^
    Fintype.card J * ∑ τ : VR → R, ∏ e, B (σ (left e)) (τ (right e)))
  simp only at outer
  have step : ∑ σ : VL ⊕ I → L, ∑ τ : VR ⊕ J → R, ∏ e, B (σ (.inl (left e))) (τ (.inl (right e))) =
      (Fintype.card L : Qbar) ^ Fintype.card I * (Fintype.card R : Qbar) ^ Fintype.card J *
        ∑ σ : VL → L, ∑ τ : VR → R, ∏ e, B (σ (left e)) (τ (right e)) := by
    rw [Finset.sum_congr rfl fun σ _ => inner σ, outer, ← Finset.mul_sum]
    ring
  unfold sidedValue
  convert step using 4

/-- **Section 2.6**, one vertex: a vertex without edges on the left contributes the number of
the rows of `B`. -/
theorem sidedValue_isolated_left {VL VR E L R : Type} [Fintype VL] [Fintype VR] [Fintype E]
    [Fintype L] [Fintype R] (left : E → VL) (right : E → VR) (B : L → R → Qbar) :
    sidedValue (fun e => (Sum.inl (left e) : VL ⊕ Unit)) (fun e => (Sum.inl (right e) : VR ⊕ Empty))
        B = (Fintype.card L : Qbar) * sidedValue left right B := by
  rw [sidedValue_isolatedVertices]
  simp

/-- **Section 2.6**, one vertex: a vertex without edges on the right contributes the number of
the columns of `B`. -/
theorem sidedValue_isolated_right {VL VR E L R : Type} [Fintype VL] [Fintype VR] [Fintype E]
    [Fintype L] [Fintype R] (left : E → VL) (right : E → VR) (B : L → R → Qbar) :
    sidedValue (fun e => (Sum.inl (left e) : VL ⊕ Empty)) (fun e => (Sum.inl (right e) : VR ⊕ Unit))
        B = (Fintype.card R : Qbar) * sidedValue left right B := by
  rw [sidedValue_isolatedVertices]
  simp

/-- In `Pl-GH(M)` a set `I` of vertices without edges multiplies the value by `|C|^{|I|}`. -/
theorem graphValue_isolated {V I E C : Type} [Fintype V] [Fintype I] [Fintype E] [Fintype C]
    (G : MultiGraph V E) (A : C → C → Qbar) :
    graphValue (⟨fun e => .inl (G.src e), fun e => .inl (G.dst e)⟩ : MultiGraph (V ⊕ I) E) A =
      (Fintype.card C : Qbar) ^ Fintype.card I * graphValue G A := by
  classical
  unfold graphValue
  have h := sum_sumArrow_isolated (Y := I) (f := fun σ : V → C => ∏ e, A (σ (G.src e)) (σ (G.dst e)))
  simp only at h
  convert h using 3

end SymPlGH.Classification
