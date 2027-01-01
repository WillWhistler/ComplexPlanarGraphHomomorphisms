module

public import SymPlGH.Statement.Classification
public import SymPlGH.Paper.RealHadamard.Marks

/-!
# The value of the twinned real Hadamard block on a graph with its sides named

Let `H` be an integer matrix of order `q` (in the application a real Hadamard
matrix). Its twinned block `H^±` has the rows and columns `(a, u)` with an
index `a` and a twin bit `u`, and the entries `(-1)^(u+u') H(a, a')`
(`twinnedEdge`). On a bipartite multigraph with its sides named, the value of
`H^±` is `2^|V|` times the value of `H` when every degree is even, and `0`
otherwise: summing the twin bit at a vertex of degree `d` gives `1 + (-1)^d`.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Classification

variable {VL VR E : Type} [Fintype VL] [Fintype VR] [DecidableEq VL] [DecidableEq VR] [Fintype E]
  {q : ℕ}

omit [Fintype VL] [Fintype VR] in
/-- The two descriptions of the degree of a vertex agree. -/
theorem classification_degree_eq
    (left : E → VL) (right : E → VR) (v : VL ⊕ VR) :
    SymPlGH.Classification.degree (sidedGraph left right) v =
      SymPlGH.Paper.Example.degree (sidedGraph left right) v := by
  unfold SymPlGH.Classification.degree SymPlGH.Paper.Example.degree
  convert rfl

/-- The value with the sides named, as a sum over colourings with any choice of
decidability instances. -/
theorem sidedValue_eq_sum {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (left : E → VL) (right : E → VR) (B : L → R → Qbar) :
    sidedValue left right B =
      ∑ σ : VL → L, ∑ τ : VR → R, ∏ e, B (σ (left e)) (τ (right e)) := by
  unfold sidedValue
  congr!

/-- Summing the twin bits on both sides of a bipartite multigraph with its
sides named: `2` per vertex if every degree is even, and `0` otherwise. -/
theorem sum_sided_twin_bits (left : E → VL) (right : E → VR) :
    ∑ bL : VL → Bool, ∑ bR : VR → Bool,
        ∏ e, ((-1 : Qbar) ^ ((bL (left e)).toNat + (bR (right e)).toNat)) =
      if ∀ v, Even (SymPlGH.Classification.degree (sidedGraph left right) v) then
        2 ^ (Fintype.card VL + Fintype.card VR) else 0 := by
  have h := SymPlGH.Paper.Example.sum_twin_bits (sidedGraph left right)
  have hcast : ∑ bL : VL → Bool, ∑ bR : VR → Bool,
        ∏ e, ((-1 : Qbar) ^ ((bL (left e)).toNat + (bR (right e)).toNat)) =
      ((∑ b : VL ⊕ VR → Bool, ∏ e, ((-1 : ℤ) ^ ((b ((sidedGraph left right).src e)).toNat +
        (b ((sidedGraph left right).dst e)).toNat)) : ℤ) : Qbar) := by
    rw [← (Equiv.sumArrowEquivProdArrow VL VR Bool).symm.sum_comp, Fintype.sum_prod_type]
    push_cast
    rfl
  rw [hcast, h]
  simp only [classification_degree_eq, Fintype.card_sum]
  split_ifs <;> push_cast <;> rfl

/-- **The value of `H^±` with the sides named.** For every integer matrix `H`
and every bipartite multigraph with its sides named, the value of the twinned
block `H^±` is `2^|V|` times the value of `H` if every degree is even, and `0`
otherwise. -/
theorem sidedValue_twinnedEdge (H : Matrix (Fin q) (Fin q) ℤ) (left : E → VL)
    (right : E → VR) :
    sidedValue left right (fun x y => ((twinnedEdge H x y : ℚ) : Qbar)) =
      if ∀ v, Even (SymPlGH.Classification.degree (sidedGraph left right) v) then
        2 ^ (Fintype.card VL + Fintype.card VR) *
          sidedValue left right (fun a b => ((H a b : ℤ) : Qbar))
      else 0 := by
  let eL : (VL → Fin (q * 2)) ≃ (VL → Fin q) × (VL → Bool) :=
    (Equiv.arrowCongr (Equiv.refl VL) (twinIndex q)).trans
      (Equiv.arrowProdEquivProdArrow VL (fun _ => Fin q) (fun _ => Bool))
  let eR : (VR → Fin (q * 2)) ≃ (VR → Fin q) × (VR → Bool) :=
    (Equiv.arrowCongr (Equiv.refl VR) (twinIndex q)).trans
      (Equiv.arrowProdEquivProdArrow VR (fun _ => Fin q) (fun _ => Bool))
  set S : (VL → Bool) → (VR → Bool) → Qbar := fun bL bR =>
    ∏ e, ((-1 : Qbar) ^ ((bL (left e)).toNat + (bR (right e)).toNat)) with hS
  set T : (VL → Fin q) → (VR → Fin q) → Qbar := fun aL aR =>
    ∏ e, ((H (aL (left e)) (aR (right e)) : ℤ) : Qbar) with hT
  have hpt : ∀ (tL : (VL → Fin q) × (VL → Bool)) (tR : (VR → Fin q) × (VR → Bool)),
      ∏ e, ((twinnedEdge H (eL.symm tL (left e)) (eR.symm tR (right e)) : ℚ) : Qbar) =
        S tL.2 tR.2 * T tL.1 tR.1 := by
    rintro ⟨aL, bL⟩ ⟨aR, bR⟩
    rw [hS, hT, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [eL, eR, twinnedEdge, Equiv.arrowProdEquivProdArrow]
  have hsum : sidedValue left right (fun x y => ((twinnedEdge H x y : ℚ) : Qbar)) =
      (∑ bL : VL → Bool, ∑ bR : VR → Bool, S bL bR) *
        ∑ aL : VL → Fin q, ∑ aR : VR → Fin q, T aL aR := by
    rw [sidedValue_eq_sum, ← eL.symm.sum_comp]
    simp_rw [← eR.symm.sum_comp, hpt]
    calc ∑ tL : (VL → Fin q) × (VL → Bool), ∑ tR : (VR → Fin q) × (VR → Bool),
          S tL.2 tR.2 * T tL.1 tR.1
        = ∑ tL : (VL → Fin q) × (VL → Bool),
            (∑ bR : VR → Bool, S tL.2 bR) * ∑ aR : VR → Fin q, T tL.1 aR := by
          refine Finset.sum_congr rfl fun tL _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          exact Finset.sum_comm
      _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          exact Finset.sum_comm
  rw [hsum, hS, sum_sided_twin_bits, sidedValue_eq_sum]
  split_ifs
  · rfl
  · rw [zero_mul]

end SymPlGH.Paper.RealHadamard
