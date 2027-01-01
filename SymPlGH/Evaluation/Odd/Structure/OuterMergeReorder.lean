module

public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# Step merges made in another order (Lemmas 15.17 and 13.19)

Lemma 15.17 (with several independent pairs the merges are made one pair at a time),
Lemma 13.19.

Function algebra for chains of step merges `S x : T × P → T → ℂ` at positions `x`:

* `chainMerge S p c`: the chain of the step merges at `c 0`, …, `c (p - 1)`, entrywise;
* `chainTwist Θ p c`: the twist carrying the first of `p + 1` pairs past the later ones, built from the two-pair
  twists `Θ x y`;
* `chainMerge_reorder`: **when two step merges are reordered by the twists `Θ`, the chain of `p + 1` step merges is
  the twisted chain of the later merges followed by the step merge of the first pair**;
* `chainReorder_sum4`, `chainReorder_inner`: the rearrangements of finite sums used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd

section ChainReorder

variable {X T P : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P]

/-- The chain of step merges at the positions `c`, entrywise. -/
def chainMerge (S : X → T × P → T → ℂ) : (p : ℕ) → (Fin p → X) → T × (Fin p → P) → T → ℂ
  | 0, _, q, b => if q.1 = b then 1 else 0
  | p + 1, c, q, b => ∑ a₁ : T, S (c 0) (q.1, q.2 0) a₁ * chainMerge S p (Fin.tail c) (a₁, Fin.tail q.2) b

/-- The twist carrying the first of `p + 1` pairs past the later ones, from the two-pair twists `Θ`. -/
def chainTwist (Θ : X → X → P × P → P × P → ℂ) :
    (p : ℕ) → (Fin (p + 1) → X) → P × (Fin p → P) → P × (Fin p → P) → ℂ
  | 0, _, q, q' => if q.1 = q'.1 then 1 else 0
  | p + 1, c, q, q' => ∑ u' : P, Θ (c 0) (c 1) (q.1, q.2 0) (u', q'.2 0) *
      chainTwist Θ p (Fin.cons (c 0) (Fin.tail (Fin.tail c))) (u', Fin.tail q.2) (q'.1, Fin.tail q'.2)

omit [DecidableEq T] [DecidableEq P] in
/-- Four finite sums, reordered. -/
theorem chainReorder_sum4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℂ) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, F a b c d = ∑ d : D, ∑ b : B, ∑ a : A, ∑ c : C, F a b c d := by
  have e1 : ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, F a b c d = ∑ q : A × B × C × D, F q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ d : D, ∑ b : B, ∑ a : A, ∑ c : C, F a b c d = ∑ q : D × B × A × C, F q.2.2.1 q.2.1 q.2.2.2 q.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2, q.2.1, q.1, q.2.2.1)
      invFun := fun q => (q.2.2.1, q.2.1, q.2.2.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

omit [DecidableEq T] [DecidableEq P] in
/-- A step in front of a twisted chain, moved inside (function algebra). -/
theorem chainReorder_inner {G : Type} [Fintype G] (s : T → ℂ) (t : P → G → ℂ) (m : T → G → T → ℂ)
    (z : T → P → ℂ) :
    ∑ a₁ : T, s a₁ * ∑ U : P, ∑ g : G, t U g * ∑ a₃ : T, m a₁ g a₃ * z a₃ U =
      ∑ U : P, ∑ g : G, t U g * ∑ a₃ : T, (∑ a₁ : T, s a₁ * m a₁ g a₃) * z a₃ U := by
  have e1 : ∀ a₁ : T, s a₁ * ∑ U : P, ∑ g : G, t U g * ∑ a₃ : T, m a₁ g a₃ * z a₃ U =
      ∑ U : P, ∑ g : G, ∑ a₃ : T, t U g * (s a₁ * m a₁ g a₃ * z a₃ U) := by
    intro a₁
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a₃ _ => ?_
    ring
  have e2 : ∀ (U : P) (g : G), t U g * ∑ a₃ : T, (∑ a₁ : T, s a₁ * m a₁ g a₃) * z a₃ U =
      ∑ a₃ : T, ∑ a₁ : T, t U g * (s a₁ * m a₁ g a₃ * z a₃ U) := by
    intro U g
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]

/-- The chained merge of `p + 1` pairs is the first step followed by the chained merge of the rest. -/
theorem chainMerge_succ (S : X → T × P → T → ℂ) (p : ℕ) (c : Fin (p + 1) → X) (a : T) (f : Fin (p + 1) → P)
    (b : T) : chainMerge S (p + 1) c (a, f) b =
      ∑ a₁ : T, S (c 0) (a, f 0) a₁ * chainMerge S p (Fin.tail c) (a₁, Fin.tail f) b := rfl

/-- **The first pair merged first** (Lemma 15.17, the merges made one pair at a time): from the reordering `hSC` of
two step merges by the twists `Θ`, the chain of `p + 1` step merges is the twisted chain of the later merges followed
by the step merge of the first pair. -/
theorem chainMerge_reorder (S : X → T × P → T → ℂ) (Θ : X → X → P × P → P × P → ℂ)
    (hSC : ∀ (x y : X) (a : T) (u v : P) (b : T),
      ∑ a₁ : T, S x (a, u) a₁ * S y (a₁, v) b =
        ∑ u' : P, ∑ v' : P, Θ x y (u, v) (u', v') * ∑ a₁ : T, S y (a, v') a₁ * S x (a₁, u') b)
    (p : ℕ) (c : Fin (p + 1) → X) (a : T) (f : Fin (p + 1) → P) (b : T) :
    chainMerge S (p + 1) c (a, f) b =
      ∑ U : P, ∑ G : Fin p → P, chainTwist Θ p c (f 0, Fin.tail f) (U, G) *
        ∑ a₁ : T, chainMerge S p (Fin.tail c) (a, G) a₁ * S (c 0) (a₁, U) b := by
  induction p generalizing a b with
  | zero =>
    simp only [chainMerge_succ, chainMerge, chainTwist, Fintype.sum_unique, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | succ p ih =>
    set c'' : Fin p → X := Fin.tail (Fin.tail c)
    set f'' : Fin p → P := Fin.tail (Fin.tail f)
    have hin : ∀ (a₁ : T) (u' : P), ∑ a₂ : T, S (c 0) (a₁, u') a₂ * chainMerge S p c'' (a₂, f'') b =
        ∑ U : P, ∑ G : Fin p → P, chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G) *
          ∑ a₃ : T, chainMerge S p c'' (a₁, G) a₃ * S (c 0) (a₃, U) b := by
      intro a₁ u'
      have h := ih (Fin.cons (c 0) c'') a₁ (Fin.cons u' f'') b
      simp only [chainMerge_succ, Fin.cons_zero, Fin.tail_cons] at h
      exact h
    have hL : chainMerge S (p + 2) c (a, f) b =
        ∑ u' : P, ∑ v' : P, Θ (c 0) (c 1) (f 0, f 1) (u', v') * ∑ a₁ : T, S (c 1) (a, v') a₁ *
          ∑ a₂ : T, S (c 0) (a₁, u') a₂ * chainMerge S p c'' (a₂, f'') b := by
      calc chainMerge S (p + 2) c (a, f) b
          = ∑ a₂ : T, (∑ a₁ : T, S (c 0) (a, f 0) a₁ * S (c 1) (a₁, f 1) a₂) *
              chainMerge S p c'' (a₂, f'') b := by
            simp only [chainMerge_succ, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ a₂ : T, (∑ u' : P, ∑ v' : P, Θ (c 0) (c 1) (f 0, f 1) (u', v') *
              ∑ a₁ : T, S (c 1) (a, v') a₁ * S (c 0) (a₁, u') a₂) * chainMerge S p c'' (a₂, f'') b := by
            exact Finset.sum_congr rfl fun a₂ _ => by rw [hSC]
        _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v' _ => ?_
            rw [Finset.sum_comm]
    have hR : ∑ U : P, ∑ G' : Fin (p + 1) → P, chainTwist Θ (p + 1) c (f 0, Fin.tail f) (U, G') *
          ∑ a₁ : T, chainMerge S (p + 1) (Fin.tail c) (a, G') a₁ * S (c 0) (a₁, U) b =
        ∑ u' : P, ∑ v' : P, Θ (c 0) (c 1) (f 0, f 1) (u', v') * ∑ U : P, ∑ G : Fin p → P,
          chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G) *
            ∑ a₃ : T, (∑ a₁ : T, S (c 1) (a, v') a₁ * chainMerge S p c'' (a₁, G) a₃) * S (c 0) (a₃, U) b := by
      have hc : ∀ U : P, ∑ G' : Fin (p + 1) → P, chainTwist Θ (p + 1) c (f 0, Fin.tail f) (U, G') *
          ∑ a₁ : T, chainMerge S (p + 1) (Fin.tail c) (a, G') a₁ * S (c 0) (a₁, U) b =
          ∑ v' : P, ∑ G : Fin p → P, (∑ u' : P, Θ (c 0) (c 1) (f 0, f 1) (u', v') *
            chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G)) *
            ∑ a₃ : T, (∑ a₁ : T, S (c 1) (a, v') a₁ * chainMerge S p c'' (a₁, G) a₃) * S (c 0) (a₃, U) b := by
        intro U
        rw [← (Fin.consEquiv fun _ : Fin (p + 1) => P).sum_comp, Fintype.sum_prod_type]
        rfl
      rw [Finset.sum_congr rfl fun U _ => hc U]
      calc _ = ∑ U : P, ∑ v' : P, ∑ G : Fin p → P, ∑ u' : P, Θ (c 0) (c 1) (f 0, f 1) (u', v') *
            (chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G) *
              ∑ a₃ : T, (∑ a₁ : T, S (c 1) (a, v') a₁ * chainMerge S p c'' (a₁, G) a₃) * S (c 0) (a₃, U) b) := by
            refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun v' _ =>
              Finset.sum_congr rfl fun G _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u' _ => mul_assoc _ _ _
        _ = ∑ u' : P, ∑ v' : P, ∑ U : P, ∑ G : Fin p → P, Θ (c 0) (c 1) (f 0, f 1) (u', v') *
            (chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G) *
              ∑ a₃ : T, (∑ a₁ : T, S (c 1) (a, v') a₁ * chainMerge S p c'' (a₁, G) a₃) * S (c 0) (a₃, U) b) :=
            chainReorder_sum4 (fun (U : P) (v' : P) (G : Fin p → P) (u' : P) => Θ (c 0) (c 1) (f 0, f 1) (u', v') *
              (chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G) *
                ∑ a₃ : T, (∑ a₁ : T, S (c 1) (a, v') a₁ * chainMerge S p c'' (a₁, G) a₃) * S (c 0) (a₃, U) b))
        _ = _ := by
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.mul_sum]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
    congr 1
    simp only [hin]
    exact chainReorder_inner (fun a₁ => S (c 1) (a, v') a₁)
      (fun U G => chainTwist Θ p (Fin.cons (c 0) c'') (u', f'') (U, G))
      (fun a₁ G a₃ => chainMerge S p c'' (a₁, G) a₃) (fun a₃ U => S (c 0) (a₃, U) b)

end ChainReorder

end SymPlGH.Evaluation.Odd
